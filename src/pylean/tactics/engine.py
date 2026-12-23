"""The interactive proof engine.

A :class:`ProofState` maintains a list of *goals*.  Each goal is a
metavariable together with its local context and the proposition it must
satisfy.  Tactics transform the proof state and assign metavariables;
**no tactic is trusted**: at the end of a proof the fully instantiated
proof term is handed to the kernel type checker (fail closed -- a tactic
bug can only produce a kernel error, never an invalid theorem).
"""

from __future__ import annotations

import contextlib
from typing import Callable, List, Optional, Tuple

from pylean.elaboration.metavariables import MetaContext
from pylean.kernel import (
    Environment,
    Expr,
    Sort,
    Var,
    Const,
    App,
    Lam,
    Pi,
    LocalContext,
    Meta,
    TypeChecker,
    Reducer,
    KernelError,
    level_one,
    level_zero,
    level_param,
    app_n,
    unfold_app,
    BinderInfo,
)

TacticFn = Callable[..., "ProofState"]


class TacticError(Exception):
    """A tactic failed to make progress (recovered by the proof runner)."""

    def __init__(self, message: str, tactic: str = "") -> None:
        super().__init__(message)
        self.tactic = tactic


class Goal:
    """One proof obligation."""

    __slots__ = ("ctx", "ty", "mvar", "name")

    def __init__(self, ctx: LocalContext, ty: Expr, mvar: Meta,
                 name: str = "goal") -> None:
        self.ctx = ctx
        self.ty = ty
        self.mvar = mvar
        self.name = name

    def hyps(self):
        """(index, decl) pairs, innermost first."""
        return list(self.ctx.types_and_values())

    def copy(self, ctx: LocalContext, ty: Expr) -> "Goal":
        return Goal(ctx, ty, self.mvar, self.name)


class ProofState:
    """The state of an interactive proof."""

    def __init__(self, env: Environment, metas: MetaContext, goal: Goal,
                 theorem_name: str = "") -> None:
        self.env = env
        self.metas = metas
        self.goals: List[Goal] = [goal]
        self.theorem_name = theorem_name
        self.trace: List[str] = []
        self.root_mvar = goal.mvar
        self._next_name = 0

    def goals_mvar(self):
        return self.root_mvar

    # ------------------------------------------------------------------
    @property
    def current(self) -> Goal:
        if not self.goals:
            raise TacticError("no goals left", "")
        return self.goals[0]

    def fresh_hyp_name(self, base: str) -> str:
        name = base
        taken = {d.name for d in self.current.ctx}
        k = 1
        while name in taken:
            name = base + "_" + str(k)
            k += 1
        return name

    def new_goal_for(self, ctx: LocalContext, ty: Expr,
                     name: str = "goal") -> Goal:
        mvar = self.metas.new_meta(ty, len(ctx))
        goal = Goal(ctx, ty, mvar, name)
        self.goals.append(goal)
        return goal

    def replace_current(self, ctx: LocalContext, ty: Expr) -> None:
        """Transform the current goal in place (same metavariable)."""
        g = self.current
        g.ctx = ctx
        g.ty = ty

    def assign_current(self, term: Expr) -> None:
        """Solve the current goal with a proof term (kernel-checked at the
        end of the proof, not here)."""
        g = self.current
        term = self._eta_expand_for_mvar(g, term)
        self.metas.assign(g.mvar.id, term)
        self.goals.pop(0)

    def _eta_expand_for_mvar(self, g: Goal, term: Expr) -> Expr:
        """A metavariable may be declared over fewer binders than the
        goal's local context (method goals opened by ``induction``/``cases``:
        the metavariable has the full ``Pi``-typed method type, while the
        goal works on the body under the constructor's fields and
        induction hypotheses).  Wrap the body in lambdas over the extra
        leading Pi binders of the declared type so the assigned term is a
        valid inhabitant of the metavariable's own scope."""
        try:
            declared = self.metas.meta_binders(g.mvar.id)
        except KernelError:
            return term
        extra = len(g.ctx) - declared
        if extra <= 0:
            return term
        mty = self.metas.meta_type(g.mvar.id)
        red = Reducer(self.env)
        doms = []
        t = mty
        for _ in range(extra):
            t_w = red.whnf(t)
            if not isinstance(t_w, Pi):
                break
            doms.append((t_w.name, t_w.domain))
            t = t_w.codomain
        for name, dom in reversed(doms):
            term = Lam(name, dom, term)
        return term

    def record(self, tactic: str) -> None:
        self.trace.append(tactic)


class TacticContext:
    """Thread the current proof state through the tactic API."""

    def __init__(self) -> None:
        self.state: Optional[ProofState] = None

    @contextlib.contextmanager
    def run(self, state: ProofState):
        old = self.state
        self.state = state
        try:
            yield state
        finally:
            self.state = old

    def require(self) -> ProofState:
        if self.state is None:
            raise TacticError("no proof in progress", "")
        return self.state


CURRENT = TacticContext()


class ProofRunner:
    """Executes a proof script (a Python function calling tactic functions)
    and validates the resulting proof term with the kernel."""

    def __init__(self, env: Environment) -> None:
        self.env = env
        self.tc = TypeChecker(env)
        self.reducer = Reducer(env)

    def run(self, theorem_name: str, statement: Expr,
            script: Callable[[], None]) -> Expr:
        """Run ``script`` and return the kernel-checked proof term."""
        metas = MetaContext()
        root = metas.new_meta(statement, 0)
        state = ProofState(self.env, metas,
                           Goal(LocalContext(), statement, root,
                                theorem_name),
                           theorem_name)
        try:
            with CURRENT.run(state):
                script()
        except TacticError:
            raise
        if state.goals:
            raise TacticError(
                "proof of %s is incomplete: %d goal(s) remain"
                % (theorem_name, len(state.goals)), "script")
        term = metas.instantiate_mvars(root)
        if metas.has_unassigned(term):
            raise TacticError(
                "proof of %s contains unsolved metavariables" % theorem_name,
                "script")
        # trusted boundary: the kernel validates the whole term
        self.tc.check_proof(term, statement)
        return term


# ---------------------------------------------------------------------------
# tactic implementations (each an independently callable component)
# ---------------------------------------------------------------------------


def _whnf(state: ProofState, e: Expr) -> Expr:
    return state.env and Reducer(state.env).whnf(e)


def tactic_intro(name: Optional[str] = None) -> None:
    state = CURRENT.require()
    g = state.current
    record = "intro"
    ty_w = Reducer(state.env).whnf(g.ty)
    if isinstance(ty_w, Pi):
        hyp_name = name or state.fresh_hyp_name(ty_w.name or "h")
        body = ty_w.codomain
        # push the binder: existing decls lift, domain stored lifted
        new_ctx = g.ctx.push(ty_w.name or hyp_name, ty_w.domain)
        new_goal = state.new_goal_for(new_ctx, body, g.name)
        state.metas.assign(g.mvar.id,
                           Lam(ty_w.name or hyp_name, ty_w.domain,
                               new_goal.mvar, ty_w.info))
        state.goals.pop(0)
        state.record(record + " " + hyp_name)
        return
    # hypothesis form: goal is a proposition in the context -- 'intro' as
    # in "introduce a hypothesis" is not applicable; error
    raise TacticError(
        "intro: the goal is not a function type: " + ty_w.to_string(), "intro")


def tactic_intros() -> None:
    state = CURRENT.require()
    while state.goals:
        ty_w = Reducer(state.env).whnf(state.current.ty)
        if not isinstance(ty_w, Pi):
            break
        tactic_intro()
        state.record("intros")


def tactic_exact(term: Expr) -> None:
    state = CURRENT.require()
    g = state.current
    # kernel-check immediately (gives better errors than at the end)
    tc = TypeChecker(state.env, metas=state.metas)
    tc.check(term, g.ty, g.ctx)
    state.assign_current(term)
    state.record("exact")


def tactic_assumption() -> None:
    state = CURRENT.require()
    g = state.current
    tc = TypeChecker(state.env, metas=state.metas)
    from pylean.kernel import Var as _Var
    for idx, decl in reversed(g.hyps()):
        term = decl.value if decl.value is not None else _Var(idx)
        try:
            tc.check(term, g.ty, g.ctx)
        except KernelError:
            continue
        state.assign_current(term)
        state.record("assumption")
        return
    raise TacticError("assumption: no hypothesis matches the goal",
                      "assumption")


def tactic_apply(thm_name: str, with_args: Optional[List[Expr]] = None) -> None:
    """Apply a theorem/definition: unify its conclusion with the goal and
    open subgoals for the premises."""
    state = CURRENT.require()
    g = state.current
    decl = state.env.find(thm_name)
    if decl is None:
        raise TacticError("apply: unknown constant " + thm_name, "apply")
    lvls = tuple(level_param(lv) for lv in decl.levels)
    const = Const(thm_name, lvls)
    tc = TypeChecker(state.env, metas=state.metas)
    ty = tc.infer(const)
    # walk the type, creating metavariables for binders, until the
    # remaining conclusion unifies with the goal
    args: List[Expr] = []
    new_goals: List[Goal] = []
    work = ty
    depth = 0
    from pylean.kernel.substitution import instantiate
    while True:
        work_w = Reducer(state.env).whnf(work)
        if not isinstance(work_w, Pi):
            break
        mvar = state.metas.new_meta(work_w.domain, len(g.ctx) + depth)
        args.append(mvar)
        # the codomain is written in the scope of this binder: substitute
        # the metavariable for it so the conclusion refers to real terms
        work = instantiate(work_w.codomain, mvar)
        depth += 1
        if depth > 64:
            raise TacticError("apply: conclusion too deep", "apply")
    # solve argument metas against explicit with_args where given, so the
    # conclusion check sees the instantiated term
    if with_args:
        for i, a in enumerate(with_args[:len(args)]):
            state.metas.assign(args[i].id, a)
    if not tc.is_def_eq(work, g.ty):
        raise TacticError(
            "apply: conclusion of %s does not match the goal" % thm_name,
            "apply")
    state.assign_current(app_n(const, args))
    # remaining unassigned argument metas become subgoals
    remaining = []
    for m in args:
        if state.metas.is_assigned(m.id):
            continue
        # skip universe/implicit placeholders that are terms in the
        # theorem's context -- approximate: keep all unassigned as goals
        remaining.append(m)
    for m in remaining:
        mty = state.metas.meta_type(m.id)
        state.goals.append(Goal(g.ctx, mty, m, thm_name))
    state.record("apply " + thm_name)


def tactic_rfl() -> None:
    state = CURRENT.require()
    g = state.current
    # deref metavariables standing for the real goal proposition
    ty_w = Reducer(state.env).whnf(state.metas.deref(g.ty))
    head, args = unfold_app(ty_w)
    if isinstance(head, Const) and head.name == "Eq" and len(args) == 3:
        a_ty, a, b = args
        tc = TypeChecker(state.env, metas=state.metas)
        if not tc.is_def_eq(a, b):
            raise TacticError("rfl: the two sides are not definitionally equal",
                              "rfl")
        lvl = _type_level(state, a_ty)
        refl = App(App(Const("Eq.refl", (lvl,)), a_ty), a)
        tc_check = TypeChecker(state.env, metas=state.metas)
        tc_check.check(refl, g.ty, g.ctx)
        state.assign_current(refl)
        state.record("rfl")
        return
    raise TacticError("rfl: the goal is not an equality", "rfl")


def _type_level(state: ProofState, ty: Expr):
    tc = TypeChecker(state.env, metas=state.metas)
    s = Reducer(state.env).whnf(tc.infer(ty))
    if isinstance(s, Sort):
        return s.level
    raise TacticError("expected a type", "")


def tactic_constructor(index: int = 0) -> None:
    """Apply the ``index``-th constructor of the goal's head inductive."""
    state = CURRENT.require()
    g = state.current
    # the goal may be a metavariable standing for the real proposition
    # (e.g. an implicit premise opened by ``apply``): deref it first
    ty_w = Reducer(state.env).whnf(state.metas.deref(g.ty))
    head, _args = unfold_app(ty_w)
    if not isinstance(head, Const):
        raise TacticError("constructor: the goal is not an inductive type",
                          "constructor")
    ind = state.env.find(head.name)
    if ind is None or ind.kind.value != "inductive":
        raise TacticError(
            "constructor: %s is not an inductive type" % head.name,
            "constructor")
    ctors = ind.ctors
    if index >= len(ctors):
        raise TacticError(
            "constructor: %s has only %d constructors" % (head.name,
                                                          len(ctors)),
            "constructor")
    tactic_apply(ctors[index])
    state.record("constructor")


def tactic_exfalso() -> None:
    state = CURRENT.require()
    g = state.current
    tc = TypeChecker(state.env, metas=state.metas)
    # False.elim.{u} : {C : Sort u} -> False -> C -- the first argument is
    # the goal PROPOSITION itself (a type, not a proof); the remaining
    # subgoal proves False
    f_mvar = state.metas.new_meta(Const("False"), len(g.ctx))
    elim = None
    for lv in (level_zero(), level_one()):
        candidate = App(App(Const("False.elim", (lv,)), g.ty), f_mvar)
        try:
            tc.check(candidate, g.ty, g.ctx)
        except KernelError:
            continue
        elim = candidate
        break
    if elim is None:
        raise TacticError("exfalso: the goal does not live in Sort 0 or 1",
                          "exfalso")
    state.assign_current(elim)
    state.goals.append(Goal(g.ctx, Const("False"), f_mvar, "false"))
    state.record("exfalso")


def tactic_contradiction() -> None:
    state = CURRENT.require()
    g = state.current
    tc = TypeChecker(state.env, metas=state.metas)
    red = Reducer(state.env)
    # look for h : False or pair h : Not P, h' : P
    hyps = g.hyps()
    from pylean.kernel import Var as _Var
    for idx, decl in hyps:
        term = decl.value if decl.value is not None else _Var(idx)
        ty_w = red.whnf(decl.type)
        if ty_w == Const("False"):
            elim = App(App(Const("False.elim", (level_zero(),)), g.ty),
                       term)
            tc.check(elim, g.ty, g.ctx)
            state.assign_current(elim)
            state.record("contradiction")
            return
    for idx, d1 in hyps:
        t1 = red.whnf(d1.type)
        negation_of = None
        h1, a1 = unfold_app(t1)
        if isinstance(h1, Const) and h1.name == "Not" and len(a1) == 1:
            negation_of = a1[0]
        elif isinstance(t1, Pi) and t1.codomain == Const("False"):
            # ``Not P`` unfolds to ``P -> False``
            negation_of = t1.domain
        if negation_of is not None:
            not_p = d1.value if d1.value is not None else _Var(idx)
            # (a) a second hypothesis proves the negated proposition
            for _idx, d2 in hyps:
                if d2.name == d1.name:
                    continue
                p = d2.value if d2.value is not None else _Var(_idx)
                if tc.is_def_eq(d2.type, negation_of):
                    # not_p applied to p gives False, then ex falso
                    elim = App(App(Const("False.elim", (level_zero(),)),
                                   g.ty),
                               App(not_p, p))
                    tc.check(elim, g.ty, g.ctx)
                    state.assign_current(elim)
                    state.record("contradiction")
                    return
            # (b) Coq-style: the negated proposition may be provable by
            # reflexivity (e.g. ``h : Not (n = n)`` with goal ``n = n``)
            p_w = red.whnf(negation_of)
            ph, pargs = unfold_app(p_w)
            if isinstance(ph, Const) and ph.name == "Eq" and len(pargs) == 3:
                a_ty, a, b = pargs
                if tc.is_def_eq(a, b):
                    try:
                        refl = App(App(Const("Eq.refl", ph.levels), a_ty), a)
                        elim = App(App(Const("False.elim", (level_zero(),)),
                                       g.ty),
                                   App(not_p, refl))
                        tc.check(elim, g.ty, g.ctx)
                    except KernelError:
                        continue
                    state.assign_current(elim)
                    state.record("contradiction")
                    return
    raise TacticError("contradiction: no contradiction found",
                      "contradiction")


def tactic_have(name: str, prop: Expr, proof: Expr) -> None:
    """Add a hypothesis ``name : prop`` proved by ``proof``, and change the
    goal to include it."""
    state = CURRENT.require()
    g = state.current
    tc = TypeChecker(state.env, metas=state.metas)
    tc.check(proof, prop, g.ctx)
    # new goal in the extended context; the old mvar is solved by
    # (fun name => new-mvar) applied to proof -- i.e. the proof term
    # (fun name : prop => body) proof
    new_ctx = g.ctx.push(name, prop, proof)
    new_goal = state.new_goal_for(new_ctx, _lift1(g.ty), g.name)
    state.assign_current(
        App(Lam(name, prop, new_goal.mvar), proof))
    state.record("have " + name)


def _lift1(e: Expr) -> Expr:
    from pylean.kernel.substitution import lift
    return lift(e, 1)


def tactic_show(prop: Expr) -> None:
    """Change the goal to an equivalent (definitionally equal) proposition."""
    state = CURRENT.require()
    g = state.current
    tc = TypeChecker(state.env, metas=state.metas)
    if not tc.is_def_eq(prop, g.ty):
        raise TacticError("show: the given proposition is not definitionally "
                          "equal to the goal", "show")
    state.replace_current(g.ctx, prop)
    state.record("show")


def tactic_cases(hyp_name: str) -> None:
    """Case analysis on a hypothesis of inductive type (non-dependent
    motive: the goal is generalised over the hypothesis)."""
    _elim(state := CURRENT.require(), hyp_name, inductively=True)


def _elim(state: ProofState, hyp_name: str, inductively: bool) -> None:
    """Case analysis / induction on a hypothesis of inductive type.

    The goal is generalised over the hypothesis (the motive), the
    recursor is applied to the hypothesis variable, and one subgoal per
    constructor method is opened with the constructor's fields and
    induction hypotheses added to the context.
    """
    g = state.current
    found = g.ctx.find(hyp_name)
    if found is None:
        raise TacticError("cases: no hypothesis named " + hyp_name, "cases")
    idx, decl = found
    red = Reducer(state.env)
    ty_w = red.whnf(decl.type)
    head, args = unfold_app(ty_w)
    if not isinstance(head, Const):
        raise TacticError("cases: the hypothesis is not of an inductive type",
                          "cases")
    ind_name = head.name
    rec_name = ind_name + ".rec"
    rec_decl = state.env.find(rec_name)
    if rec_decl is None:
        raise TacticError("cases: no recursor for " + ind_name, "cases")
    ind_decl = state.env.get(ind_name)
    if ind_name not in ("Nat", "Bool", "List"):
        raise TacticError("cases: unsupported inductive type " + ind_name,
                          "cases")

    tc = TypeChecker(state.env, metas=state.metas)
    from pylean.kernel.substitution import replace_var

    # motive: fun target => goal[target := Var(0)]  (one binder)
    motive_body = replace_var(g.ty, idx, Var(0))
    motive = Lam(hyp_name, ty_w, motive_body)
    motive_lvl = _motive_level(state, motive)
    if ind_decl.is_prop and not ind_decl.large_elim:
        # small elimination only: the motive is fixed to Prop, so the
        # recursor takes only the inductive's own levels
        rec_const_levels = tuple(level_param(lv) for lv in rec_decl.levels[:-1])
        # small-only recursors take the inductive's levels verbatim
        rec_const_levels = tuple(level_param(lv) for lv in rec_decl.levels) \
            if not rec_decl.levels else ()
    else:
        # the recursor's levels: the inductive's own levels resolved from
        # the hypothesis type's arguments, then the motive level
        if ind_name == "List":
            a_lvl = _type_level(state, args[0])
            rec_const_levels = (a_lvl, motive_lvl)
        else:
            # Nat / Bool live in Sort 1 and their recursors take exactly
            # the motive level
            rec_const_levels = (motive_lvl,)
    rec_const = Const(rec_name, rec_const_levels)
    rec_ty = tc.infer(rec_const)

    # walk the recursor type, instantiating binders with the user's terms:
    # the inductive's parameters (from the hypothesis type), then the
    # motive, then fresh metavariables for the methods, then the indices,
    # then the target (the hypothesis variable)
    rec_args: List[Expr] = []
    work = rec_ty
    num_params = ind_decl.num_params
    for i in range(num_params):
        work_w = red.whnf(work)
        if not isinstance(work_w, Pi):
            raise TacticError("cases: unexpected recursor shape", "cases")
        rec_args.append(args[i])
        work = instantiate.codomain(work_w) if False else work_w.codomain
        # instantiate the type as we walk: emulate App typing
        work = _instantiate_type(state, work, args[i])
    # motive binder
    work_w = red.whnf(work)
    rec_args.append(motive)
    work = _instantiate_type(state, work_w.codomain, motive)
    # methods: one metavariable per constructor, typed by the (instantiated)
    # method type; the metavariable type lives in the goal's context
    method_mvars = []
    for ctor_name in ind_decl.ctors:
        work_w = red.whnf(work)
        if not isinstance(work_w, Pi):
            raise TacticError("cases: unexpected recursor shape", "cases")
        m_mvar = state.metas.new_meta(work_w.domain, len(g.ctx))
        method_mvars.append(m_mvar)
        rec_args.append(m_mvar)
        # do not descend further: method types stay as metavariable types
        work = work_w.codomain
    # indices (implicit, none supported here) and the target
    num_indices = ind_decl.num_indices
    for _ in range(num_indices):
        work_w = red.whnf(work)
        rec_args.append(args[num_params + len(method_mvars) * 0])
        work = work_w.codomain
    rec_args.append(Var(idx))
    state.assign_current(app_n(rec_const, rec_args))

    # open a goal per method; the stored metavariable type is already in
    # the goal's context scope.  The method types apply the motive (a
    # lambda here), so every field/IH type and the final obligation must be
    # beta-reduced for the downstream tactics to see the real propositions.
    for ctor_name, m_mvar in zip(ind_decl.ctors, method_mvars):
        mvar_ty = state.metas.meta_type(m_mvar.id)
        ctx = g.ctx
        ty = mvar_ty
        depth = 0
        while True:
            ty_w2 = red.whnf(ty)
            if not isinstance(ty_w2, Pi):
                break
            hname = ctx.fresh_name(ty_w2.name or "x")
            ctx = ctx.push(ty_w2.name or hname, red.whnf(ty_w2.domain))
            ty = ty_w2.codomain
            depth += 1
            if depth > 64:
                break
        state.goals.append(Goal(ctx, red.whnf(ty), m_mvar, ctor_name))
    state.record(("induction " if inductively else "cases ") + hyp_name)


def _instantiate_type(state: ProofState, ty: Expr, arg: Expr) -> Expr:
    """``instantiate`` of a Pi codomain with ``arg`` (App-typing emulation)."""
    from pylean.kernel.substitution import instantiate
    return instantiate(ty, arg)


def _motive_level(state: ProofState, motive: Expr):
    """The universe level of the motive's codomain: infer the motive's
    type (a Pi telescope ending in Sort l) and return ``l``."""
    tc = TypeChecker(state.env, metas=state.metas)
    t = Reducer(state.env).whnf(tc.infer(motive))
    while isinstance(t, Pi):
        t = Reducer(state.env).whnf(t.codomain)
    if isinstance(t, Sort):
        return t.level
    raise TacticError("the motive does not end in a sort", "induction")


def _rec_levels(state: ProofState, rec_name: str, motive: Expr):
    rec_decl = state.env.get(rec_name)
    ind_levels = rec_decl.levels[:-1] if rec_decl.levels else ()
    motive_lvl = _motive_level(state, motive)
    return tuple(level_param(lv) for lv in ind_levels) + (motive_lvl,)


def tactic_induction(hyp_name: str) -> None:
    state = CURRENT.require()
    _elim(state, hyp_name, inductively=True)


def tactic_rewrite(hyp_name: str) -> None:
    """Rewrite occurrences of the LHS of an equation hypothesis in the goal."""
    state = CURRENT.require()
    g = state.current
    found = g.ctx.find(hyp_name)
    if found is None:
        raise TacticError("rewrite: no hypothesis named " + hyp_name, "rewrite")
    _rewrite_with_eq(state, found[1].type, found[1].value, hyp_name)


def _rewrite_with_eq(state: ProofState, eq_ty: Expr, eq_proof: Expr,
                     label: str) -> None:
    """Rewrite the goal with ``eq_proof : Eq A lhs rhs`` (proof-producing).

    Uses the simplifier's rewrite machinery: the motive abstracts the
    matched occurrence, the goal is transported along the (symmetric)
    equation, and the rewritten goal becomes a new subgoal.
    """
    from pylean.automation.simplifier import _rewrite_with
    red = Reducer(state.env)
    g = state.current
    ty_w = red.whnf(eq_ty)
    head, args = unfold_app(ty_w)
    if not (isinstance(head, Const) and head.name == "Eq" and len(args) == 3):
        raise TacticError("rewrite: %s is not an equation" % label, "rewrite")
    _ty, o_lhs, o_rhs = args
    if eq_proof is None:
        raise TacticError("rewrite: the equation has no proof term",
                          "rewrite")
    goal_w = red.whnf(g.ty)
    if _find_subterm(state, goal_w, o_lhs):
        # goal contains lhs: rewrite along lhs -> rhs
        _rewrite_with(state, _ty, o_lhs, o_rhs, eq_proof, label)
        return
    if _find_subterm(state, goal_w, o_rhs):
        # goal contains rhs: rewrite along the reversed equation
        rev_proof = App(App(App(App(Const("eq_symm"), _ty), o_lhs), o_rhs),
                        eq_proof)          # : Eq A o_rhs o_lhs
        _rewrite_with(state, _ty, o_rhs, o_lhs, rev_proof, label)
        return
    raise TacticError(
        "rewrite: %s's left-hand side does not occur in the goal"
        % label, "rewrite")


def _find_subterm(state: ProofState, haystack: Expr, needle: Expr) -> bool:
    tc = TypeChecker(state.env, metas=state.metas)
    for node, _ in haystack._walk_with_depth():
        if node == needle:
            return True
        if node.kind() == "app" and tc.is_def_eq(node, needle):
            return True
    return False


def _index_of_subterm(haystack: Expr, needle: Expr) -> int:
    """The de Bruijn index in the goal's context that represents the
    occurrence -- here we always rewrite a *closed* subterm, so the motive
    replaces the needle by Var(0) via structural replacement."""
    return -1


def tactic_refl() -> None:
    tactic_rfl()


def tactic_trivial() -> None:
    state = CURRENT.require()
    for attempt in (tactic_rfl, tactic_assumption):
        before = len(state.goals)
        try:
            attempt()
            if len(state.goals) < before:
                state.record("trivial")
                return
        except TacticError:
            continue
    try:
        tactic_constructor(0)
        state.record("trivial")
        return
    except TacticError:
        pass
    raise TacticError("trivial: nothing worked", "trivial")


def tactic_simp() -> None:
    """Apply the registered simp lemmas repeatedly, then close with rfl."""
    from pylean.automation.simplifier import simp_goal
    state = CURRENT.require()
    changed = simp_goal(state)
    if not changed:
        raise TacticError("simp made no progress", "simp")
    state.record("simp")


def tactic_tauto() -> None:
    """Intuitionistic propositional tautology prover (bounded search)."""
    from pylean.automation.tauto import tauto_goal
    state = CURRENT.require()
    if not tauto_goal(state):
        raise TacticError("tauto: could not prove the goal", "tauto")
    state.record("tauto")


def tactic_norm_num() -> None:
    """Normalize closed natural-number arithmetic in the goal, then rfl."""
    from pylean.automation.arithmetic import norm_num_goal
    state = CURRENT.require()
    result = norm_num_goal(state)
    if not result:
        # The goal is part of the message: with several obligations the reader
        # otherwise has to guess which one stopped the tactic.
        raise TacticError("norm_num: could not close the goal\n" + result.goal,
                          "norm_num")
    state.record("norm_num")


def tactic_split() -> None:
    """Split a conjunction goal."""
    state = CURRENT.require()
    ty_w = Reducer(state.env).whnf(state.current.ty)
    head, _ = unfold_app(ty_w)
    if isinstance(head, Const) and head.name == "And":
        tactic_constructor(0)
        state.record("split")
    else:
        raise TacticError("split: the goal is not a conjunction", "split")


def tactic_left() -> None:
    state = CURRENT.require()
    tactic_constructor(0)
    state.record("left")


def tactic_right() -> None:
    state = CURRENT.require()
    ty_w = Reducer(state.env).whnf(state.current.ty)
    head, _ = unfold_app(ty_w)
    if isinstance(head, Const) and head.name == "Or":
        tactic_constructor(1)
        state.record("right")
    else:
        raise TacticError("right: the goal is not a disjunction", "right")
