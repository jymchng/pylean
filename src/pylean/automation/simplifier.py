"""Automation: the theorem-driven simplifier.

The simplifier applies *registered rewrite lemmas* (``@simp`` theorems)
to the goal, producing each step by the proof-producing ``rewrite``
mechanism, and finally tries to close the goal with ``rfl`` or
``assumption``.  Every rewrite is a kernel-checked equation; nothing is
trusted.
"""

from __future__ import annotations

from typing import List, Optional

from pylean.tactics.engine import TacticError, Goal
from pylean.kernel import (
    Expr,
    Const,
    Var,
    App,
    Pi,
    app_n,
    unfold_app,
    Reducer,
    TypeChecker,
    KernelError,
)

# lemmas usable as rewrite rules, in priority order: (name, ordered)
# ``ordered`` means the lemma is symmetric and is only applied when it
# decreases the term order (loop protection for commutativity)
SIMPLE_SIMP_LEMMAS = [
    ("add_zero", False),        # n + 0 = n
    ("zero_add", False),        # 0 + n = n
    ("mul_zero", False),        # n * 0 = 0
    ("zero_mul", False),        # 0 * n = 0
    ("mul_one", False),         # n * 1 = n
    ("one_mul", False),         # 1 * n = n
    ("mul_succ", False),        # n * succ m = n * m + n
    ("add_succ", False),        # n + succ m = succ (n + m)
    ("add_assoc", False),       # (a + b) + c = a + (b + c)
    ("add_right_comm", False),  # (a + b) + c = (a + c) + b
    ("mul_assoc", False),       # (a * b) * c = a * (b * c)
    ("left_distrib", False),    # (a + b) * c = a * c + b * c
    ("right_distrib", False),   # a * (b + c) = a * b + a * c
    ("sub_zero", False),        # n - 0 = n
    ("sub_succ", False),        # n - succ m = pred (n - m)
    ("succ_sub_one", False),    # succ n - 1 = n
    ("add_comm", True),         # n + m = m + n   (ordered)
    ("mul_comm", True),         # n * m = m * n   (ordered)
    # order lemmas: propositions rather than equations, so they are closing
    # rules (see _try_close_lemma) instead of rewrite rules
    ("le_refl", False),         # n <= n
    ("le_succ", False),         # n <= succ n
    ("zero_le", False),         # 0 <= m
    ("le_step", False),         # n <= m -> n <= succ m
    ("le_trans", False),        # a <= b -> b <= c -> a <= c
    ("le_antisymm", False),     # a <= b -> b <= a -> a = b
]


# The canonical priority of the default set, snapshotted when this module is
# imported: the order in SIMPLE_SIMP_LEMMAS above is the intended one, and a
# caller that supplies the same lemmas in another order must get the same
# simplification. A lemma outside the default set sorts after every known one,
# by name.
_SIMP_PRIORITY = {name: i for i, (name, _ordered) in enumerate(SIMPLE_SIMP_LEMMAS)}


def ordered_lemmas(lemmas):
    """``lemmas`` in canonical priority order, independent of input order.

    ``simp`` applies the first lemma that rewrites, so the iteration order is
    part of the algorithm's meaning: two registrations of the same set must not
    produce two normal forms. Sorting by the default set's priority (and then
    by name) makes the order a property of the lemma set, not of how it was
    assembled.
    """
    return sorted(lemmas,
                  key=lambda l: (_SIMP_PRIORITY.get(l[0], len(_SIMP_PRIORITY)),
                                 l[0]))


def _term_order(e: Expr) -> str:
    """A simple syntactic total order used for ordered rewriting."""
    return e.to_string()


def simp_goal(state) -> bool:
    """Simplify (and try to close) every remaining goal (round-robin over
    the goal list); returns True on progress."""
    from pylean.tactics.engine import TacticError, tactic_rfl, \
        tactic_assumption
    progress = False
    consecutive_no_progress = 0
    attempts = 0
    max_attempts = 256
    while state.goals and attempts < max_attempts:
        attempts += 1
        stepped = False
        # Close what is already closed before rewriting: a goal that is
        # reflexive (or a hypothesis) needs no lemma, and a rewrite could
        # otherwise move it away from the answer - `a * (b + c) = a * b + a * c`
        # becomes `X = X` after `right_distrib`, and `add_comm` used to rewrite
        # one side of that away instead of leaving it to rfl.
        before = len(state.goals)
        for closer in (tactic_rfl, tactic_assumption):
            try:
                closer()
            except TacticError:
                continue
            if len(state.goals) < before:
                progress = True
                stepped = True
                consecutive_no_progress = 0
                break
        if stepped:
            continue
        for lemma_name, ordered in ordered_lemmas(SIMPLE_SIMP_LEMMAS):
            decl = state.env.find(lemma_name)
            if decl is None:
                continue
            if _try_rewrite_lemma(state, lemma_name, decl.type, ordered):
                stepped = True
                progress = True
                consecutive_no_progress = 0
                break
            if _try_close_lemma(state, lemma_name, decl.type):
                stepped = True
                progress = True
                consecutive_no_progress = 0
                break
        if stepped:
            continue
        # nothing worked on goals[0]: rotate it to the back
        state.goals.append(state.goals.pop(0))
        consecutive_no_progress += 1
        if consecutive_no_progress >= max(2 * len(state.goals), 4):
            break
    return progress


def _try_rewrite_lemma(state, lemma_name: str, lemma_ty: Expr,
                       ordered: bool) -> bool:
    """Rewrite the goal once with ``lemma`` using first-order matching;
    returns True on success."""
    from pylean.automation.matching import lemma_pattern, match, instantiate_proof
    from pylean.kernel import unfold_app as _ua
    from pylean.kernel import Reducer as _R
    red = _R(state.env)
    pat = lemma_pattern(lemma_ty)
    if pat is None:
        return False
    num_binders, lhs_pattern, rhs_pattern = pat
    g = state.current
    goal_w = red.whnf(g.ty)

    # find the first occurrence position and the binding
    found = _find_match(goal_w, lhs_pattern, num_binders)
    if found is None:
        return False
    binding, path = found
    # (the ordered check is on the *instantiated* equation, below: the pattern's
    # own order is direction-blind, so `mul_comm` would rewrite `b * a` back to
    # `a * b` forever)
    proof = state.env.get(lemma_name).value
    concrete_proof = instantiate_proof(proof, binding, num_binders)
    # the concrete equation: instantiate the lemma's STATEMENT, not the
    # concrete proof's type.  For a lemma proved by ``rfl`` the inferred
    # type of ``lemma a`` is the reflexive ``a = a``, which would make the
    # rewrite a no-op that "succeeds" forever (a rewrite loop).
    concrete_eq = _instantiate_statement(lemma_ty, binding, num_binders)
    if concrete_eq is None:
        return False
    eq_ty, (_ty, lhs_c, rhs_c) = concrete_eq
    if lhs_c == rhs_c:
        return False
    if ordered and _term_order(lhs_c) <= _term_order(rhs_c):
        return False
    tc = TypeChecker(state.env, metas=state.metas)
    try:
        # the proof must really inhabit the instantiated statement
        tc.check(concrete_proof, eq_ty, state.current.ctx)
        _rewrite_with(state, _ty, lhs_c, rhs_c, concrete_proof, lemma_name)
        return True
    except (TacticError, KernelError):
        return False


def _instantiate_statement(lemma_ty: Expr, binding, num_binders: int):
    """Instantiate a lemma's ``Pi`` telescope with ``binding``; return
    ``(equation type, (ty, lhs, rhs))`` or None."""
    from pylean.kernel.substitution import instantiate
    from pylean.kernel import Pi, unfold_app as _ua
    if any(num_binders - 1 - i not in binding for i in range(num_binders)):
        return None
    ty = lemma_ty
    for i in range(num_binders):
        if not isinstance(ty, Pi):
            return None
        ty = instantiate(ty.codomain, binding[num_binders - 1 - i], 0)
    head, eq_args = _ua(ty)
    if not (isinstance(head, Const) and head.name == "Eq" and len(eq_args) == 3):
        return None
    return ty, eq_args


def _find_match(goal: Expr, pattern: Expr, num_binders: int):
    """Depth-first search for the first subterm matching ``pattern``."""
    from pylean.automation.matching import match
    def walk(node, path):
        if not isinstance(node, Var):
            b = match(pattern, node, num_binders)
            if b is not None:
                return (b, path)
        for i, child in enumerate(_children(node)):
            r = walk(child, path + (i,))
            if r is not None:
                return r
        return None
    return walk(goal, ())


def _contains(haystack: Expr, needle: Expr) -> bool:
    if haystack == needle:
        return True
    for node, _ in haystack._walk_with_depth():
        if node == needle:
            return True
    return False


def _lemma_conclusion(lemma_ty: Expr):
    """``(number of binders, conclusion)`` of a lemma's Pi telescope."""
    binders = 0
    ty = lemma_ty
    while isinstance(ty, Pi):
        binders += 1
        ty = ty.codomain
    return binders, ty


def _telescope_domain(lemma_ty: Expr, i: int) -> Expr:
    """The type of binder ``i`` (0 = outermost), under the whole telescope."""
    ty = lemma_ty
    for _ in range(i):
        ty = ty.codomain
    return ty.domain


def _merge_binding(a, b):
    out = dict(a)
    for key, value in b.items():
        if key in out and out[key] != value:
            return None
        out[key] = value
    return out


def _solve_binders_from_context(state, domains, num_binders, binding):
    """Fill unbound lemma binders from the local hypotheses.

    A binder whose type mentions another unbound binder (``le_trans``'s
    ``b``, which appears in both proof arguments) is left to the pass that
    matches those arguments: ``match`` treats every unbound binder as a
    pattern variable, so matching ``a <= b`` against a hypothesis binds
    ``b`` as a side effect.  The final kernel check of the assembled proof
    is what makes a wrong guess harmless - it only fails the tactic.
    """
    from pylean.automation.matching import match
    from pylean.kernel.substitution import lift
    hypotheses = state.current.hyps()
    binding = dict(binding)
    changed = True
    while changed:
        changed = False
        # innermost binder first: the proof arguments sit last in the
        # telescope and are what binds the data arguments they mention.
        # ``pos`` is the binder's position (0 = outermost); ``at`` is its
        # pattern index, which is what binding and match use (0 = innermost).
        for pos in range(num_binders - 1, -1, -1):
            at = num_binders - 1 - pos
            if at in binding:
                continue
            # domains[pos] lives under ``pos`` binders; lift it to the whole
            # telescope so its Var indices mean what match's pattern indices
            # mean
            pattern = lift(domains[pos], num_binders - pos)
            for idx, decl in reversed(hypotheses):
                found = match(pattern, decl.type, num_binders)
                if found is None:
                    continue
                merged = _merge_binding(binding, found)
                if merged is None:
                    continue
                merged[at] = decl.value if decl.value is not None else Var(idx)
                binding = merged
                changed = True
                break
    return binding


def _try_close_lemma(state, lemma_name: str, lemma_ty: Expr) -> bool:
    """Close the current goal with a non-equational lemma, if it applies.

    ``le_refl : forall n, n <= n`` is not a rewrite rule, but it is a proof of
    every instance of its conclusion.  The conclusion is matched against the
    goal, remaining binders are filled from the local hypotheses, and the
    instantiated proof is kernel-checked before it is assigned - a failing
    check just means "not applicable".
    """
    from pylean.automation.matching import match, instantiate_proof
    red = Reducer(state.env)
    g = state.current
    goal_ty = red.whnf(g.ty)
    num_binders, conclusion = _lemma_conclusion(lemma_ty)
    found = match(conclusion, goal_ty, num_binders)
    if found is None:
        return False
    domains = [_telescope_domain(lemma_ty, i) for i in range(num_binders)]
    binding = _solve_binders_from_context(state, domains, num_binders, found)
    if any(i not in binding for i in range(num_binders)):
        return False
    proof = state.env.get(lemma_name).value
    concrete = instantiate_proof(proof, binding, num_binders)
    tc = TypeChecker(state.env, metas=state.metas)
    try:
        tc.check(concrete, g.ty, g.ctx)
    except (TacticError, KernelError):
        return False
    state.assign_current(concrete)
    state.record("simp")
    return True


def _rewrite_with(state, ty, lhs, rhs, proof, label) -> None:
    """Rewrite one occurrence of ``lhs`` in the goal to ``rhs`` using the
    equation proof ``proof`` (proof-producing via eq_subst).

    The motive is ``fun x => goal'[lhs@path := x]`` where ``goal'`` is the
    goal lifted under the motive binder; the remaining subgoal proves the
    rewritten goal.
    """
    from pylean.kernel.substitution import lift, instantiate
    from pylean.kernel import Reducer as _Reducer
    red = _Reducer(state.env)
    g = state.current
    goal_w = red.whnf(g.ty)
    found = _find_match(goal_w, lhs, 0)
    if found is None:
        # fall back to a literal occurrence search
        occ = list(_occurrences(goal_w, lhs))
        if not occ:
            raise TacticError("rewrite: no occurrence", "rewrite")
        path = occ[0]
        lifted = lift(goal_w, 1)
        motive_body = _replace_at_path(lifted, path)
    else:
        binding, path = found
        lifted = lift(goal_w, 1)
        motive_body = _replace_at_path(lifted, path)
    motive = nlam_safe("__x", lift(ty, 1), motive_body)
    new_goal_ty = instantiate(motive_body, rhs, 0)
    new_mvar = state.metas.new_meta(new_goal_ty, len(g.ctx))
    lvl = _lvl_of(state, ty)
    # eq_subst produces ``P b`` from ``P a``; the goal is ``P a`` (it
    # contains ``lhs``), so transport along the SYMMETRIC equation and
    # open the subgoal ``P b``
    symm = app_n(Const("eq_symm"), [ty, lhs, rhs, proof])
    subst_proof = app_n(Const("eq_subst"),
                        [ty, rhs, lhs, motive, symm, new_mvar])
    tc = TypeChecker(state.env, metas=state.metas)
    tc.check(subst_proof, g.ty, g.ctx)
    state.assign_current(subst_proof)
    state.goals.append(Goal(g.ctx, new_goal_ty, new_mvar, g.name))


def _replace_at_path(e: Expr, path: tuple) -> Expr:
    """Replace the subterm at ``path`` by ``Var(0)`` (the motive binder)."""
    if not path:
        return Var(0)
    children = _children(e)
    i, rest = path[0], path[1:]
    new_children = []
    for j, c in enumerate(children):
        if j == i:
            new_children.append(_replace_at_path(c, rest))
        else:
            new_children.append(c)
    return _rebuild(e, new_children)


def nlam_safe(name, ty, body):
    from pylean.kernel import Lam
    return Lam(name, ty, body)


def _lvl_of(state, ty):
    from pylean.kernel import Sort, TypeChecker as _TC, Reducer as _Reducer
    tc = _TC(state.env, metas=state.metas)
    s = _Reducer(state.env).whnf(tc.infer(ty, state.current.ctx))
    if isinstance(s, Sort):
        return s.level
    raise TacticError("expected a type", "simp")


def _occurrences(e: Expr, needle: Expr, path: tuple = ()):
    """Positions (child-index paths) where ``needle`` occurs as a subterm."""
    out = []
    if e == needle:
        out.append(path)
    for i, child in enumerate(_children(e)):
        out.extend(_occurrences(child, needle, path + (i,)))
    return out


def _children(e: Expr):
    return list(e.children())


def _replace_at(e: Expr, needle: Expr, replacement: Expr, path: tuple) -> Expr:
    """Replace the subterm at ``path`` by ``replacement`` (the replacement
    lives under the motive binder)."""
    from pylean.kernel import App
    from pylean.kernel.substitution import lift
    if not path:
        return lift(replacement, _depth_of(e, needle))
    children = _children(e)
    i, rest = path[0], path[1:]
    new_children = []
    for j, c in enumerate(children):
        if j == i:
            new_children.append(_replace_at(c, needle, replacement, rest))
        else:
            new_children.append(c)
    return _rebuild(e, new_children)


def _depth_of(e: Expr, needle: Expr) -> int:
    return 0


def _rebuild(e: Expr, children: list) -> Expr:
    from pylean.kernel import App, Lam, Pi, Let, Sort, Var, Const, Meta
    if isinstance(e, App):
        return App(children[0], children[1])
    if isinstance(e, Lam):
        return Lam(e.name, children[0], children[1], e.info)
    if isinstance(e, Pi):
        return Pi(e.name, children[0], children[1], e.info)
    if isinstance(e, Let):
        return Let(e.name, children[0], children[1], children[2])
    return e
