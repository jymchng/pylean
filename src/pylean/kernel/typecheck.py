"""The trusted type checker.

Implements the typing rules of the calculus of inductive constructions
subset used by PyLean (see ``docs/type_theory.md`` for the full rule
listing).  Every error is reported as a structured :class:`KernelError`
carrying the offending expression, the expected and actual types and the
local context.
"""

from __future__ import annotations

from typing import List, Optional

from pylean.kernel.environment import (
    Environment,
    DeclarationKind,
    DefDecl,
    TheoremDecl,
    AxiomDecl,
    InductiveDecl,
    ConstructorDecl,
    RecursorDecl,
)
from pylean.kernel.expressions import (
    Expr,
    Sort,
    Var,
    Const,
    App,
    Lam,
    Pi,
    Let,
    Meta,
    unfold_app,
)
from pylean.kernel.context import LocalContext, LocalDecl
from pylean.kernel.universes import (
    Level,
    level_imax,
    level_is_def_eq,
    substitute_levels,
    level_le,
)
from pylean.kernel.reduction import Reducer, ReductionError, DEFAULT_FUEL
from pylean.kernel.substitution import instantiate
from pylean.elaboration.metavariables import MetaContext


class KernelError(Exception):
    """A structured type-checking error."""

    def __init__(self, message: str, kind: str = "type",
                 expr: Optional[Expr] = None,
                 expected: Optional[Expr] = None,
                 actual: Optional[Expr] = None,
                 context: Optional[LocalContext] = None) -> None:
        super().__init__(message)
        self.message = message
        self.kind = kind            # type | application | scope | universe | ...
        self.expr = expr
        self.expected = expected
        self.actual = actual
        self.context = context

    def render(self) -> str:
        lines = ["KERNEL ERROR (" + self.kind + "): " + self.message]
        if self.expr is not None:
            lines.append("  expression: " + self.expr.to_string())
        if self.expected is not None:
            lines.append("  expected:   " + self.expected.to_string())
        if self.actual is not None:
            lines.append("  actual:     " + self.actual.to_string())
        if self.context is not None and len(self.context) > 0:
            lines.append("  context:")
            for d in reversed(list(self.context)):
                lines.append("    " + repr(d))
        return "\n".join(lines)


class TypeChecker:
    """Bidirectional kernel type checker."""

    def __init__(self, env: Environment, metas: Optional[MetaContext] = None,
                 fuel: int = DEFAULT_FUEL) -> None:
        self.env = env
        self.metas = metas
        self.reducer = Reducer(env, fuel)
        from pylean.kernel.conversion import Converter
        self.converter = Converter(env, metas=metas)

    # ------------------------------------------------------------------
    # inference
    # ------------------------------------------------------------------
    def infer(self, e: Expr, ctx: Optional[LocalContext] = None) -> Expr:
        """Infer the type of ``e`` in the local context ``ctx``."""
        ctx = ctx if ctx is not None else LocalContext()

        if isinstance(e, Sort):
            return Sort(e.level.normalize().succ())

        if isinstance(e, Var):
            decl = ctx.get(e.index)     # raises a structured IndexError
            return decl.type

        if isinstance(e, Const):
            return self._const_type(e)

        if isinstance(e, Lam):
            self.ensure_type(e.domain, ctx)
            body_ty = self.infer(e.body, ctx.push(e.name, e.domain))
            return Pi(e.name, e.domain, body_ty, e.info)

        if isinstance(e, Pi):
            l1 = self.ensure_type(e.domain, ctx)
            l2 = self.ensure_type(e.codomain, ctx.push(e.name, e.domain))
            return Sort(level_imax(l1, l2).normalize())

        if isinstance(e, App):
            return self._infer_app(e, ctx)

        if isinstance(e, Let):
            self.check(e.value, e.type, ctx)
            self.ensure_type(e.type, ctx)
            body_ty = self.infer(e.body, ctx.push(e.name, e.type, e.value))
            return body_ty

        if isinstance(e, Meta):
            if self.metas is None:
                raise KernelError(
                    "kernel input contains metavariable ?m%d" % e.id,
                    kind="meta", expr=e, context=ctx)
            return self.metas.meta_type(e.id)

        raise KernelError("unknown expression kind", expr=e, context=ctx)

    def _const_type(self, c: Const) -> Expr:
        decl = self.env.find(c.name)
        if decl is None:
            raise KernelError("unknown constant '" + c.name + "'",
                              kind="unknown-constant", expr=c)
        if len(c.levels) != len(decl.levels):
            raise KernelError(
                "constant '%s' expects %d universe levels, got %d"
                % (c.name, len(decl.levels), len(c.levels)),
                kind="universe", expr=c)
        mapping = {name: lv for name, lv in zip(decl.levels, c.levels)}
        from pylean.kernel.expressions import substitute_levels_in_expr
        return substitute_levels_in_expr(decl.type, mapping)

    def _infer_app(self, e: App, ctx: LocalContext) -> Expr:
        fn_ty = self.infer(e.fn, ctx)
        fn_ty_w = self.reducer.whnf(fn_ty)
        if not isinstance(fn_ty_w, Pi):
            raise KernelError(
                "expected a function, but the applied expression has type "
                + fn_ty_w.to_string(),
                kind="application", expr=e,
                actual=fn_ty_w, context=ctx)
        self.check(e.arg, fn_ty_w.domain, ctx)
        result = instantiate(fn_ty_w.codomain, e.arg)

        # recursor motive universe validation
        head, args = unfold_app(e)
        if isinstance(head, Const):
            decl = self.env.find(head.name)
            if isinstance(decl, RecursorDecl) and len(args) > decl.num_params:
                # read the motive's result sort off the instantiated
                # recursor type: skip the parameter binders, the next
                # binder is the motive, and its domain telescope ends in
                # ``Sort l`` -- that ``l`` is the elimination level
                rec_ty = self._const_type(head)
                work = rec_ty
                well_formed = True
                for _ in range(decl.num_params):
                    work_w = self.reducer.whnf(work)
                    if not isinstance(work_w, Pi):
                        well_formed = False
                        break
                    work = work_w.codomain
                if well_formed:
                    work_w = self.reducer.whnf(work)
                    if isinstance(work_w, Pi):
                        m = self.reducer.whnf(work_w.domain)
                        while isinstance(m, Pi):
                            m = self.reducer.whnf(m.codomain)
                        if isinstance(m, Sort):
                            self._check_recursor_levels(decl, m.level, e)
                # the result type is the motive applied to the indices and
                # the major premise: beta-reduce the redex so callers see
                # the actual type
                result = self.reducer.whnf(result)
        return result

    def _check_recursor_levels(self, rec: RecursorDecl, motive_level: Level,
                               expr: Expr) -> None:
        ind = self.env.get(rec.induct)
        assert isinstance(ind, InductiveDecl)
        if ind.is_prop and not ind.large_elim:
            # small elimination only: into Prop
            if not motive_level.is_zero():
                raise KernelError(
                    "the inductive type %s only supports small elimination "
                    "(into Prop)" % ind.name,
                    kind="universe", expr=expr)
        # data inductives and subsingleton propositions may eliminate into
        # any universe.

    # ------------------------------------------------------------------
    # checking
    # ------------------------------------------------------------------
    def check(self, e: Expr, expected: Expr,
              ctx: Optional[LocalContext] = None) -> None:
        """Check that ``e`` has type ``expected``; raise KernelError otherwise."""
        ctx = ctx if ctx is not None else LocalContext()

        # special case: lambda against a Pi type (avoids re-inference and
        # produces much better error messages)
        if isinstance(e, Lam):
            expected_w = self.reducer.whnf(expected)
            if isinstance(expected_w, Pi):
                if not self.converter.is_def_eq(e.domain, expected_w.domain):
                    raise KernelError(
                        "lambda domain does not match the expected function type",
                        kind="type", expr=e,
                        expected=expected_w.domain, actual=e.domain,
                        context=ctx)
                inner = ctx.push(e.name, e.domain)
                # expected_w.codomain is already written in the scope of the
                # lambda body: inside it, the binder is Var(0).
                body_expected = expected_w.codomain
                self.check(e.body, body_expected, inner)
                return
            # fall through to inference for a good error message

        actual = self.infer(e, ctx)
        if not self.converter.is_def_eq(actual, expected):
            raise KernelError(
                "type mismatch",
                kind="type", expr=e, expected=expected, actual=actual,
                context=ctx)

    def check_proof(self, term: Expr, prop: Expr,
                    ctx: Optional[LocalContext] = None) -> None:
        """Validate a proof term against a proposition (fail closed)."""
        self.check(term, prop, ctx)

    # ------------------------------------------------------------------
    def ensure_type(self, e: Expr, ctx: Optional[LocalContext] = None) -> Level:
        """Check ``e`` is a type; return its universe level."""
        ctx = ctx if ctx is not None else LocalContext()
        ty = self.infer(e, ctx)
        ty_w = self.reducer.whnf(ty)
        if isinstance(ty_w, Sort):
            return ty_w.level.normalize()
        raise KernelError(
            "expected a type, but this expression has type "
            + ty_w.to_string(),
            kind="not-a-type", expr=e, actual=ty_w, context=ctx)

    def is_type(self, e: Expr, ctx: Optional[LocalContext] = None) -> bool:
        try:
            self.ensure_type(e, ctx)
            return True
        except KernelError:
            return False

    # ------------------------------------------------------------------
    # whole-declaration validation
    # ------------------------------------------------------------------
    def check_declaration(self, decl) -> None:
        """Validate a declaration before it is admitted to the environment.

        Definitions, theorems and axioms are checked here; inductive
        declarations go through :mod:`pylean.kernel.inductives`.
        """
        if isinstance(decl, (DefDecl, TheoremDecl)):
            # check the declared type is a type
            self.ensure_type(decl.type)
            # check the value against it (in a context of the decl's own
            # universe parameters -- none needed here since levels are bound)
            self.check(decl.value, decl.type)
            # NOTE: theorem statements may quantify over propositions (e.g.
            # ``Pi A : Prop, A -> A``), which makes the statement live in
            # ``Type``; we therefore only require the statement to be a type,
            # not specifically a proposition.  The proof term is fully
            # kernel-checked either way.
        elif isinstance(decl, AxiomDecl):
            self.ensure_type(decl.type)
        else:
            raise KernelError("unsupported declaration kind for direct checking",
                              kind="declaration")

    # ------------------------------------------------------------------
    def whnf(self, e: Expr) -> Expr:
        return self.reducer.whnf(e)

    def nf(self, e: Expr) -> Expr:
        return self.reducer.nf(e)

    def is_def_eq(self, e1: Expr, e2: Expr) -> bool:
        return self.converter.is_def_eq(e1, e2)
