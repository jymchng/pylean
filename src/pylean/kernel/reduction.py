"""Reduction: weak-head and full normalisation.

Supported reduction rules (all of them are part of the trusted kernel):

* beta   -- ``(fun x => b) a`` reduces to ``b[a/x]``.
* delta  -- a reducible constant with a definition unfolds to its value.
* zeta   -- ``let x : T := v in b`` reduces to ``b[v/x]``.
* iota   -- a recursor applied to a constructor application reduces to the
  corresponding minor premise applied to the fields (with recursive calls
  inserted for recursive fields).

Every step consumes one unit of *fuel*; exhaustion raises
:class:`ReductionError`, which is a :class:`KernelError` naming the term and
the budget (the kernel fails closed on resource exhaustion, and a term that
grows under reduction is a bounded, typed failure rather than a hang).
"""

from __future__ import annotations

from typing import List, Optional, Tuple

from pylean.kernel.errors import KernelError
from pylean.kernel.environment import (
    Environment,
    DefDecl,
    ConstructorDecl,
    RecursorDecl,
)
from pylean.kernel.expressions import (
    Expr,
    App,
    Lam,
    Pi,
    Let,
    Sort,
    Var,
    Const,
    Meta,
    app_n,
    unfold_app,
)
from pylean.kernel.substitution import instantiate, instantiate_many
from pylean.kernel.universes import substitute_levels

DEFAULT_FUEL = 200_000


class ReductionError(KernelError):
    """Raised when reduction runs out of fuel or encounters an inconsistent
    environment.

    It is a :class:`KernelError` (kind ``reduction``), so callers that catch
    kernel errors -- and the CLI that renders them -- see an exhausted budget
    as a typed kernel rejection, while ``except ReductionError`` keeps
    working for the reduction-specific sites.
    """

    def __init__(self, message: str, expr: Optional[Expr] = None) -> None:
        super().__init__(message, kind="reduction", expr=expr)


class Reducer:
    """Performs reduction inside a fixed environment."""

    def __init__(self, env: Environment, fuel: int = DEFAULT_FUEL) -> None:
        self.env = env
        self.fuel = fuel
        self.steps = 0

    # -- fuel -----------------------------------------------------------------
    def _tick(self, expr: Optional[Expr] = None) -> None:
        self.steps += 1
        if self.steps > self.fuel:
            shown = expr.to_string() if expr is not None else "<term>"
            raise ReductionError(
                "reduction fuel exhausted after %d steps (budget %d) while "
                "reducing %s" % (self.steps, self.fuel, shown), expr)

    # -- weak head normal form -------------------------------------------------
    def whnf(self, e: Expr) -> Expr:
        """Reduce ``e`` until its head is no longer reducible."""
        while True:
            nxt = self._step(e)
            if nxt is None:
                return e
            e = nxt

    def _step(self, e: Expr) -> Optional[Expr]:
        """One reduction step at the head; ``None`` when stuck."""
        if isinstance(e, Let):
            self._tick(e)
            return instantiate(e.body, e.value)          # zeta

        if isinstance(e, App):
            head, args = unfold_app(e)
            if isinstance(head, Let):
                self._tick(e)
                return app_n(instantiate(head.body, head.value), args)
            head_w = self.whnf(head)
            if head_w is not head:
                return app_n(head_w, args)
            if isinstance(head_w, Lam) and args:
                self._tick(e)
                return app_n(instantiate(head_w.body, args[0]), args[1:])  # beta
            if isinstance(head_w, Const):
                return self._step_const_app(head_w, args)
            return None

        if isinstance(e, Const):
            return self._unfold_const(e)                 # delta

        return None

    # -- delta / iota at a constant spine ----------------------------------------
    def _step_const_app(self, head: Const, args: List[Expr]) -> Optional[Expr]:
        decl = self.env.find(head.name)

        if isinstance(decl, DefDecl) and decl.reducible:
            self._tick(app_n(head, args))
            mapping = {name: lv for name, lv in zip(decl.levels, head.levels)}
            from pylean.kernel.expressions import substitute_levels_in_expr
            value = substitute_levels_in_expr(decl.value, mapping)
            return app_n(value, args)

        if isinstance(decl, RecursorDecl):
            expected = decl.num_min_args + 1
            if len(args) < expected:
                return None
            target = args[expected - 1]
            target_whnf = self.whnf(target)
            if target_whnf is not target:
                rebuilt = args[:expected - 1] + [target_whnf] + args[expected:]
                return app_n(head, rebuilt)
            reduced = self._iota(decl, head, args[:expected], target_whnf)
            if reduced is None:
                return None
            return app_n(reduced, args[expected:])

        return None

    # -- delta -----------------------------------------------------------------
    def _unfold_const(self, c: Const) -> Optional[Expr]:
        decl = self.env.find(c.name)
        if isinstance(decl, DefDecl) and decl.reducible:
            self._tick(c)
            mapping = {name: lv for name, lv in zip(decl.levels, c.levels)}
            from pylean.kernel.expressions import substitute_levels_in_expr
            value = substitute_levels_in_expr(decl.value, mapping)
            return value
        return None

    # -- iota ------------------------------------------------------------------
    def _iota(self, rec: RecursorDecl, head: Const, args: List[Expr],
              target: Expr) -> Optional[Expr]:
        ctor_head, ctor_args = unfold_app(target)
        if not isinstance(ctor_head, Const):
            return None
        ctor_decl = self.env.find(ctor_head.name)
        if not isinstance(ctor_decl, ConstructorDecl):
            return None
        if ctor_decl.induct != rec.induct:
            raise ReductionError(
                "recursor %s applied to constructor %s of %s"
                % (rec.name, ctor_head.name, ctor_decl.induct), target)

        num_params = rec.num_params
        num_motives = rec.num_motives
        num_ctors = rec.num_ctors
        params = args[:num_params]
        motives = args[num_params: num_params + num_motives]
        methods = args[num_params + num_motives:
                       num_params + num_motives + num_ctors]

        if len(ctor_args) < num_params:
            raise ReductionError(
                "constructor %s under-applied in iota reduction" % ctor_head.name,
                target)

        fields = ctor_args[num_params:]

        # the method of this constructor, applied to all fields first and
        # then to the recursive calls of the recursive fields (Lean layout).
        # `mutual_index` is the method's position in the block's method list;
        # for an ordinary recursor it is unset and `index` is that position.
        method_index = ctor_decl.mutual_index
        if method_index < 0:
            method_index = ctor_decl.index
        method = methods[method_index]
        rec_levels = head.levels
        index_args = self._ctor_index_args(ctor_decl, ctor_args)

        result = method
        for field in fields:
            result = App(result, field)
        for pos in ctor_decl.recursive_fields:
            field = fields[pos]
            rec_call_args = list(params) + list(motives) + list(methods) \
                + list(index_args) + [field]
            result = App(result, app_n(Const(rec.name, rec_levels),
                                       rec_call_args))
        # A field of another member of the mutual block: its induction
        # hypothesis is the recursive result of that member's own recursor,
        # applied to the same motives and methods.
        for pos, member in ctor_decl.mutual_fields:
            field = fields[pos]
            rec_call_args = list(params) + list(motives) + list(methods) \
                + [field]
            result = App(result, app_n(Const(member + ".rec", rec_levels),
                                       rec_call_args))
        self._tick(target)
        return result

    def _ctor_index_args(self, ctor: ConstructorDecl,
                         ctor_args: List[Expr]) -> List[Expr]:
        """Index arguments of the constructor's result type, instantiated at
        the parameters and fields of this application."""
        ty = ctor.type
        telescope_count = 0
        while isinstance(ty, Pi):
            telescope_count += 1
            ty = ty.codomain
        spine_head, spine_args = unfold_app(ty)
        num_params = self.env.get(ctor.induct).num_params
        index_args = spine_args[num_params:]
        if not index_args:
            return []
        if len(ctor_args) != telescope_count:
            raise ReductionError(
                "cannot compute index arguments for under-applied constructor "
                + ctor.name, None)
        return [instantiate_many(a, list(ctor_args)) for a in index_args]

    # -- full normalisation -------------------------------------------------------
    def nf(self, e: Expr) -> Expr:
        """Full normalisation (whnf at every position)."""
        e = self.whnf(e)
        if isinstance(e, App):
            return App(self.nf(e.fn), self.nf(e.arg))
        if isinstance(e, Lam):
            return Lam(e.name, self.nf(e.domain), self.nf(e.body), e.info)
        if isinstance(e, Pi):
            return Pi(e.name, self.nf(e.domain), self.nf(e.codomain), e.info)
        if isinstance(e, Let):
            # whnf should have zeta-reduced this; keep for safety
            return self.nf(instantiate(e.body, e.value))
        return e

    # -- helpers used by tactics ----------------------------------------------------
    def is_constructor_app(self, e: Expr) -> Optional[Tuple[Const, List[Expr]]]:
        """If ``whnf(e)`` is a constructor application, return it."""
        w = self.whnf(e)
        head, args = unfold_app(w)
        if isinstance(head, Const):
            decl = self.env.find(head.name)
            if isinstance(decl, ConstructorDecl):
                return (head, args)
        return None

    def is_lambda(self, e: Expr) -> bool:
        return isinstance(self.whnf(e), Lam)
