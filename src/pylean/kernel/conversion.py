"""Definitional equality (conversion checking).

Two terms are definitionally equal when they reduce to the same normal
form.  The checker implements:

* beta, delta, zeta and iota reductions via :class:`pylean.kernel.reduction.Reducer`;
* eta equality for lambdas;
* universe-aware comparison of sorts and constants;
* metavariable-aware comparison when an elaboration :class:`MetaContext`
  is supplied.

A shared *budget* bounds the total work; exhaustion is reported as "not
equal" (fail closed) and surfaced to the caller.
"""

from __future__ import annotations

from typing import Optional

from pylean.kernel.environment import Environment, DefDecl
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
from pylean.kernel.reduction import Reducer, ReductionError
from pylean.kernel.universes import (
    level_le,
    level_is_def_eq,
    substitute_levels,
)
from pylean.elaboration.metavariables import MetaContext

DEFAULT_BUDGET = 100_000


class Converter:
    """Definitional equality for kernel expressions."""

    def __init__(self, env: Environment, budget: int = DEFAULT_BUDGET,
                 metas: Optional[MetaContext] = None) -> None:
        self.env = env
        self.reducer = Reducer(env)
        self.budget = budget
        self.metas = metas

    # -- budget ----------------------------------------------------------------
    def _spend(self) -> None:
        self.budget -= 1
        if self.budget < 0:
            raise ReductionError("conversion budget exhausted")

    # -- entry point ------------------------------------------------------------
    def is_def_eq(self, e1: Expr, e2: Expr, depth: int = 0) -> bool:
        """Are ``e1`` and ``e2`` definitionally equal?"""
        try:
            return self._is_def_eq(e1, e2, depth)
        except ReductionError:
            return False

    # -- metavariable support -----------------------------------------------------
    def _deref(self, e: Expr) -> Expr:
        if self.metas is None:
            return e
        return self.metas.deref(e)

    # -- core algorithm --------------------------------------------------------------
    def _is_def_eq(self, e1: Expr, e2: Expr, depth: int) -> bool:
        self._spend()
        if depth > 200:
            return False
        e1 = self._deref(e1)
        e2 = self._deref(e2)
        if e1 == e2:
            return True

        # metavariables (elaboration only)
        if isinstance(e1, Meta) or isinstance(e2, Meta):
            return self._meta_eq(e1, e2)

        # zeta
        if isinstance(e1, Let):
            return self._is_def_eq_app_lexpr(e1, e2, depth)
        if isinstance(e2, Let):
            return self._is_def_eq_app_lexpr(e2, e1, depth)

        # whnf both sides lazily
        w1 = self.reducer.whnf(e1)
        w2 = self.reducer.whnf(e2)
        if w1 == w2:
            return True
        if isinstance(w1, Let):
            return self._is_def_eq_app_lexpr(w1, w2, depth)
        if isinstance(w2, Let):
            return self._is_def_eq_app_lexpr(w2, w1, depth)

        # sorts
        if isinstance(w1, Sort) and isinstance(w2, Sort):
            return level_is_def_eq(w1.level, w2.level)

        # variables (free = local context entries, identical indices)
        if isinstance(w1, Var) and isinstance(w2, Var):
            return w1.index == w2.index

        # metavariables again (whnf may have exposed them)
        if isinstance(w1, Meta) or isinstance(w2, Meta):
            return self._meta_eq(w1, w2)

        # eta: Lam vs non-Lam (before the constant branch so that
        # `succ` ~ (fun x => succ x) holds)
        if isinstance(w1, Lam) and not isinstance(w2, (Lam, Pi)):
            return self._eta_eq(w1, w2, depth)
        if isinstance(w2, Lam) and not isinstance(w1, (Lam, Pi)):
            return self._eta_eq(w2, w1, depth)

        # constants: same name (up to levels) or unfold to definitions
        if isinstance(w1, Const) and isinstance(w2, Const):
            if w1.name == w2.name:
                if len(w1.levels) != len(w2.levels):
                    return False
                return all(level_is_def_eq(a, b)
                           for a, b in zip(w1.levels, w2.levels))
            return self._delta_eq(w1, w2, depth)

        if isinstance(w1, Const):
            return self._delta_eq(w1, None, depth, other=w2)
        if isinstance(w2, Const):
            return self._delta_eq(w2, None, depth, other=w1)

        # lambdas / pis
        if isinstance(w1, Lam) and isinstance(w2, Lam):
            if not self._is_def_eq(w1.domain, w2.domain, depth + 1):
                return False
            return self._is_def_eq(w1.body, w2.body, depth + 1)

        if isinstance(w1, Pi) and isinstance(w2, Pi):
            if not self._is_def_eq(w1.domain, w2.domain, depth + 1):
                return False
            return self._is_def_eq(w1.codomain, w2.codomain, depth + 1)

        # applications
        if isinstance(w1, App) and isinstance(w2, App):
            return self._app_eq(w1, w2, depth)

        return False

    def _is_def_eq_app_lexpr(self, let: Let, other: Expr, depth: int) -> bool:
        # zeta-expand the let
        from pylean.kernel.substitution import instantiate
        expanded = instantiate(let.body, let.value)
        return self._is_def_eq(expanded, other, depth)

    def _delta_eq(self, c1: Const, c2: Optional[Const], depth: int,
                  other: Optional[Expr] = None) -> bool:
        """Try unfolding ``c1`` (a constant) and retry."""
        decl = self.env.find(c1.name)
        if not isinstance(decl, DefDecl):
            return False
        if not decl.reducible:
            return False
        mapping = {name: lv for name, lv in zip(decl.levels, c1.levels)}
        from pylean.kernel.expressions import substitute_levels_in_expr
        value = substitute_levels_in_expr(decl.value, mapping)
        if other is not None:
            return self._is_def_eq(value, other, depth + 1)
        assert c2 is not None
        return self._is_def_eq(value, c2, depth + 1)

    def _meta_eq(self, e1: Expr, e2: Expr) -> bool:
        if self.metas is None:
            return e1 == e2
        return self.metas.def_eq_with_metas(e1, e2, self._is_def_eq)

    def _eta_eq(self, lam: Lam, other: Expr, depth: int) -> bool:
        """``fun x => f x`` is definitionally equal to ``f``."""
        expanded = App(lift_term(other, 1), Var(0))
        return self._is_def_eq(lam.body, expanded, depth + 1)

    def _app_eq(self, a1: App, a2: App, depth: int) -> bool:
        # compare spines: heads first, then arguments pairwise
        h1, args1 = unfold_app(a1)
        h2, args2 = unfold_app(a2)
        if len(args1) != len(args2):
            return False
        if not self._is_def_eq(h1, h2, depth + 1):
            return False
        for x, y in zip(args1, args2):
            if not self._is_def_eq(x, y, depth + 1):
                return False
        return True


def lift_term(e: Expr, n: int) -> Expr:
    from pylean.kernel.substitution import lift
    return lift(e, n)
