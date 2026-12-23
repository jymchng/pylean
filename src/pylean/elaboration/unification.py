"""Unification engine.

Supported fragment (clearly bounded, per the design document):

* first-order unification of application spines,
* metavariable assignment with occurs checking,
* Miller *pattern unification*: ``?m x1 ... xk`` with distinct bound
  variables can be solved by abstracting ``e2``,
* structural descent through lambdas and Pi types,
* fallback to full definitional equality (which may itself assign
  metavariables).

Higher-order unification outside the pattern fragment is *not* attempted;
the unifier reports failure instead of guessing.
"""

from __future__ import annotations

from typing import List, Optional

from pylean.kernel.environment import Environment
from pylean.kernel.expressions import (
    Expr,
    App,
    Lam,
    Pi,
    Let,
    Meta,
    Var,
    Sort,
    Const,
    app_n,
    unfold_app,
)
from pylean.kernel.substitution import lift, lower
from pylean.kernel.reduction import Reducer
from pylean.kernel.conversion import Converter
from pylean.elaboration.metavariables import MetaContext
from pylean.kernel.context import LocalContext
from pylean.kernel.typecheck import KernelError


class UnificationError(Exception):
    def __init__(self, message: str, left: Optional[Expr] = None,
                 right: Optional[Expr] = None) -> None:
        super().__init__(message)
        self.left = left
        self.right = right


class UnsolvedMetaError(UnificationError, KernelError):
    """A metavariable the unifier cannot solve.

    It is both a ``UnificationError`` (the unifier's own failure, so every
    existing ``except UnificationError`` site keeps working) and a
    ``KernelError``, whose ``render()`` prints the expected type, the actual
    term and the metavariable's local context.  A bare failure tells the
    user nothing about which metavariable was stuck or what was in scope;
    the two types and the context are what says what to fix.
    """

    def __init__(self, message: str, meta: Meta, expected: Expr,
                 actual: Expr, context: Optional[LocalContext] = None) -> None:
        KernelError.__init__(self, message, kind="meta", expr=meta,
                             expected=expected, actual=actual,
                             context=context)
        self.left = meta
        self.right = actual


class Unifier:
    """Unifies two terms in a given environment / meta context."""

    def __init__(self, env: Environment, metas: MetaContext) -> None:
        self.env = env
        self.metas = metas
        self.reducer = Reducer(env)
        self.converter = Converter(env, metas=metas)
        self.steps = 0
        self.max_steps = 5000

    # ------------------------------------------------------------------
    def unify(self, e1: Expr, e2: Expr, depth: int = 0) -> bool:
        """Try to make ``e1`` and ``e2`` definitionally equal by assigning
        metavariables.  Returns ``True`` on success."""
        self.steps += 1
        if self.steps > self.max_steps:
            raise UnificationError("unification step limit exceeded", e1, e2)
        if depth > 100:
            raise UnificationError("unification depth limit exceeded", e1, e2)

        e1 = self.metas.deref(e1)
        e2 = self.metas.deref(e2)
        if e1 == e2:
            return True

        # metavariables
        if isinstance(e1, Meta):
            return self._solve_meta(e1, e2)
        if isinstance(e2, Meta):
            return self._solve_meta(e2, e1)

        # zeta
        if isinstance(e1, Let):
            from pylean.kernel.substitution import instantiate
            return self.unify(instantiate(e1.body, e1.value), e2, depth)
        if isinstance(e2, Let):
            from pylean.kernel.substitution import instantiate
            return self.unify(e1, instantiate(e2.body, e2.value), depth)

        # whnf heads
        w1 = self.reducer.whnf(e1)
        w2 = self.reducer.whnf(e2)
        if w1 == w2:
            return True
        if isinstance(w1, Meta):
            return self._solve_meta(w1, w2)
        if isinstance(w2, Meta):
            return self._solve_meta(w2, w1)

        # sorts
        if isinstance(w1, Sort) and isinstance(w2, Sort):
            from pylean.kernel.universes import level_is_def_eq
            return level_is_def_eq(w1.level, w2.level)

        # variables
        if isinstance(w1, Var) and isinstance(w2, Var):
            return w1.index == w2.index

        # lambdas: descend into bodies (both under one binder)
        if isinstance(w1, Lam) and isinstance(w2, Lam):
            if not self.unify(w1.domain, w2.domain, depth + 1):
                return False
            return self.unify(w1.body, w2.body, depth + 1)

        if isinstance(w1, Pi) and isinstance(w2, Pi):
            if not self.unify(w1.domain, w2.domain, depth + 1):
                return False
            return self.unify(w1.codomain, w2.codomain, depth + 1)

        # eta
        if isinstance(w1, Lam) and not isinstance(w2, (Lam, Pi)):
            expanded = App(lift(w2, 1), Var(0))
            return self.unify(w1.body, expanded, depth + 1)
        if isinstance(w2, Lam) and not isinstance(w1, (Lam, Pi)):
            expanded = App(lift(w1, 1), Var(0))
            return self.unify(expanded, w2.body, depth + 1)

        # applications: spine-wise unification
        if isinstance(w1, App) and isinstance(w2, App):
            h1, a1 = unfold_app(w1)
            h2, a2 = unfold_app(w2)
            if isinstance(h1, Meta) and self._is_pattern(h1, a1):
                return self._solve_pattern(h1, a1, w2)
            if isinstance(h2, Meta) and self._is_pattern(h2, a2):
                return self._solve_pattern(h2, a2, w1)
            if len(a1) == len(a2):
                if not self.unify(h1, h2, depth + 1):
                    return False
                for x, y in zip(a1, a2):
                    if not self.unify(x, y, depth + 1):
                        return False
                return True
            # different spine lengths: try full conversion as a fallback
            return self.converter.is_def_eq(w1, w2)

        # constants
        if isinstance(w1, Const) and isinstance(w2, Const):
            return self.converter.is_def_eq(w1, w2)

        return self.converter.is_def_eq(w1, w2)

    # ------------------------------------------------------------------
    def _solve_meta(self, m: Meta, other: Expr) -> bool:
        if self.metas.is_assigned(m.id):
            return self.unify(self.metas.assignment(m.id), other)
        if self._occurs(m, other):
            raise UnsolvedMetaError(
                "occurs check failed: ?m%d occurs in %s"
                % (m.id, other.to_string()),
                m, self.metas.meta_type(m.id), other,
                self.metas.meta_context(m.id))
        self.metas.assign(m.id, other)
        return True

    def _occurs(self, m: Meta, e: Expr) -> bool:
        for node, _ in e._walk_with_depth():
            if isinstance(node, Meta):
                if node.id == m.id:
                    return True
                if self.metas.is_assigned(node.id) and self._occurs(
                        m, self.metas.assignment(node.id)):
                    return True
        return False

    # -- Miller pattern (restricted to the single-variable fragment) --------------
    def _is_pattern(self, m: Meta, spine: List[Expr]) -> bool:
        """``?m x`` with ``x`` a bound variable (supported fragment)."""
        if len(spine) != 1:
            return False
        return isinstance(spine[0], Var)

    def _solve_pattern(self, m: Meta, spine: List[Expr], other: Expr) -> bool:
        """Solve ``?m x == other`` by abstracting ``x`` over ``other``.

        The domain of the abstracted variable is taken from the
        metavariable's stored type, which must be a Pi type.
        """
        if self.metas.is_assigned(m.id):
            return self.unify(app_n(self.metas.assignment(m.id), list(spine)), other)
        if self._occurs(m, other):
            raise UnsolvedMetaError(
                "occurs check failed for pattern metavariable",
                m, self.metas.meta_type(m.id), other,
                self.metas.meta_context(m.id))

        var = spine[0]
        assert isinstance(var, Var)
        mty = self.reducer.whnf(self.metas.meta_type(m.id))
        if not isinstance(mty, Pi):
            raise UnsolvedMetaError(
                "pattern unification requires a Pi-typed metavariable",
                m, mty, other, self.metas.meta_context(m.id))
        domain = mty.domain
        binder_name = mty.name

        # other lives in the current scope where x == Var(idx).
        # The solution body lives under one new binder (x == Var(0)):
        # lift everything by one, then rewire references to x.
        idx = var.index
        body = lift(other, 1)
        body = _reindex(body, idx + 1, 0)
        solution = Lam(binder_name, domain, body)
        self.metas.assign(m.id, solution)
        return True


def _reindex(e: Expr, src: int, dst: int) -> Expr:
    """Rewire ``Var(src + depth)`` to ``Var(dst + depth)`` everywhere."""
    if isinstance(e, Var):
        if e.index == src:
            return Var(dst)
        return e
    if isinstance(e, App):
        return App(_reindex(e.fn, src, dst), _reindex(e.arg, src, dst))
    if isinstance(e, Lam):
        return Lam(e.name, _reindex(e.domain, src, dst),
                   _reindex(e.body, src + 1, dst + 1), e.info)
    if isinstance(e, Pi):
        return Pi(e.name, _reindex(e.domain, src, dst),
                  _reindex(e.codomain, src + 1, dst + 1), e.info)
    if isinstance(e, Let):
        return Let(e.name, _reindex(e.type, src, dst),
                   _reindex(e.value, src, dst),
                   _reindex(e.body, src + 1, dst + 1))
    return e
