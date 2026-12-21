"""Substitution, lifting and lowering of de Bruijn terms.

All operations are capture-avoiding by construction because bound
variables are represented by de Bruijn indices.
"""

from __future__ import annotations

from pylean.kernel.expressions import (
    Expr,
    Var,
    App,
    Lam,
    Pi,
    Let,
    Sort,
    Const,
    Meta,
)


def lift(e: Expr, n: int = 1, cutoff: int = 0) -> Expr:
    """Increment every free ``Var(i)`` with ``i >= cutoff`` by ``n``.

    ``lift(e, 1, 0)`` prepares a term for the scope gained by entering one
    additional binder.
    """
    if n == 0:
        return e
    return _lift(e, n, cutoff, 0)


def _lift(e: Expr, n: int, cutoff: int, depth: int) -> Expr:
    if isinstance(e, Var):
        if e.index >= cutoff + depth:
            return Var(e.index + n)
        return e
    if isinstance(e, App):
        return App(_lift(e.fn, n, cutoff, depth), _lift(e.arg, n, cutoff, depth))
    if isinstance(e, Lam):
        return Lam(e.name, _lift(e.domain, n, cutoff, depth),
                   _lift(e.body, n, cutoff, depth + 1), e.info)
    if isinstance(e, Pi):
        return Pi(e.name, _lift(e.domain, n, cutoff, depth),
                  _lift(e.codomain, n, cutoff, depth + 1), e.info)
    if isinstance(e, Let):
        return Let(e.name, _lift(e.type, n, cutoff, depth),
                   _lift(e.value, n, cutoff, depth),
                   _lift(e.body, n, cutoff, depth + 1))
    # Sort / Const / Meta: no variables
    return e


def lower(e: Expr, n: int = 1, cutoff: int = 0) -> Expr:
    """Decrement every free ``Var(i)`` with ``i >= cutoff`` by ``n``.

    Raises ``ValueError`` if a variable would drop below zero (the term
    would become ill-scoped).
    """
    if n == 0:
        return e
    return _lower(e, n, cutoff, 0)


def _lower(e: Expr, n: int, cutoff: int, depth: int) -> Expr:
    if isinstance(e, Var):
        if e.index >= cutoff + depth:
            if e.index - n < depth:
                raise ValueError(
                    "cannot lower variable %d below the binder depth %d"
                    % (e.index, depth))
            return Var(e.index - n)
        return e
    if isinstance(e, App):
        return App(_lower(e.fn, n, cutoff, depth), _lower(e.arg, n, cutoff, depth))
    if isinstance(e, Lam):
        return Lam(e.name, _lower(e.domain, n, cutoff, depth),
                   _lower(e.body, n, cutoff, depth + 1), e.info)
    if isinstance(e, Pi):
        return Pi(e.name, _lower(e.domain, n, cutoff, depth),
                  _lower(e.codomain, n, cutoff, depth + 1), e.info)
    if isinstance(e, Let):
        return Let(e.name, _lower(e.type, n, cutoff, depth),
                   _lower(e.value, n, cutoff, depth),
                   _lower(e.body, n, cutoff, depth + 1))
    return e


def instantiate(e: Expr, s: Expr, i: int = 0) -> Expr:
    """Substitute ``s`` for ``Var(i)`` in ``e``.

    Variables above ``i`` are decremented (they were bound by the binder
    being eliminated); variables below ``i`` are untouched.  ``s`` is lifted
    by the number of binders crossed, so substitution is capture avoiding.
    """
    return _inst(e, s, i, 0)


def _inst(e: Expr, s: Expr, i: int, depth: int) -> Expr:
    # The eliminated binder is Var(i) at depth 0, hence Var(i + depth) at
    # the current depth.  Inner binders (index < i + depth) are untouched;
    # outer binders (index > i + depth) are decremented because one binder
    # disappears.
    boundary = i + depth
    if isinstance(e, Var):
        if e.index < boundary:
            return e
        if e.index == boundary:
            return lift(s, depth)
        return Var(e.index - 1)
    if isinstance(e, App):
        return App(_inst(e.fn, s, i, depth), _inst(e.arg, s, i, depth))
    if isinstance(e, Lam):
        return Lam(e.name, _inst(e.domain, s, i, depth),
                   _inst(e.body, s, i, depth + 1), e.info)
    if isinstance(e, Pi):
        return Pi(e.name, _inst(e.domain, s, i, depth),
                  _inst(e.codomain, s, i, depth + 1), e.info)
    if isinstance(e, Let):
        return Let(e.name, _inst(e.type, s, i, depth),
                   _inst(e.value, s, i, depth),
                   _inst(e.body, s, i, depth + 1))
    return e


def instantiate_many(e: Expr, args) -> Expr:
    """Simultaneously instantiate ``Var(0) .. Var(len(args)-1)``.

    ``args[k]`` replaces ``Var(k)`` and lives in the scope *outside* the
    ``len(args)`` eliminated binders (the Lean kernel convention used when
    consuming a telescope).
    """
    result = e
    for k in range(len(args) - 1, -1, -1):
        result = instantiate(result, args[k], k)
    return result


def replace_var(e: Expr, k: int, s: Expr) -> Expr:
    """Replace every occurrence of ``Var(k)`` by ``s``.

    Unlike :func:`instantiate` the surrounding variables keep their meaning
    (no decrementing): this is the operation used when building induction
    motives.  ``s`` lives in the scope *outside* ``e``'s binders and is
    lifted as binders are crossed.
    """
    return _replace(e, k, s, 0)


def _replace(e: Expr, k: int, s: Expr, depth: int) -> Expr:
    if isinstance(e, Var):
        if e.index == k:
            return lift(s, depth)
        return e
    if isinstance(e, App):
        return App(_replace(e.fn, k, s, depth), _replace(e.arg, k, s, depth))
    if isinstance(e, Lam):
        return Lam(e.name, _replace(e.domain, k, s, depth),
                   _replace(e.body, k, s, depth + 1), e.info)
    if isinstance(e, Pi):
        return Pi(e.name, _replace(e.domain, k, s, depth),
                  _replace(e.codomain, k, s, depth + 1), e.info)
    if isinstance(e, Let):
        return Let(e.name, _replace(e.type, k, s, depth),
                   _replace(e.value, k, s, depth),
                   _replace(e.body, k, s, depth + 1))
    return e


def subst_binder(e: Expr, s: Expr) -> Expr:
    """Open a binder: substitute ``s`` for ``Var(0)`` and lower the rest.

    ``subst_binder(Pi(x, A, B), s) == B[s/x]`` with all remaining variables
    decremented, i.e. the result lives in the outer scope.
    """
    body = _open_body(e)
    return instantiate(body, s, 0)


def _open_body(e: Expr) -> Expr:
    if isinstance(e, (Lam, Pi)):
        return e.body if not isinstance(e, Pi) else e.codomain
    if isinstance(e, Let):
        return e.body
    raise TypeError("expression does not have a binder body: " + e.kind())


def occurs(e: Expr, k: int) -> bool:
    """Does ``Var(k)`` occur (at any depth) in ``e``?"""
    for node, depth in e._walk_with_depth():
        if isinstance(node, Var) and node.index == k:
            return True
    return False


def occurs_with_lift(e: Expr, k: int) -> bool:
    """Does ``Var(k)`` occur in ``e`` accounting for binder depth?"""
    for node, depth in e._walk_with_depth():
        if isinstance(node, Var) and node.index == k + depth:
            return True
    return False
