"""Named (locally-nameless style) terms converted to kernel de Bruijn terms.

Building proof terms directly with de Bruijn indices is notoriously error
prone.  This module lets the standard library and the tactic engine write
terms with *named* binders; :func:`to_de_brujin` performs the conversion,
computing all index shifts automatically.
"""

from __future__ import annotations

from typing import List, Sequence, Tuple, Union

from pylean.kernel import (
    Expr,
    Sort,
    Var,
    Const,
    App,
    Lam,
    Pi,
    Let,
    BinderInfo,
    app_n,
)


class NVar:
    __slots__ = ("name",)

    def __init__(self, name: str) -> None:
        self.name = name


class NConst:
    __slots__ = ("name", "levels")

    def __init__(self, name: str, levels: Sequence = ()) -> None:
        self.name = name
        self.levels = tuple(levels)


class NSort:
    __slots__ = ("level",)

    def __init__(self, level) -> None:
        self.level = level


class NLam:
    __slots__ = ("name", "ty", "body", "info")

    def __init__(self, name: str, ty, body,
                 info: BinderInfo = BinderInfo.DEFAULT) -> None:
        self.name = name
        self.ty = ty
        self.body = body
        self.info = info


class NPi:
    __slots__ = ("name", "ty", "body", "info")

    def __init__(self, name: str, ty, body,
                 info: BinderInfo = BinderInfo.DEFAULT) -> None:
        self.name = name
        self.ty = ty
        self.body = body
        self.info = info


class NLet:
    __slots__ = ("name", "ty", "value", "body")

    def __init__(self, name: str, ty, value, body) -> None:
        self.name = name
        self.ty = ty
        self.value = value
        self.body = body


NTerm = Union[NVar, NConst, NSort, NLam, NPi, NLet, Expr]


def nvar(name: str) -> NVar:
    return NVar(name)


def nconst(name: str, *levels) -> NConst:
    return NConst(name, levels)


def nlam(name: str, ty, body) -> NLam:
    return NLam(name, ty, body)


def npi(name: str, ty, body, info: BinderInfo = BinderInfo.DEFAULT) -> NPi:
    return NPi(name, ty, body, info)


def nimp(a, b) -> NPi:
    """``a -> b`` with an anonymous binder."""
    return NPi("_h", a, b)


def napp(fn, *args) -> Union[Expr, NTerm]:
    result = fn
    for a in args:
        result = NApp(result, a)
    return result


class NApp:
    __slots__ = ("fn", "arg")

    def __init__(self, fn, arg) -> None:
        self.fn = fn
        self.arg = arg


def to_de_brujin(term, stack: List[str]) -> Expr:
    """Convert a named term to a kernel expression.

    ``stack`` is the list of binder names already in scope, innermost
    first.  Unknown names raise ``KeyError`` (fail closed -- a typo in a
    proof term becomes an immediate error, never a wrong proof).
    """
    if isinstance(term, Expr):
        # already a raw kernel expression: free de Bruijn vars refer to the
        # current stack, so no conversion is needed
        return term
    if isinstance(term, NVar):
        if term.name not in stack:
            raise KeyError("unbound variable '" + term.name + "'")
        return Var(stack.index(term.name))
    if isinstance(term, NConst):
        return Const(term.name, term.levels)
    if isinstance(term, NSort):
        return Sort(term.level)
    if isinstance(term, NLam):
        return Lam(term.name, to_de_brujin(term.ty, stack),
                   to_de_brujin(term.body, [term.name] + stack), term.info)
    if isinstance(term, NPi):
        return Pi(term.name, to_de_brujin(term.ty, stack),
                  to_de_brujin(term.body, [term.name] + stack), term.info)
    if isinstance(term, NLet):
        return Let(term.name, to_de_brujin(term.ty, stack),
                   to_de_brujin(term.value, stack),
                   to_de_brujin(term.body, [term.name] + stack))
    if isinstance(term, NApp):
        return App(to_de_brujin(term.fn, stack), to_de_brujin(term.arg, stack))
    raise TypeError("unknown named term kind: " + repr(term))


def ntelescope(binders: Sequence[Tuple[str, NTerm, BinderInfo]], body) -> NTerm:
    """Build a nested Pi from ``binders`` (each in the scope of the previous
    ones -- names make this safe)."""
    result = body
    for name, ty, info in reversed(binders):
        result = NPi(name, ty, result, info)
    return result


def n_lambdas(binders: Sequence[Tuple[str, NTerm]], body) -> NTerm:
    result = body
    for name, ty in reversed(binders):
        result = NLam(name, ty, result)
    return result
