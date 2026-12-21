"""Kernel expressions.

Expressions are immutable algebraic data types with de Bruijn indices for
bound variables:

======================  =====================================================
node                    meaning
======================  =====================================================
``Sort(level)``         a universe ``Sort l``
``Var(index)``          de Bruijn variable (0 = innermost binder)
``Const(name, levels)`` a declared constant with universe instantiations
``App(fn, arg)``        application
``Lam(name, dom, b)``   lambda abstraction
``Pi(name, dom, cod)``  dependent function type
``Let(name, ty, v, b)`` let binding
``Meta(id)``            an elaboration metavariable (never kernel-checked)
======================  =====================================================

Equality and hashing are structural.  ``Meta`` exists only for the
untrusted elaboration layer; the trusted kernel rejects terms containing
dangling metavariables (fail closed).
"""

from __future__ import annotations

from enum import Enum
from typing import Iterator, Optional, Tuple

from pylean.kernel.universes import Level, level_zero


class BinderInfo(Enum):
    """Information about a binder used by the elaborator and tactics."""

    DEFAULT = 0
    IMPLICIT = 1          # {x : A}
    STRICT_IMPLICIT = 2   # {{x : A}}
    INST_IMPLICIT = 3     # [x : A]  (instance argument)


class Expr:
    """Base class for all kernel expressions."""

    __slots__ = ()

    # structural equality / hashing
    def __eq__(self, other: object) -> bool:
        if self is other:
            return True
        if not isinstance(other, Expr):
            return NotImplemented
        return self._eq_key() == other._eq_key()

    def __ne__(self, other: object) -> bool:
        result = self.__eq__(other)
        if result is NotImplemented:
            return result
        return not result

    def __hash__(self) -> int:
        return hash(self._eq_key())

    def _eq_key(self) -> tuple:
        raise NotImplementedError

    def kind(self) -> str:
        raise NotImplementedError

    def children(self) -> Iterator["Expr"]:
        raise NotImplementedError

    def __repr__(self) -> str:
        return self.to_string()

    def to_string(self, names: Optional[list] = None) -> str:
        """A compact s-expression style rendering (the pretty printer in
        :mod:`pylean.interactive.pretty` produces nicer output)."""
        raise NotImplementedError

    # -- generic traversals -------------------------------------------------
    def max_var(self) -> int:
        """Largest free de Bruijn index plus one (0 when closed)."""
        m = 0

        def walk(node: Expr, depth: int) -> None:
            nonlocal m
            if isinstance(node, Var):
                if node.index >= depth and node.index - depth + 1 > m:
                    m = node.index - depth + 1
                return
            for c in node.children():
                pass
            if isinstance(node, App):
                walk(node.fn, depth)
                walk(node.arg, depth)
            elif isinstance(node, Lam):
                walk(node.domain, depth)
                walk(node.body, depth + 1)
            elif isinstance(node, Pi):
                walk(node.domain, depth)
                walk(node.codomain, depth + 1)
            elif isinstance(node, Let):
                walk(node.type, depth)
                walk(node.value, depth)
                walk(node.body, depth + 1)

        walk(self, 0)
        return m

    def _walk_with_depth(self):
        stack: list = [(self, 0)]
        while stack:
            node, d = stack.pop()
            yield node, d
            for c in node.children():
                stack.append((c, d + 1))

    def has_meta(self) -> bool:
        for node, _ in self._walk_with_depth():
            if isinstance(node, Meta):
                return True
        return False

    def has_loose_bvars(self) -> bool:
        for node, _ in self._walk_with_depth():
            if isinstance(node, Var):
                return True
        return False


class Sort(Expr):
    """``Sort level``."""

    __slots__ = ("level",)

    def __init__(self, level: Level) -> None:
        self.level = level

    def kind(self) -> str:
        return "sort"

    def children(self) -> Iterator[Expr]:
        return iter(())

    def _eq_key(self) -> tuple:
        return ("Sort", self.level)

    def to_string(self, names: Optional[list] = None) -> str:
        n = self.level.normalize()
        # Prop for level 0, Type u otherwise
        if n.is_zero() and not n.has_param():
            return "Prop"
        as_int = Level._as_int(n)
        if as_int is not None:
            return "Type" if as_int == 1 else "Type " + str(as_int - 1)
        return "Sort " + self.level.to_string()


class Var(Expr):
    """De Bruijn index; ``Var(0)`` is the innermost binder."""

    __slots__ = ("index",)

    def __init__(self, index: int) -> None:
        if index < 0:
            raise ValueError("de Bruijn indices are non-negative")
        self.index = index

    def kind(self) -> str:
        return "var"

    def children(self) -> Iterator[Expr]:
        return iter(())

    def _eq_key(self) -> tuple:
        return ("Var", self.index)

    def to_string(self, names: Optional[list] = None) -> str:
        if names is not None and self.index < len(names):
            return names[-1 - self.index]
        return "#" + str(self.index)


class Const(Expr):
    """A declared constant, with universe level instantiations."""

    __slots__ = ("name", "levels")

    def __init__(self, name: str, levels: Tuple[Level, ...] = ()) -> None:
        self.name = name
        self.levels = tuple(levels)

    def kind(self) -> str:
        return "const"

    def children(self) -> Iterator[Expr]:
        return iter(())

    def _eq_key(self) -> tuple:
        return ("Const", self.name, self.levels)

    def to_string(self, names: Optional[list] = None) -> str:
        if self.levels:
            return "{" + self.name + " " + " ".join(
                lv.to_string() for lv in self.levels) + "}"
        return self.name


class App(Expr):
    """Application ``fn arg``."""

    __slots__ = ("fn", "arg")

    def __init__(self, fn: Expr, arg: Expr) -> None:
        self.fn = fn
        self.arg = arg

    def kind(self) -> str:
        return "app"

    def children(self) -> Iterator[Expr]:
        yield self.fn
        yield self.arg

    def _eq_key(self) -> tuple:
        return ("App", self.fn, self.arg)

    def to_string(self, names: Optional[list] = None) -> str:
        head, args = unfold_app(self)
        return "(" + head.to_string(names) + " " + " ".join(
            a.to_string(names) for a in args) + ")"


class Lam(Expr):
    """Lambda ``fun (name : domain) => body``."""

    __slots__ = ("name", "domain", "body", "info")

    def __init__(self, name: str, domain: Expr, body: Expr,
                 info: BinderInfo = BinderInfo.DEFAULT) -> None:
        self.name = name
        self.domain = domain
        self.body = body
        self.info = info

    def kind(self) -> str:
        return "lam"

    def children(self) -> Iterator[Expr]:
        yield self.domain
        yield self.body

    def _eq_key(self) -> tuple:
        return ("Lam", self.name, self.domain, self.body, self.info)

    def to_string(self, names: Optional[list] = None) -> str:
        inner = names if names is not None else []
        new_names = inner + [self.name]
        return "(fun (" + self.name + " : " + self.domain.to_string(inner) + ") => " \
            + self.body.to_string(new_names) + ")"


class Pi(Expr):
    """Dependent function type ``(name : domain) -> codomain``."""

    __slots__ = ("name", "domain", "codomain", "info")

    def __init__(self, name: str, domain: Expr, codomain: Expr,
                 info: BinderInfo = BinderInfo.DEFAULT) -> None:
        self.name = name
        self.domain = domain
        self.codomain = codomain
        self.info = info

    def kind(self) -> str:
        return "pi"

    def children(self) -> Iterator[Expr]:
        yield self.domain
        yield self.codomain

    def _eq_key(self) -> tuple:
        return ("Pi", self.name, self.domain, self.codomain, self.info)

    def to_string(self, names: Optional[list] = None) -> str:
        inner = names if names is not None else []
        new_names = inner + [self.name]
        return "(" + self.name + " : " + self.domain.to_string(inner) + ") -> " \
            + self.codomain.to_string(new_names)


class Let(Expr):
    """``let name : ty := val in body`` (zeta-reducible)."""

    __slots__ = ("name", "type", "value", "body")

    def __init__(self, name: str, ty: Expr, value: Expr, body: Expr) -> None:
        self.name = name
        self.type = ty
        self.value = value
        self.body = body

    def kind(self) -> str:
        return "let"

    def children(self) -> Iterator[Expr]:
        yield self.type
        yield self.value
        yield self.body

    def _eq_key(self) -> tuple:
        return ("Let", self.name, self.type, self.value, self.body)

    def to_string(self, names: Optional[list] = None) -> str:
        inner = names if names is not None else []
        new_names = inner + [self.name]
        return "(let " + self.name + " : " + self.type.to_string(inner) + " := " \
            + self.value.to_string(inner) + " in " + self.body.to_string(new_names) + ")"


class Meta(Expr):
    """An elaboration metavariable.  Never accepted by the kernel."""

    __slots__ = ("id",)

    def __init__(self, mid: int) -> None:
        self.id = mid

    def kind(self) -> str:
        return "meta"

    def children(self) -> Iterator[Expr]:
        return iter(())

    def _eq_key(self) -> tuple:
        return ("Meta", self.id)

    def to_string(self, names: Optional[list] = None) -> str:
        return "?m" + str(self.id)


# -- helpers -----------------------------------------------------------------


def app_n(fn: Expr, args) -> Expr:
    """Apply ``fn`` to a sequence of arguments, left-associatively."""
    result = fn
    for a in args:
        result = App(result, a)
    return result


def substitute_levels_in_expr(e: Expr, mapping) -> Expr:
    """Replace universe parameters in every level annotation of ``e``.

    Used when instantiating a declaration: the declaration's level
    parameters occur in the ``Sort`` nodes and in the level instantiations
    of the constants it mentions.
    """
    from pylean.kernel.universes import substitute_levels

    if not mapping:
        return e

    def subst_level(lv: Level) -> Level:
        return substitute_levels(lv, mapping)

    if isinstance(e, Sort):
        new_lv = subst_level(e.level)
        return e if new_lv == e.level else Sort(new_lv)
    if isinstance(e, Const):
        if not e.levels:
            return e
        new_levels = tuple(subst_level(lv) for lv in e.levels)
        return e if new_levels == e.levels else Const(e.name, new_levels)
    if isinstance(e, App):
        return App(substitute_levels_in_expr(e.fn, mapping),
                   substitute_levels_in_expr(e.arg, mapping))
    if isinstance(e, Lam):
        return Lam(e.name, substitute_levels_in_expr(e.domain, mapping),
                   substitute_levels_in_expr(e.body, mapping), e.info)
    if isinstance(e, Pi):
        return Pi(e.name, substitute_levels_in_expr(e.domain, mapping),
                  substitute_levels_in_expr(e.codomain, mapping), e.info)
    if isinstance(e, Let):
        return Let(e.name, substitute_levels_in_expr(e.type, mapping),
                   substitute_levels_in_expr(e.value, mapping),
                   substitute_levels_in_expr(e.body, mapping))
    return e


def unfold_app(e: Expr) -> Tuple[Expr, list]:
    """Split ``App(App(App(f, a1), a2), ...)`` into ``(f, [a1, a2, ...])``."""
    args: list = []
    while isinstance(e, App):
        args.append(e.arg)
        e = e.fn
    args.reverse()
    return e, args


def is_prop_sort(e: Expr) -> bool:
    return isinstance(e, Sort) and e.level.normalize().is_zero()


def prop() -> Expr:
    """``Prop``, i.e. ``Sort 0``."""
    return Sort(level_zero())


def type_u() -> Expr:
    """``Type 0`` (``Sort 1``)."""
    from pylean.kernel.universes import level_one
    return Sort(level_one())
