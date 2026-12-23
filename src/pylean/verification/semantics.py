"""Symbolic expression language for the verified Python subset.

The verification layer does *not* reuse the logic kernel's terms: Python
programs are modelled in their own small semantics (unbounded integers,
mutable variables, floor division, explicit exception behaviour for
division by zero and subscript errors).  Verification conditions are
generated as Python-side propositions and can then be discharged either
by the internal kernel-backed arithmetic reasoning or by an optional
external solver (whose answers are reported as *unverified* unless a
certificate is reconstructed).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import List, Optional, Tuple


class Sym:
    """Symbolic expression (immutable)."""

    def __and__(self, other):
        return And(self, other)

    def __rand__(self, other):
        return And(other, self)

    def __invert__(self):
        return Not(self)

    def __eq__(self, other):        # == builds an Eq proposition
        return Eq(self, other)

    def __ne__(self, other):
        return Not(Eq(self, other))

    def __lt__(self, other):
        return Lt(self, other)

    def __le__(self, other):
        return Le(self, other)

    def __gt__(self, other):
        return Lt(other, self)

    def __ge__(self, other):
        return Le(other, self)

    def __add__(self, other):
        return Add(self, other)

    def __radd__(self, other):
        return Add(c(other), self)

    def __sub__(self, other):
        return Sub(self, other)

    def __rsub__(self, other):
        return Sub(c(other), self)

    def __mul__(self, other):
        return Mul(self, other)

    def __rmul__(self, other):
        return Mul(c(other), self)

    def __floordiv__(self, other):
        return FloorDiv(self, other)

    def __mod__(self, other):
        return Mod(self, other)

    def __hash__(self) -> int:      # identity hash: Sym nodes are compared
        return id(self)             # structurally, not by value


def c(value) -> Sym:
    """Lift a Python value or symbolic expression."""
    if isinstance(value, Sym):
        return value
    if isinstance(value, bool):
        return BoolVal(value)
    if isinstance(value, int):
        return IntVal(value)
    raise TypeError("cannot lift %r to a symbolic value" % (value,))


@dataclass(frozen=True)
class IntVal(Sym):
    value: int


@dataclass(frozen=True)
class BoolVal(Sym):
    value: bool


@dataclass(frozen=True)
class Var(Sym):
    name: str


@dataclass(frozen=True)
class Add(Sym):
    left: Sym
    right: Sym


@dataclass(frozen=True)
class Sub(Sym):
    left: Sym
    right: Sym


@dataclass(frozen=True)
class Mul(Sym):
    left: Sym
    right: Sym


@dataclass(frozen=True)
class Neg(Sym):
    inner: Sym


@dataclass(frozen=True)
class FloorDiv(Sym):
    left: Sym
    right: Sym


@dataclass(frozen=True)
class Mod(Sym):
    left: Sym
    right: Sym


@dataclass(frozen=True)
class Eq(Sym):
    left: Sym
    right: Sym


@dataclass(frozen=True)
class Lt(Sym):
    left: Sym
    right: Sym


@dataclass(frozen=True)
class Le(Sym):
    left: Sym
    right: Sym


@dataclass(frozen=True)
class And(Sym):
    left: Sym
    right: Sym


@dataclass(frozen=True)
class Or(Sym):
    left: Sym
    right: Sym


@dataclass(frozen=True)
class Not(Sym):
    inner: Sym


@dataclass(frozen=True)
class Implies(Sym):
    left: Sym
    right: Sym


@dataclass(frozen=True)
class Ite(Sym):
    """A conditional expression ``then if cond else orelse``.

    It is a value, not a proposition: ``wp`` case-splits on ``cond`` when the
    expression is bound or returned, so neither branch is dropped.
    """
    cond: Sym
    then: Sym
    orelse: Sym


@dataclass(frozen=True)
class ListLen(Sym):
    name: str


@dataclass(frozen=True)
class ListElem(Sym):
    name: str
    index: Sym


def free_vars(e: Sym) -> List[str]:
    out: List[str] = []
    seen = set()

    def walk(node):
        if isinstance(node, Var) and node.name not in seen:
            seen.add(node.name)
            out.append(node.name)
        elif isinstance(node, (Add, Sub, Mul, FloorDiv, Mod, Eq, Lt, Le,
                               And, Or, Implies)):
            walk(node.left)
            walk(node.right)
        elif isinstance(node, (Neg, Not)):
            walk(node.inner)
        elif isinstance(node, Ite):
            walk(node.cond)
            walk(node.then)
            walk(node.orelse)
        elif isinstance(node, ListLen):
            pass
        elif isinstance(node, ListElem):
            walk(node.index)

    walk(e)
    return out


def subst(e: Sym, mapping) -> Sym:
    """Substitute variables by expressions (single-pass, no capture)."""
    if isinstance(e, Var):
        return mapping.get(e.name, e)
    if isinstance(e, (IntVal, BoolVal, ListLen)):
        return e
    if isinstance(e, (Add, Sub, Mul, FloorDiv, Mod, Eq, Lt, Le, And, Or,
                      Implies)):
        return type(e)(subst(e.left, mapping), subst(e.right, mapping))
    if isinstance(e, (Neg, Not)):
        return type(e)(subst(e.inner, mapping))
    if isinstance(e, Ite):
        return Ite(subst(e.cond, mapping), subst(e.then, mapping),
                   subst(e.orelse, mapping))
    if isinstance(e, ListElem):
        return ListElem(e.name, subst(e.index, mapping))
    return e


def simplify(e: Sym) -> Sym:
    """Constant folding and arithmetic identities (Python-side, untrusted)."""
    if isinstance(e, (Add, Sub, Mul, FloorDiv, Mod, Eq, Lt, Le, And, Or)):
        left = simplify(e.left)
        right = simplify(e.right)
        if isinstance(left, IntVal) and isinstance(right, IntVal):
            if isinstance(e, Add):
                return IntVal(left.value + right.value)
            if isinstance(e, Sub):
                return IntVal(left.value - right.value)
            if isinstance(e, Mul):
                return IntVal(left.value * right.value)
            if isinstance(e, FloorDiv):
                if right.value == 0:
                    return type(e)(left, right)
                return IntVal(left.value // right.value)
            if isinstance(e, Mod):
                if right.value == 0:
                    return type(e)(left, right)
                return IntVal(left.value % right.value)
            if isinstance(e, Eq):
                return BoolVal(left.value == right.value)
            if isinstance(e, Lt):
                return BoolVal(left.value < right.value)
            if isinstance(e, Le):
                return BoolVal(left.value <= right.value)
        if isinstance(left, BoolVal) and isinstance(right, BoolVal):
            if isinstance(e, And):
                return BoolVal(left.value and right.value)
            if isinstance(e, Or):
                return BoolVal(left.value or right.value)
            if isinstance(e, Eq):
                return BoolVal(left.value == right.value)
        if isinstance(e, And):
            if left == BoolVal(True):
                return right
            if right == BoolVal(True):
                return left
        if isinstance(e, Or):
            if left == BoolVal(False):
                return right
            if right == BoolVal(False):
                return left
        if isinstance(e, Add):
            if left == IntVal(0):
                return right
            if right == IntVal(0):
                return left
        if isinstance(e, Mul):
            if left == IntVal(1):
                return right
            if right == IntVal(1):
                return left
            if left == IntVal(0) or right == IntVal(0):
                return IntVal(0)
        return type(e)(left, right)
    if isinstance(e, (Neg, Not)):
        inner = simplify(e.inner)
        if isinstance(inner, IntVal) and isinstance(e, Neg):
            return IntVal(-inner.value)
        if isinstance(inner, BoolVal) and isinstance(e, Not):
            return BoolVal(not inner.value)
        if isinstance(inner, Not) and isinstance(e, Not):
            return inner.inner
        return type(e)(inner)
    if isinstance(e, Ite):
        cond = simplify(e.cond)
        then = simplify(e.then)
        orelse = simplify(e.orelse)
        if isinstance(cond, BoolVal):
            return then if cond.value else orelse
        if then == orelse:
            return then
        return Ite(cond, then, orelse)
    return e


def negate(e: Sym) -> Sym:
    """A negation pushed through the boolean connectives (De Morgan).

    ``not (a and b)`` and ``not a or not b`` are the same proposition, but the
    pushed form is what a short-circuit guard means on exit - the second
    operand of ``and`` was not evaluated when the first failed - and it is the
    form the discharger's syntactic rules can read.  Double negation is
    removed; anything else is ``Not(e)``.
    """
    if isinstance(e, Not):
        return e.inner
    if isinstance(e, And):
        return Or(negate(e.left), negate(e.right))
    if isinstance(e, Or):
        return And(negate(e.left), negate(e.right))
    return Not(e)


def to_string(e: Sym) -> str:
    if isinstance(e, IntVal):
        return str(e.value)
    if isinstance(e, BoolVal):
        return str(e.value)
    if isinstance(e, Var):
        return e.name
    if isinstance(e, ListLen):
        return "len(" + e.name + ")"
    if isinstance(e, ListElem):
        return e.name + "[" + to_string(e.index) + "]"
    if isinstance(e, (Neg, Not)):
        return "(" + ("-" if isinstance(e, Neg) else "not ") + to_string(e.inner) + ")"
    if isinstance(e, Ite):
        return "(" + to_string(e.then) + " if " + to_string(e.cond) \
            + " else " + to_string(e.orelse) + ")"
    op = {Add: "+", Sub: "-", Mul: "*", FloorDiv: "//", Mod: "%",
          Eq: "==", Lt: "<", Le: "<=", And: "and", Or: "or",
          Implies: "->"}[type(e)]
    return "(" + to_string(e.left) + " " + op + " " + to_string(e.right) + ")"
