"""Local contexts: the hypothesis list of a goal.

A :class:`LocalContext` is an immutable, innermost-first list of
declarations.  ``Var(0)`` refers to the innermost declaration.  Because the
context grows by *prepending*, every existing entry's type (and proof
value) must be lifted when a new declaration is added -- the operations
below take care of that, which is the classic pitfall of de Bruijn
representation.
"""

from __future__ import annotations

from typing import Optional, Tuple

from pylean.kernel.expressions import Expr
from pylean.kernel.substitution import lift


class LocalDecl:
    """One entry of a local context."""

    __slots__ = ("name", "type", "value")

    def __init__(self, name: str, ty: Expr, value: Optional[Expr] = None) -> None:
        self.name = name
        self.type = ty
        self.value = value

    def __repr__(self) -> str:
        if self.value is not None:
            return self.name + " : " + self.type.to_string() + " := " + self.value.to_string()
        return self.name + " : " + self.type.to_string()

    def __eq__(self, other: object) -> bool:
        if self is other:
            return True
        if not isinstance(other, LocalDecl):
            return NotImplemented
        return (self.name == other.name
                and self.type == other.type
                and self.value == other.value)

    def __hash__(self) -> int:
        return hash((self.name, self.type, self.value))


class LocalContext:
    """Immutable list of :class:`LocalDecl`, innermost first."""

    __slots__ = ("_decls",)

    def __init__(self, decls: Tuple[LocalDecl, ...] = ()) -> None:
        self._decls = tuple(decls)

    # -- queries -------------------------------------------------------------
    @property
    def decls(self) -> Tuple[LocalDecl, ...]:
        return self._decls

    def __len__(self) -> int:
        return len(self._decls)

    def __iter__(self):
        return iter(self._decls)

    def __eq__(self, other: object) -> bool:
        return isinstance(other, LocalContext) and self._decls == other._decls

    def __hash__(self) -> int:
        return hash(self._decls)

    def __repr__(self) -> str:
        return "LocalContext(" + repr(list(self._decls)) + ")"

    def get(self, index: int) -> LocalDecl:
        """Declaration for ``Var(index)``."""
        if index < 0 or index >= len(self._decls):
            raise IndexError("no local declaration for Var(%d); context has %d entries"
                             % (index, len(self._decls)))
        return self._decls[index]

    def find(self, name: str) -> Optional[Tuple[int, LocalDecl]]:
        """(de Bruijn index, decl) for the innermost ``name``, if present."""
        for i, d in enumerate(self._decls):
            if d.name == name:
                return (i, d)
        return None

    def has_name(self, name: str) -> bool:
        return self.find(name) is not None

    def fresh_name(self, base: str) -> str:
        """A name not yet used, from ``base``, ``base_1``, ..."""
        if not self.has_name(base):
            return base
        k = 1
        while self.has_name(base + "_" + str(k)):
            k += 1
        return base + "_" + str(k)

    # -- updates ---------------------------------------------------------------
    def push(self, name: str, ty: Expr,
             value: Optional[Expr] = None) -> "LocalContext":
        """Prepend a declaration.

        ``ty`` and ``value`` are given in the *current* scope; every already
        stored entry is lifted by one.  The returned context's scope is
        ``[name] + old scope``.
        """
        new_decls = [LocalDecl(d.name, lift(d.type, 1),
                               lift(d.value, 1) if d.value is not None else None)
                     for d in self._decls]
        new_decls.insert(0, LocalDecl(name, lift(ty, 1),
                                      lift(value, 1) if value is not None else None))
        return LocalContext(tuple(new_decls))

    def push_pre_lifted(self, name: str, ty: Expr,
                        value: Optional[Expr] = None) -> "LocalContext":
        """Like :meth:`push` but ``ty``/``value`` are already expressed in
        the *new* scope (used by ``intro`` where the goal body is already
        written in the extended scope)."""
        new_decls = [LocalDecl(d.name, lift(d.type, 1),
                               lift(d.value, 1) if d.value is not None else None)
                     for d in self._decls]
        new_decls.insert(0, LocalDecl(name, ty, value))
        return LocalContext(tuple(new_decls))

    def types_and_values(self):
        """Iterate ``(index, decl)`` pairs, innermost first."""
        for i, d in enumerate(self._decls):
            yield i, d

    def hypothesis_terms(self):
        """All stored proof values (for ``assumption``-style tactics)."""
        for d in reversed(self._decls):
            if d.value is not None:
                yield d.value
