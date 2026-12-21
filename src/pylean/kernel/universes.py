"""Universe levels for the PyLean kernel.

Levels are the type-theoretic universes ``Sort l``.  The supported level
language is the one used by Lean's Calculus of Inductive Constructions:

* ``zero``          -- the impredicative proposition universe ``Prop``.
* ``succ l``        -- the successor universe.
* ``max l1 l2``     -- the maximum of two levels.
* ``imax l1 l2``    -- dependent maximum; ``imax l zero == zero`` and
  ``imax l (succ m) == max l (succ m)``.  Used for Pi formation so that
  ``Prop`` is impredicative.
* ``param name``    -- universe variables bound by a declaration.

Levels are immutable, structurally compared after normalisation, and never
contain user-controlled Python objects.
"""

from __future__ import annotations

from typing import Dict, Optional, Tuple


class Level:
    """Base class of all universe levels."""

    __slots__ = ("_norm",)
    _norm: Optional["Level"]

    def __init__(self) -> None:
        self._norm = None

    # -- basic protocol ----------------------------------------------------
    def kind(self) -> str:
        raise NotImplementedError

    def children(self) -> Tuple["Level", ...]:
        return ()

    def __eq__(self, other: object) -> bool:
        if self is other:
            return True
        if not isinstance(other, Level):
            return NotImplemented
        # structural comparison of the normalised forms; `_same_structure`
        # never calls normalize(), so this terminates even when invoked from
        # inside a `_compute_norm` computation.
        return _same_structure(self.normalize(), other.normalize())

    def __ne__(self, other: object) -> bool:
        result = self.__eq__(other)
        if result is NotImplemented:
            return result
        return not result

    def __hash__(self) -> int:
        return hash(self.normalize())

    def __repr__(self) -> str:
        return self.to_string()

    def to_string(self) -> str:
        raise NotImplementedError

    # -- normalisation -----------------------------------------------------
    def normalize(self) -> "Level":
        """Return the canonical form of this level (cached)."""
        if self._norm is None:
            self._norm = self._compute_norm()
        return self._norm

    def _compute_norm(self) -> "Level":
        raise NotImplementedError

    # -- derived operations -------------------------------------------------
    def succ(self) -> "Level":
        return LevelSucc(self)

    def is_zero(self) -> bool:
        return isinstance(self.normalize(), LevelZero)

    def has_param(self) -> bool:
        return any(isinstance(c, LevelParam) for c in self._all_nodes())

    def _all_nodes(self):
        stack = [self.normalize()]
        seen = []
        while stack:
            node = stack.pop()
            seen.append(node)
            stack.extend(node.children())
        return seen

    @staticmethod
    def _as_int(l: "Level") -> Optional[int]:
        """Return the integer value of a closed numeral level, else None."""
        n = l.normalize()
        value = 0
        while isinstance(n, LevelSucc):
            value += 1
            n = n.base.normalize()
        if isinstance(n, LevelZero):
            return value
        return None


class LevelZero(Level):
    """The level of propositions."""

    __slots__ = ()

    def __init__(self) -> None:
        super().__init__()
        self._norm = self

    def kind(self) -> str:
        return "zero"

    def _compute_norm(self) -> "Level":
        return self

    def to_string(self) -> str:
        return "0"


_ZERO = LevelZero()


def _same_structure(a: Level, b: Level) -> bool:
    """Purely structural comparison of two (normalised) levels."""
    if a is b:
        return True
    ta, tb = type(a), type(b)
    if ta is not tb:
        return False
    if isinstance(a, LevelZero):
        return True
    if isinstance(a, LevelParam):
        return a.name == b.name
    if isinstance(a, LevelSucc):
        return _same_structure(a.base, b.base)
    if isinstance(a, LevelMax):
        return _same_structure(a.left, b.left) and _same_structure(a.right, b.right)
    if isinstance(a, LevelIMax):
        return _same_structure(a.left, b.left) and _same_structure(a.right, b.right)
    return False


class LevelSucc(Level):
    """``base + 1``."""

    __slots__ = ("base",)

    def __init__(self, base: Level) -> None:
        super().__init__()
        self.base = base

    def kind(self) -> str:
        return "succ"

    def children(self) -> Tuple[Level, ...]:
        return (self.base,)

    def _compute_norm(self) -> "Level":
        base = self.base.normalize()
        if isinstance(base, LevelMax):
            # succ (max a b) == max (succ a) (succ b)
            return LevelMax(
                LevelSucc(base.left).normalize(),
                LevelSucc(base.right).normalize(),
            )
        return self

    def to_string(self) -> str:
        base = self.base.normalize()
        if isinstance(base, (LevelZero, LevelParam)):
            return "1" if isinstance(base, LevelZero) else base.to_string() + "+1"
        return "(" + base.to_string() + "+1)"


class LevelMax(Level):
    """``max(left, right)``."""

    __slots__ = ("left", "right")

    def __init__(self, left: Level, right: Level) -> None:
        super().__init__()
        self.left = left
        self.right = right

    def kind(self) -> str:
        return "max"

    def children(self) -> Tuple[Level, ...]:
        return (self.left, self.right)

    def _compute_norm(self) -> "Level":
        left = self.left.normalize()
        right = self.right.normalize()
        if _same_structure(left, right):
            return left
        if isinstance(left, LevelZero):
            return right
        if isinstance(right, LevelZero):
            return left
        if isinstance(left, LevelMax):
            # rotate: max(max(a,b),c) -> max(b, max(a,c)) then flatten
            new_right = LevelMax(left.left, right).normalize()
            left, right = left.right, new_right
            if _same_structure(left, right):
                return left
        if isinstance(right, LevelMax) or isinstance(left, LevelMax):
            parts = _flatten_max(left) + _flatten_max(right)
        else:
            parts = [left, right]
        # order parts canonically: numerals first (descending), then others
        # by string so that max(a,b) == max(b,a).
        def sort_key(lv: Level):
            as_int = Level._as_int(lv)
            if as_int is not None:
                return (0, -as_int, lv.to_string())
            return (1, 0, lv.to_string())

        parts.sort(key=sort_key)
        parts = _dedup(parts)
        ints = [Level._as_int(p) for p in parts]
        if all(i is not None for i in ints):
            return level_of_int(max(ints))
        # keep the largest numeral out front, then the symbolic parts
        result: Level = parts[0]
        for part in parts[1:]:
            result = LevelMax(result, part)
        return result

    def to_string(self) -> str:
        left = self.left.normalize()
        right = self.right.normalize()
        if isinstance(left, LevelZero):
            return right.to_string()
        if isinstance(right, LevelZero):
            return left.to_string()
        return "max(" + left.to_string() + ", " + right.to_string() + ")"


class LevelIMax(Level):
    """``imax(left, right)`` -- dependent maximum used for Pi types."""

    __slots__ = ("left", "right")

    def __init__(self, left: Level, right: Level) -> None:
        super().__init__()
        self.left = left
        self.right = right

    def kind(self) -> str:
        return "imax"

    def children(self) -> Tuple[Level, ...]:
        return (self.left, self.right)

    def _compute_norm(self) -> "Level":
        left = self.left.normalize()
        right = self.right.normalize()
        if isinstance(right, LevelZero):
            return _ZERO
        if isinstance(right, LevelSucc):
            return LevelMax(left, right).normalize()
        if _same_structure(left, right):
            # imax l l == l when l != 0 (right != zero above)
            return left
        if isinstance(right, LevelIMax):
            # right-align nested imax for a canonical shape
            inner_left = LevelMax(left, right.left).normalize()
            return LevelIMax(inner_left, right.right).normalize()
        return LevelIMax(left, right)

    def to_string(self) -> str:
        return "imax(" + self.left.normalize().to_string() + ", " + self.right.normalize().to_string() + ")"


class LevelParam(Level):
    """A universe variable bound by a declaration."""

    __slots__ = ("name",)

    def __init__(self, name: str) -> None:
        super().__init__()
        self.name = name

    def kind(self) -> str:
        return "param"

    def _compute_norm(self) -> "Level":
        return self

    def to_string(self) -> str:
        return self.name


def _flatten_max(l: Level):
    if isinstance(l.normalize(), LevelMax):
        return _flatten_max(l.left) + _flatten_max(l.right)
    return [l.normalize()]


def _dedup(parts):
    out = []
    for p in parts:
        if not out or out[-1] != p:
            out.append(p)
    return out


# -- constructors -----------------------------------------------------------


def level_zero() -> Level:
    return _ZERO


def level_succ(base: Level) -> Level:
    return LevelSucc(base)


def level_one() -> Level:
    return LevelSucc(_ZERO)


def level_max(left: Level, right: Level) -> Level:
    return LevelMax(left, right)


def level_imax(left: Level, right: Level) -> Level:
    return LevelIMax(left, right)


def level_param(name: str) -> Level:
    return LevelParam(name)


def level_of_int(n: int) -> Level:
    """Build the numeral level ``n`` (``n >= 0``)."""
    if n < 0:
        raise ValueError("universe levels are non-negative")
    result: Level = _ZERO
    for _ in range(n):
        result = LevelSucc(result)
    return result


def level_of_nat_literal(n: int) -> Level:
    return level_of_int(n)


# -- level relations ---------------------------------------------------------


def level_is_def_eq(l1: Level, l2: Level) -> bool:
    """Structural equality after normalisation."""
    return l1.normalize() == l2.normalize()


def level_le(l1: Level, l2: Level) -> bool:
    """Decide ``l1 <= l2`` for closed and parametric levels.

    The implementation follows the algorithm of the Lean kernel
    (``is_level_le``): a syntactic, complete decision procedure over
    normalised levels containing zero or more parameters.  All parameters
    are universally quantified, so ``param u <= max 1 u`` holds while
    ``1 <= param u`` does not.
    """
    l1 = l1.normalize()
    l2 = l2.normalize()
    return _is_le_quick(l1, l2) or _is_le_core(l1, l2)


def _is_le_quick(l1: Level, l2: Level) -> bool:
    if l1 == l2:
        return True
    if isinstance(l2, LevelMax):
        return _is_le_quick(l1, l2.left) or _is_le_quick(l1, l2.right)
    return False


def _is_le_core(l1: Level, l2: Level) -> bool:
    if isinstance(l2, LevelSucc):
        if isinstance(l1, LevelSucc):
            return level_le(l1.base, l2.base)
        return _has_zero(l1) and level_le(l1, l2.base)
    if isinstance(l1, LevelMax):
        return level_le(l1.left, l2) and level_le(l1.right, l2)
    if isinstance(l1, LevelSucc) and isinstance(l2, LevelIMax):
        # succ l <= imax a b  requires  b != 0, then succ l <= max a b
        rhs = l2.right.normalize()
        if isinstance(rhs, LevelZero):
            return False
        return level_le(l1, LevelMax(l2.left, rhs).normalize())
    if isinstance(l1, LevelIMax):
        if isinstance(l2, LevelZero):
            return True
        # imax a b <= l  when  a <= l and b <= l
        return level_le(l1.left, l2) and level_le(l1.right, l2)
    if isinstance(l1, (LevelZero, LevelParam)) and isinstance(l2, (LevelZero, LevelParam)):
        # zero <= anything handled elsewhere; params only equal each other
        return l1 == l2
    return l1 == l2


def _has_zero(l: Level) -> bool:
    """May ``l`` be instantiated to zero?  (No param may, parameters are
    universally quantified.)"""
    n = l.normalize()
    return isinstance(n, LevelZero)


def level_ge(l1: Level, l2: Level) -> bool:
    return level_le(l2, l1)


def substitute_levels(l: Level, mapping: Dict[str, Level]) -> Level:
    """Replace level parameters by concrete levels."""
    result = _subst(l.normalize(), mapping)
    return result.normalize()


def _subst(l: Level, mapping: Dict[str, Level]) -> Level:
    if isinstance(l, LevelZero):
        return l
    if isinstance(l, LevelParam):
        if l.name in mapping:
            return mapping[l.name]
        return l
    if isinstance(l, LevelSucc):
        return LevelSucc(_subst(l.base, mapping))
    if isinstance(l, LevelMax):
        return LevelMax(_subst(l.left, mapping), _subst(l.right, mapping))
    if isinstance(l, LevelIMax):
        return LevelIMax(_subst(l.left, mapping), _subst(l.right, mapping))
    raise AssertionError("unreachable level kind")


class LevelConstraint:
    """A constraint ``left <= right`` over declaration-bound level params."""

    __slots__ = ("left", "right")

    def __init__(self, left: Level, right: Level) -> None:
        self.left = left.normalize()
        self.right = right.normalize()

    def __repr__(self) -> str:
        return self.left.to_string() + " <= " + self.right.to_string()

    def check(self, mapping: Dict[str, Level]) -> bool:
        return level_le(substitute_levels(self.left, mapping),
                        substitute_levels(self.right, mapping))


def solve_level_constraints(constraints, num_params: int,
                            param_names: Tuple[str, ...]) -> Dict[str, Level]:
    """Find the minimal assignment satisfying all constraints.

    Each parameter is assigned the smallest closed level that satisfies
    every constraint in which it occurs.  Raises ``ValueError`` when no
    assignment exists (this makes malformed declarations fail closed).
    """
    assignment: Dict[str, Level] = {}
    for name in param_names:
        assignment[name] = _ZERO
    changed = True
    rounds = 0
    while changed:
        changed = False
        rounds += 1
        if rounds > 64:
            raise ValueError("universe constraint solving did not converge")
        for c in constraints:
            left = substitute_levels(c.left, assignment)
            right = substitute_levels(c.right, assignment)
            if not level_le(left, right):
                # try to bump params occurring on the left
                bumped = False
                for node in c.left._all_nodes():
                    if isinstance(node, LevelParam) and node.name in assignment:
                        candidate = _minimal_bump(left, right, assignment, node.name)
                        if candidate is not None and level_le(
                                substitute_levels(c.left, assignment),
                                substitute_levels(c.right, assignment)):
                            bumped = True
                            break
                if not bumped:
                    raise ValueError(
                        "unsatisfiable universe constraint: " + repr(c))
                changed = True
    return assignment


def _minimal_bump(left: Level, right: Level, assignment: Dict[str, Level],
                  name: str) -> Optional[Level]:
    """Bump ``name`` by one and re-check; used by the naive constraint loop."""
    current = assignment[name]
    bumped = LevelSucc(current).normalize()
    trial = dict(assignment)
    trial[name] = bumped
    if level_le(substitute_levels(left, trial), substitute_levels(right, trial)):
        assignment[name] = bumped
        return bumped
    return None
