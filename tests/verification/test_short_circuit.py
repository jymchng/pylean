"""A compound loop guard is translated with short-circuit semantics
(pylean.verification.vc_generator / weakest_precondition).

`while i < len(a) and a[i] == 0` is two conditions joined by Python's
short-circuit `and`.  The guard is `And(a, b)` in the formula, and leaving the
loop is its De Morgan negation `not a or not b` - the second operand was never
evaluated when the first failed.  The index-bounds safety walk follows the same
evaluation order: `a[i]` is checked under `i < len(a)` in the first guard, and
unconditionally (so FAILED) in the reversed one.
"""

import pytest

from pylean.verification.semantics import (
    And,
    BoolVal,
    Eq,
    Implies,
    IntVal,
    Le,
    ListElem,
    ListLen,
    Lt,
    Not,
    Or,
    Var,
)
from pylean.verification.vc_generator import (
    contract,
    ensures,
    requires,
    verify_program,
)

_A = "a"
_I = Var("i")
_Q = Eq(Var("__result__"), IntVal(0))
# what the loop's exit has to establish: the wp of `return 0`, i.e. `0 == 0`
_EXIT_Q = BoolVal(True)
_INV = Le(IntVal(0), _I)


@contract
@requires(lambda i: i >= 0)
@ensures(lambda result: result == 0)
def scan_guarded(a: list, i: int) -> int:
    # invariant: 0 <= i
    while i < len(a) and a[i] == 0:
        pass
    return 0


@contract
@requires(lambda i: i >= 0)
@ensures(lambda result: result == 0)
def scan_unguarded(a: list, i: int) -> int:
    # invariant: 0 <= i
    while a[i] == 0 and i < len(a):
        pass
    return 0


def _of_kind(report, kind):
    # loop obligations carry their source line: "loop exit (line 9)"
    return [o for o in report.obligations
            if o.kind == kind or o.kind.startswith(kind + " (")]


def _bounds_guard():
    return Lt(_I, ListLen(_A))


def _bounds_index():
    return Eq(ListElem(_A, _I), IntVal(0))


class TestShortCircuitGuard:
    def test_the_guard_is_an_and(self):
        """The preservation premise carries the conjunction of both operands."""
        report = verify_program(scan_guarded)
        preserve = _of_kind(report, "loop invariant preservation")[0]
        assert preserve.formula == Implies(
            And(_INV, And(_bounds_guard(), _bounds_index())), _INV)

    def test_the_exit_is_the_negated_short_circuit_form(self):
        """`not (a and b)` is asserted as `not a or not b`, not `not (a and b)`."""
        report = verify_program(scan_guarded)
        exit_ = _of_kind(report, "loop exit")[0]
        assert exit_.formula == Implies(
            And(_INV, Or(Not(_bounds_guard()), Not(_bounds_index()))), _EXIT_Q)
        # the un-pushed spelling is what it must NOT be
        assert exit_.formula != Implies(
            And(_INV, Not(And(_bounds_guard(), _bounds_index()))), _EXIT_Q)

    def test_index_bounds_follow_python_evaluation_order(self):
        """`i < len(a) and a[i] == 0` checks `a[i]` under `i < len(a)`."""
        report = verify_program(scan_guarded)
        bounds = _of_kind(report, "index bounds")
        assert [o.status for o in bounds] == ["VERIFIED"]
        assert report.verified is True
        assert "Result:  VERIFIED" in report.render()

    def test_the_reversed_guard_reports_the_bounds_obligation_failed(self):
        """`a[i] == 0 and i < len(a)` evaluates `a[i]` first, unguarded."""
        report = verify_program(scan_unguarded)
        bounds = _of_kind(report, "index bounds")
        assert [o.status for o in bounds] == ["FAILED"]
        assert report.verified is False
        assert bounds[0].detail.startswith("not discharged automatically")
        # the exit form is negated in the same written order
        exit_ = _of_kind(report, "loop exit")[0]
        assert exit_.formula == Implies(
            And(_INV, Or(Not(_bounds_index()), Not(_bounds_guard()))), _EXIT_Q)


# ---------------------------------------------------------------------------
# the same rule for `if` conditions and `assert`
# ---------------------------------------------------------------------------
#
# The guards below spell out `0 <= i` before the index because the safety walk
# deliberately does not assume the function's `@requires` (the same reason
# `safe_div`'s division safety is FAILED even under `b != 0`): everything the
# index needs has to appear to its *left* in the condition. That is exactly the
# short-circuit property - `i < len(a) and a[i] == 0` alone leaves the lower
# bound unproved, while putting it before the index discharges it.

@contract
@requires(lambda i: i >= 0)
@ensures(lambda result: result == 0)
def if_guarded(a: list, i: int) -> int:
    if 0 <= i and i < len(a) and a[i] == 0:
        return 0
    return 0


@contract
@requires(lambda i: i >= 0)
@ensures(lambda result: result == 0)
def if_reversed(a: list, i: int) -> int:
    if a[i] == 0 and i < len(a):
        return 0
    return 0


@contract
@requires(lambda i: i >= 0)
@ensures(lambda result: result == 0)
def assert_guarded(a: list, i: int) -> int:
    assert 0 <= i and i < len(a) and a[i] == 0
    return 0


@contract
@requires(lambda i: i >= 0)
@ensures(lambda result: result == 0)
def assert_reversed(a: list, i: int) -> int:
    assert a[i] == 0 and i < len(a)
    return 0


class TestIfAndAssertConditions:
    @pytest.mark.parametrize("fn,expected", [
        (if_guarded, "VERIFIED"),
        (if_reversed, "FAILED"),
        (assert_guarded, "VERIFIED"),
        (assert_reversed, "FAILED"),
    ])
    def test_condition_bounds_follow_evaluation_order(self, fn, expected):
        """An index is safe only when its bound is to its left."""
        report = verify_program(fn)
        bounds = [o.status for o in report.obligations
                  if o.kind == "index bounds"]
        assert bounds == [expected], (fn.__name__, report.render())

    def test_a_guarded_if_is_verified(self):
        report = verify_program(if_guarded)
        assert report.verified is True
        assert "Result:  VERIFIED" in report.render()

    def test_a_reversed_if_is_not_verified(self):
        report = verify_program(if_reversed)
        assert report.verified is False
        assert [o.status for o in report.obligations
                if o.kind == "index bounds"] == ["FAILED"]

    def test_an_assert_is_checked_like_a_guard(self):
        """The assert's condition is itself an obligation (so a guarded one is
        not fully verified without assuming the condition), but its bounds
        obligation follows the same evaluation order."""
        guarded = verify_program(assert_guarded)
        assert [o.status for o in guarded.obligations
                if o.kind == "index bounds"] == ["VERIFIED"]
        reversed_ = verify_program(assert_reversed)
        assert [o.status for o in reversed_.obligations
                if o.kind == "index bounds"] == ["FAILED"]


# ---------------------------------------------------------------------------
# the precondition is an entry fact for the safety walk
# ---------------------------------------------------------------------------
#
# `@requires` is assumed at entry everywhere else in the calculus, so the
# index-bounds and division obligations start from it. It is only the *entry*
# fact: an assignment rebinds the name to a fresh SSA variable, so a fact about
# the old value is never read as a fact about the new one.

@contract
@requires(lambda i: i >= 0)
@ensures(lambda result: result == 0)
def if_guard_with_requires(a: list, i: int) -> int:
    if i < len(a) and a[i] == 0:
        return 0
    return 0


@contract
@ensures(lambda result: result == 0)
def if_guard_without_requires(a: list, i: int) -> int:
    if i < len(a) and a[i] == 0:
        return 0
    return 0


@contract
@requires(lambda i: i >= 0)
@ensures(lambda result: result == 0)
def if_guard_after_assignment(a: list, i: int) -> int:
    i = i - 1
    if i < len(a) and a[i] == 0:
        return 0
    return 0


class TestPreconditionAssumedBySafety:
    def test_the_requires_makes_the_index_safe(self):
        """`@requires(0 <= i)` is the entry guard of the bounds obligation."""
        report = verify_program(if_guard_with_requires)
        bounds = [o for o in report.obligations if o.kind == "index bounds"]
        assert [o.status for o in bounds] == ["VERIFIED"]
        assert bounds[0].formula == Implies(
            And(Le(IntVal(0), _I), _bounds_guard()),
            And(Le(IntVal(0), _I), _bounds_guard()))

    def test_without_the_requires_the_index_stays_unsafe(self):
        """No precondition, no entry fact: the lower bound is unproved."""
        report = verify_program(if_guard_without_requires)
        bounds = [o for o in report.obligations if o.kind == "index bounds"]
        assert [o.status for o in bounds] == ["FAILED"]
        assert bounds[0].formula == Implies(
            _bounds_guard(), And(Le(IntVal(0), _I), _bounds_guard()))

    def test_an_assignment_invalidates_the_entry_fact(self):
        """`i = i - 1` rebinds i, so `0 <= i` says nothing about the new one."""
        report = verify_program(if_guard_after_assignment)
        bounds = [o for o in report.obligations if o.kind == "index bounds"]
        assert [o.status for o in bounds] == ["FAILED"]
