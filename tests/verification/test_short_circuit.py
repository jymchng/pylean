"""A compound loop guard is translated with short-circuit semantics
(pylean.verification.vc_generator / weakest_precondition).

`while i < len(a) and a[i] == 0` is two conditions joined by Python's
short-circuit `and`.  The guard is `And(a, b)` in the formula, and leaving the
loop is its De Morgan negation `not a or not b` - the second operand was never
evaluated when the first failed.  The index-bounds safety walk follows the same
evaluation order: `a[i]` is checked under `i < len(a)` in the first guard, and
unconditionally (so FAILED) in the reversed one.
"""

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
