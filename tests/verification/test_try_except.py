"""`try`/`except ZeroDivisionError` as a guarded handler
(pylean.verification.vc_generator).

A `try` block is not an unsupported statement: `try: B except
ZeroDivisionError: H` is the existing `if` rule with the division-safety
condition as its guard - `B` runs when every division in it is safe, `H` on the
path where one is not.  These tests pin the translation's consequences: the
guarded division carries no FAILED division-safety obligation, a handler that
does not establish the postcondition is FAILED and never VERIFIED, and every
exception shape the semantics cannot name refuses by name instead of being
guessed at.
"""

import pytest

from pylean.verification.semantics import Eq, Implies, IntVal, Not, Var
from pylean.verification.vc_generator import (
    contract,
    ensures,
    verify_program,
)


@contract
@ensures(lambda result: result == 0)
def guarded_division(a: int, b: int) -> int:
    try:
        x = a // b
    except ZeroDivisionError:
        x = 0
    return 0


@contract
@ensures(lambda result: result == 0)
def unguarded_division(a: int, b: int) -> int:
    x = a // b
    return 0


@contract
@ensures(lambda result: result == 0)
def guarded_division_bad_handler(a: int, b: int) -> int:
    try:
        x = a // b
    except ZeroDivisionError:
        return 1
    return 0


@contract
@ensures(lambda result: result == 0)
def try_with_finally(a: int, b: int) -> int:
    try:
        x = a // b
    except ZeroDivisionError:
        x = 0
    finally:
        x = 1
    return 0


@contract
@ensures(lambda result: result == 0)
def try_with_other_exception(a: int, b: int) -> int:
    try:
        x = a // b
    except ValueError:
        x = 0
    return 0


@contract
@ensures(lambda result: result == 0)
def try_with_bare_except(a: int, b: int) -> int:
    try:
        x = a // b
    except:
        x = 0
    return 0


@contract
@ensures(lambda result: result == 0)
def try_with_bound_name(a: int, b: int) -> int:
    try:
        x = a // b
    except ZeroDivisionError as exc:
        x = 0
    return 0


@contract
@ensures(lambda result: result == 0)
def try_with_raised_zero_division(a: int, b: int) -> int:
    try:
        raise ZeroDivisionError("no")
    except ZeroDivisionError:
        return 0
    return 0


@contract
@ensures(lambda result: result == 0)
def try_with_raised_zero_division_bad_handler(a: int, b: int) -> int:
    try:
        raise ZeroDivisionError("no")
    except ZeroDivisionError:
        return 1
    return 0


@contract
@ensures(lambda result: result == 0)
def try_with_uncaught_raise(a: int, b: int) -> int:
    try:
        raise ValueError("no")
    except ZeroDivisionError:
        return 0
    return 0


def _statuses(report, kind):
    return [o.status for o in report.obligations if o.kind == kind]


class TestGuardedHandler:
    def test_the_guard_removes_the_failed_division_obligation(self):
        """The same division is FAILED unguarded and VERIFIED when handled."""
        plain = verify_program(unguarded_division)
        assert _statuses(plain, "division safety") == ["FAILED"]
        assert plain.verified is False

        guarded = verify_program(guarded_division)
        assert _statuses(guarded, "division safety") == ["VERIFIED"]
        assert guarded.verified is True
        assert guarded.partially_verified is False
        assert "Result:  VERIFIED" in guarded.render()

    def test_the_guard_is_the_division_condition(self):
        """`b != 0` guards the body, so the safety goal is `b != 0 -> b != 0`."""
        guarded = verify_program(guarded_division)
        safety = [o for o in guarded.obligations
                  if o.kind == "division safety"]
        assert len(safety) == 1
        b_safe = Not(Eq(Var("b"), IntVal(0)))
        assert safety[0].formula == Implies(b_safe, b_safe)

    def test_a_handler_that_breaks_the_postcondition_is_failed(self):
        """The handler path is checked too: never VERIFIED on a bad handler."""
        report = verify_program(guarded_division_bad_handler)
        assert report.verified is False
        assert report.partially_verified is True
        assert _statuses(report, "postcondition") == ["FAILED"]
        text = report.render()
        assert "Result:  PARTIALLY VERIFIED" in text
        assert "Result:  VERIFIED" not in text

    def test_a_matching_raise_runs_the_handler(self):
        """`raise ZeroDivisionError` in a `try` with that handler is the
        handler's path, not an exception-path obligation, and the handler
        restores the postcondition: VERIFIED."""
        report = verify_program(try_with_raised_zero_division)
        assert [o.kind for o in report.obligations] == ["postcondition"]
        assert report.verified is True
        assert "Result:  VERIFIED" in report.render()

    def test_a_matching_raise_with_a_bad_handler_is_failed(self):
        """The caught raise runs a handler that returns 1 where the
        postcondition asks for 0: FAILED, never VERIFIED."""
        report = verify_program(try_with_raised_zero_division_bad_handler)
        assert report.verified is False
        assert _statuses(report, "postcondition") == ["FAILED"]
        assert "Result:  VERIFIED" not in report.render()

    def test_a_raise_of_another_type_is_not_caught(self):
        """The handler is ZeroDivisionError and the raise is ValueError: no
        handler matches, so the exception path keeps its own FAILED
        obligation."""
        report = verify_program(try_with_uncaught_raise)
        assert "exception path (ValueError)" in [o.kind
                                                 for o in report.obligations]
        exc = [o for o in report.obligations
               if o.kind == "exception path (ValueError)"][0]
        assert exc.status == "FAILED"
        assert report.verified is False


class TestRefusedShapes:
    @pytest.mark.parametrize("fn,message", [
        (try_with_finally, "a `finally` on a `try`"),
        (try_with_other_exception, "an `except` of another exception"),
        (try_with_bare_except, "an `except` without an exception type"),
        (try_with_bound_name, "an `except` that binds a name"),
    ])
    def test_unmodeled_shapes_refuse_by_name(self, fn, message):
        with pytest.raises(ValueError, match=message):
            verify_program(fn)
