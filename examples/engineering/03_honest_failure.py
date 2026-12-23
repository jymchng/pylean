"""Honest failure: a partially verified function and a rejected one.

What it demonstrates
--------------------
* Verification is not all-or-nothing per function, but it never lies:
  ``unguarded_div`` gets a **division-safety** obligation (the divisor might
  be zero) that the built-in discharger cannot prove, while its
  postcondition -- an identity after substitution -- is VERIFIED.  The
  report is therefore PARTIALLY VERIFIED, and ``report.verified`` is False.
  (``@requires(lambda a, b: b != 0)`` would make it fully VERIFIED instead:
  the precondition is assumed by the safety walk.)
* ``wrong`` claims ``result == 42`` for a function that returns its input:
  the obligation is FAILED, the result line says so, and nothing is
  claimed beyond that.
* Statuses: VERIFIED only for kernel-backed discharge; a solver answer
  would be UNVERIFIED (solver) (see example 06); everything else is FAILED.

Expected outcome
----------------
``PARTIALLY VERIFIED`` for unguarded_div and ``FAILED`` for wrong; exits 0
(the example asserts the honest statuses instead of requiring success).
"""

from pylean.verification import contract, ensures, verify_program


@contract
@ensures(lambda a, b, result: result == a // b)
def unguarded_div(a: int, b: int) -> int:
    return a // b


@contract
@ensures(lambda x, result: result == 42)
def wrong(x: int) -> int:
    return x


div_report = verify_program(unguarded_div)
print(div_report.render())
print()

wrong_report = verify_program(wrong)
print(wrong_report.render())
print()

# the honest bookkeeping, asserted:
assert not div_report.verified and div_report.partially_verified
assert [(o.kind, o.status) for o in div_report.obligations] == [
    ("division safety", "FAILED"), ("postcondition", "VERIFIED")]

assert not wrong_report.verified and not wrong_report.partially_verified
assert wrong_report.obligations[0].status == "FAILED"
