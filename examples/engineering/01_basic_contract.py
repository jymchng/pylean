"""A first contract: ``@requires`` / ``@ensures`` on a Python function.

What it demonstrates
--------------------
* ``@contract`` marks a function as formally specified; ``@requires`` and
  ``@ensures`` attach predicates written as lambdas.  PyLean translates the
  *AST* of those lambdas -- never their runtime values -- into its symbolic
  semantics.
* ``verify_program`` translates the body, computes the weakest precondition
  of the postcondition and discharges the resulting obligation.
* ``VerificationReport.render`` prints one line per obligation and a final
  Result line.  ``report.verified`` is True only when every obligation was
  discharged by the kernel-backed checker.

Expected outcome
----------------
One ``[VERIFIED] postcondition`` obligation and ``Result:  VERIFIED``;
exits 0.
"""

from pylean.verification import contract, ensures, requires, verify_program


@contract
@requires(lambda x: x >= 0)
@ensures(lambda x, result: result == x + 1)
def increment(x: int) -> int:
    y = x + 1
    return y


report = verify_program(increment)
print(report.render())
print()
print("verified:", report.verified)

assert report.verified
assert len(report.obligations) == 1
assert report.obligations[0].kind == "postcondition"
assert report.obligations[0].status == "VERIFIED"
