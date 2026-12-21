"""Contract composition: stacked preconditions, SSA renaming, a second function.

What it demonstrates
--------------------
* ``@requires`` stacks: each decorator appends to the list, and all
  preconditions are conjoined into one premise.  The report shows the
  combined formula ``((x < 100) and (0 <= x)) -> ...``.
* ``@ensures`` stacks the same way; the postconditions are conjoined into
  one conclusion, and *every* conjunct must be discharged for the
  obligation to be VERIFIED.  (The built-in discharger proves identity
  shapes only, so this example uses one postcondition per function --
  example 03 shows what a non-identity postcondition looks like.)
* SSA renaming inside the body is visible in the obligations: an assignment
  to ``a`` becomes ``a!2`` so the weakest-precondition substitution stays
  sound.  The postcondition is still an identity once substituted -- which
  is exactly what ``VERIFIED`` means.

Expected outcome
----------------
Both functions report ``Result:  VERIFIED``; exits 0.
"""

from pylean.verification import contract, ensures, requires, verify_program
from pylean.verification.semantics import to_string


@contract
@requires(lambda x: x >= 0)
@requires(lambda x: x < 100)
@ensures(lambda x, result: result == x + 1)
def bump(x: int) -> int:
    y = x + 1
    return y


@contract
@ensures(lambda a, b, result: result == b + a)
def swap_add(a: int, b: int) -> int:
    t = a
    a = b
    b = t
    return a + b


for fn in (bump, swap_add):
    report = verify_program(fn)
    print(report.render())
    print()
    assert report.verified

# both preconditions of bump are conjoined into the premise
formula = to_string(verify_program(bump).obligations[0].formula)
assert "x < 100" in formula and "0 <= x" in formula
