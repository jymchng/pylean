"""Loops: ``# invariant:`` comments, a termination ``# variant:``, and the
refusal to guess.

What it demonstrates
--------------------
* Python comments are attached to the loop by the translator (the source is
  re-tokenised, since the AST drops comments).  A loop *must* carry an
  explicit invariant: ``verify_program`` raises a ValueError instead of
  assuming one -- no_invariant below shows the exact message.
* From the invariant and variant, the weakest-precondition calculus
  generates three obligations: invariant preservation, termination, and the
  postcondition.
* The built-in discharger only proves linear identities and constant
  arithmetic.  It cannot yet prove the inequality obligations below, so the
  report honestly lists them as FAILED -- the report never claims more than
  was proved.  (The variant obligation in particular compares the variant
  with itself in the current WP implementation, so it is not provable as
  generated; this is a known limitation, not a hidden assumption.)

Expected outcome
----------------
A report with FAILED obligations for count_up, and the ValueError text for
no_invariant; exits 0.
"""

from pylean.verification import contract, ensures, requires, verify_program


@contract
@requires(lambda n: n >= 0)
@ensures(lambda n, result: result == n)
def count_up(n: int) -> int:
    i = 0
    # invariant: i >= 0
    # invariant: i <= n
    # variant: n - i
    while i < n:
        i = i + 1
    return i


@contract
def no_invariant(n: int) -> int:
    i = 0
    while i < n:          # no "# invariant:" before this loop
        i = i + 1
    return i


report = verify_program(count_up)
print(report.render())
print()

# the obligations that were generated, by kind:
print("obligation kinds:", [o.kind for o in report.obligations])
assert [o.kind for o in report.obligations] == [
    "loop invariant initialization (line 9)",
    "loop invariant preservation (line 9)", "termination variant (line 9)",
    "postcondition"]
assert not report.verified

try:
    verify_program(no_invariant)
except ValueError as exc:
    print("no_invariant rejected:", exc)
else:                                      # pragma: no cover
    raise AssertionError("a loop without an invariant must be rejected")
