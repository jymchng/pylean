"""Loops: ``# invariant:`` comments, a termination ``# variant:``, and the
refusal to guess.

What it demonstrates
--------------------
* Python comments are attached to the loop by the translator (the source is
  re-tokenised, since the AST drops comments).  A loop *must* carry an
  explicit invariant: ``verify_program`` raises a ValueError instead of
  assuming one -- no_invariant below shows the exact message.
* From the invariant and variant, the weakest-precondition calculus
  generates five obligations: invariant initialization, preservation,
  termination, the loop exit, and the postcondition.
* All five are VERIFIED.  The built-in discharger proves linear identities
  and simple consequences of the path condition, and the exit obligation is
  stated over the SSA names the last iteration produced: after it ``i`` is
  the value the body left (``i!2 == i!1 + 1``) and the guard failed
  (``not (i!2 < n)``), so ``i!2 == n`` follows from ``i!1 <= n``.  The
  zero-iteration exit is ``i == 0`` with ``n == 0`` (the precondition is
  ``n >= 0``).  The report still claims no more than was proved - the
  obligations are listed with their formulas.

Expected outcome
----------------
A VERIFIED report for count_up (all five obligations), and the ValueError
text for no_invariant; exits 0.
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
    "loop exit (line 9)", "postcondition"]
assert report.verified

try:
    verify_program(no_invariant)
except ValueError as exc:
    print("no_invariant rejected:", exc)
else:                                      # pragma: no cover
    raise AssertionError("a loop without an invariant must be rejected")
