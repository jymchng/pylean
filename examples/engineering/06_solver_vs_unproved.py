"""Solver answers vs. kernel proofs vs. unproved obligations.

What it demonstrates
--------------------
PyLean's trust policy: an external solver's answer is *never* a theorem.
``verify_program(fn, discharger=...)`` lets you plug a discharge strategy in,
but the status it reports is only as strong as the evidence:

* ``default_discharger``  -> VERIFIED only for kernel-checkable identities;
* a solver-backed discharger -> ``UNVERIFIED (solver)``: the answer is
  recorded, but no certificate reconstruction exists, so it is NOT counted
  as proved (``report.partially_verified`` is True, ``verified`` is False);
* an obligation nobody can discharge -> FAILED.

The solver used here is the real backend registry from ``pylean.solvers``:
the example translates the obligation into a tiny SMT-LIB script, asks every
registered backend, and treats an ``unsat`` answer for the *negation* as
evidence -- evidence only, never proof.  Backends are optional: if none of
the optional solver packages is installed, ``try_all`` returns None for each
and the discharger falls back to the default, FAILED.

The two formulas:
* ``keep_nonneg``: ``x >= 0 -> x * x >= 0`` -- true, but nonlinear, which the
  default discharger does not decide;
* ``wrong``: ``True -> x == 42`` -- false, and no solver can prove it.

Expected outcome
----------------
keep_nonneg: FAILED by default, UNVERIFIED (solver) with the solver
discharger when a backend is installed (never VERIFIED).  wrong: FAILED
either way.  Exits 0.
"""

from pylean.solvers import available_backends, try_all
from pylean.verification import contract, ensures, requires, verify_program
from pylean.verification.discharge import default_discharger
from pylean.verification.semantics import (Add, And, BoolVal, Eq, Implies,
                                          IntVal, Le, Lt, Mul, Not, Or, Sub,
                                          Var, to_string)


@contract
@requires(lambda x: x >= 0)
@ensures(lambda x, result: result * result >= 0)
def keep_nonneg(x: int) -> int:
    return x


@contract
@ensures(lambda x, result: result == 42)
def wrong(x: int) -> int:
    return x


# ---------------------------------------------------------------------------
# a tiny SMT-LIB rendering of the symbolic formula language (linear only)
# ---------------------------------------------------------------------------
def to_smtlib(e):
    if isinstance(e, IntVal):
        return str(e.value)
    if isinstance(e, Var):
        return e.name
    if isinstance(e, BoolVal):
        return "true" if e.value else "false"
    if isinstance(e, (Add, Sub, Mul)):
        op = {Add: "+", Sub: "-", Mul: "*"}[type(e)]
        return "(%s %s %s)" % (op, to_smtlib(e.left), to_smtlib(e.right))
    if isinstance(e, (Eq, Le, Lt)):
        op = {Eq: "=", Le: "<=", Lt: "<"}[type(e)]
        return "(%s %s %s)" % (op, to_smtlib(e.left), to_smtlib(e.right))
    if isinstance(e, And):
        return "(and %s %s)" % (to_smtlib(e.left), to_smtlib(e.right))
    if isinstance(e, Or):
        return "(or %s %s)" % (to_smtlib(e.left), to_smtlib(e.right))
    if isinstance(e, Not):
        return "(not %s)" % to_smtlib(e.inner)
    if isinstance(e, Implies):
        return "(or (not %s) %s)" % (to_smtlib(e.left), to_smtlib(e.right))
    raise ValueError("cannot translate " + to_string(e))


def solver_discharger(formula):
    """Ask every registered backend; an unsat negation is UNVERIFIED evidence."""
    script = "(assert (not %s))\n(check-sat)" % to_smtlib(formula)
    answers = try_all(script)
    print("      query:  ", script.replace("\n", " "))
    print("      answers:", answers)
    if any(answer == "unsat" for answer in answers.values()):
        return ("UNVERIFIED (solver)",
                "external backend answered unsat for the negation; no "
                "certificate reconstruction exists, so this is NOT a theorem",
                [])
    return default_discharger(formula)


print("registered backends:", available_backends())
print()

for fn in (keep_nonneg, wrong):
    default_report = verify_program(fn)
    print("=== %s, default discharger ===" % fn.__name__)
    print(default_report.render())
    print()
    solver_report = verify_program(fn, discharger=solver_discharger)
    print("=== %s, solver discharger ===" % fn.__name__)
    print(solver_report.render())
    print()

# keep_nonneg: the solver may accept it, but it is still not a theorem.
assert not verify_program(keep_nonneg).verified
solver_keep = verify_program(keep_nonneg, discharger=solver_discharger)
assert not solver_keep.verified
if any(o.status == "UNVERIFIED (solver)" for o in solver_keep.obligations):
    assert solver_keep.partially_verified

# wrong: nobody can prove it, and the report says FAILED.
assert not verify_program(wrong, discharger=solver_discharger).verified
