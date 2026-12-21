"""Arithmetic by computation: ``norm_num`` on closed ``Nat`` terms.

What it demonstrates
--------------------
* ``norm_num`` evaluates closed ``Nat`` subterms (numerals, ``Nat.add``,
  ``Nat.mul``) by weak-head normalisation and then closes the goal with
  ``rfl``.  The kernel verifies that the two sides of the equation are
  definitionally equal, so this is genuine computation, not a guess.
* Numerals are unary in the kernel (``Nat.succ ... Nat.zero``); the helper
  below builds them from Python integers.

Expected outcome
----------------
Both closed equations are proved; exits 0.
"""

from pylean.kernel import App, Const, Pi, Var, level_one
from pylean.stdlib import build_stdlib
from pylean.tactics import ProofRunner, norm_num

env = build_stdlib()
NAT = Const("Nat")


def numeral(n: int):
    """The kernel numeral for ``n``: n nested Nat.succ around Nat.zero."""
    result = Const("Nat.zero")
    for _ in range(n):
        result = App(Const("Nat.succ"), result)
    return result


def eq_nat(a, b):
    return App(App(App(Const("Eq", (level_one(),)), NAT), a), b)


def prove(name: str, statement, script) -> object:
    term = ProofRunner(env).run(name, statement, script)
    print("proved %-12s : %s" % (name, term.to_string()[:70]))
    return term


# ---------------------------------------------------------------------------
# 1. 2 + 3 = 5   (closed addition)
# ---------------------------------------------------------------------------
stmt_add = eq_nat(App(App(Const("Nat.add"), numeral(2)), numeral(3)),
                  numeral(5))
prove("two_plus_three", stmt_add, norm_num)


# ---------------------------------------------------------------------------
# 2. 2 * 3 = 6   (closed multiplication)
# ---------------------------------------------------------------------------
stmt_mul = eq_nat(App(App(Const("Nat.mul"), numeral(2)), numeral(3)),
                  numeral(6))
prove("two_times_three", stmt_mul, norm_num)
print("all norm_num examples checked by the kernel")
