"""Rewriting: ``have`` a lemma, then ``rewrite`` it into the goal.

What it demonstrates
--------------------
* ``have(name, proposition, proof_term)`` adds a local hypothesis whose
  proof is itself kernel-checked, and lifts the goal under the new binder.
* ``rewrite(name)`` replaces an occurrence of the equation's left-hand side
  (or, when only the right-hand side occurs, transports along the symmetric
  equation).  Each rewrite is proof-producing: the goal is replaced by an
  ``eq_subst`` application, never by an unchecked simplification.
* Two rewrites are needed: ``n + 0`` occurs twice in ``(n + 0) + 0 = n``.

Expected outcome
----------------
Both theorems are accepted by the kernel and printed; exits 0.
"""

from pylean.kernel import App, Const, Pi, Var, level_one
from pylean.stdlib import build_stdlib
from pylean.tactics import ProofRunner, have, intro, rewrite, rfl

env = build_stdlib()
NAT = Const("Nat")


def eq_nat(a, b):
    return App(App(App(Const("Eq", (level_one(),)), NAT), a), b)


def prove(name: str, statement, script) -> object:
    term = ProofRunner(env).run(name, statement, script)
    print("proved %-12s : %s" % (name, term.to_string()[:90]))
    return term


# ---------------------------------------------------------------------------
# 1. (n + 0) + 0 = n, rewriting the left-hand side twice
# ---------------------------------------------------------------------------
stmt = Pi("n", NAT,
          eq_nat(App(App(Const("Nat.add"),
                        App(App(Const("Nat.add"), Var(0)), Const("Nat.zero"))),
                    Const("Nat.zero")),
                 Var(0)))


def left_rewrites():
    intro("n")
    # add_zero n : n + 0 = n  (the standard library theorem)
    have("h", eq_nat(App(App(Const("Nat.add"), Var(0)), Const("Nat.zero")),
                     Var(0)),
         App(Const("add_zero"), Var(0)))
    rewrite("h")          # (n + 0) + 0  ->  n + 0
    rewrite("h")          # n + 0        ->  n
    rfl()


prove("rewrite_lhs", stmt, left_rewrites)


# ---------------------------------------------------------------------------
# 2. n = n + 0, where only the right-hand side occurs: the engine rewrites
#    along the symmetric equation
# ---------------------------------------------------------------------------
stmt2 = Pi("n", NAT,
           eq_nat(Var(0),
                  App(App(Const("Nat.add"), Var(0)), Const("Nat.zero"))))


def right_rewrite():
    intro("n")
    have("h", eq_nat(App(App(Const("Nat.add"), Var(0)), Const("Nat.zero")),
                     Var(0)),
         App(Const("add_zero"), Var(0)))
    rewrite("h")          # the goal has no n + 0 on the left, but it has one
    rfl()                 # on the right: rewrite with eq_symm h


prove("rewrite_rhs", stmt2, right_rewrite)
print("all rewriting examples checked by the kernel")
