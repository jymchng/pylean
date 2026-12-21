"""Induction on ``Nat``: the induction tactic opens the recursor's cases.

What it demonstrates
--------------------
* ``induction`` on a hypothesis of an inductive type applies the generated
  recursor.  For ``Nat`` it opens a base goal and a step goal whose context
  contains the constructor fields (``n``) and the induction hypothesis
  (named ``ih_n`` by the engine).
* After induction, ``simp`` rewrites with the standard-library lemmas
  (``add_zero``, ``add_succ``, ...) and closes the goals by reflexivity.
* The final proof term is a genuine ``Nat.rec`` application, kernel-checked.

Expected outcome
----------------
Both theorems are accepted by the kernel and printed; exits 0.
"""

from pylean.kernel import App, Const, Pi, Var, level_one
from pylean.stdlib import build_stdlib
from pylean.tactics import ProofRunner, induction, intro, simp

env = build_stdlib()
NAT = Const("Nat")


def eq_nat(a, b):
    return App(App(App(Const("Eq", (level_one(),)), NAT), a), b)


def prove(name: str, statement, script) -> object:
    term = ProofRunner(env).run(name, statement, script)
    print("proved %-12s : %s" % (name, term.to_string()[:90]))
    return term


# ---------------------------------------------------------------------------
# 1. forall n : Nat, n + 0 = n     (the kernel proves it by Nat.rec)
# ---------------------------------------------------------------------------
stmt_add_zero = Pi("n", NAT,
                   eq_nat(App(App(Const("Nat.add"), Var(0)), Const("Nat.zero")),
                          Var(0)))
prove("add_zero_proved", stmt_add_zero,
      lambda: (intro("n"), induction("n"), simp()))


# ---------------------------------------------------------------------------
# 2. forall n : Nat, n + 0 = 0 + n
# ---------------------------------------------------------------------------
stmt_comm_zero = Pi("n", NAT,
                    eq_nat(App(App(Const("Nat.add"), Var(0)),
                               Const("Nat.zero")),
                           App(App(Const("Nat.add"), Const("Nat.zero")),
                               Var(0))))
prove("add_zero_comm", stmt_comm_zero,
      lambda: (intro("n"), induction("n"), simp()))
print("all induction examples checked by the kernel")
