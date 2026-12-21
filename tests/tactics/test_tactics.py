import sys, os
import pytest
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", ".."))
from pylean.stdlib import build_stdlib
from pylean.kernel import Const, Pi, App, Var, level_one, KernelError
from pylean.tactics import (
    intro, rfl, exact, assumption, apply, constructor, exfalso,
    contradiction, trivial, tauto, have, show, ProofRunner, TacticError,
)
from pylean.tactics.engine import CURRENT


def _run(env, statement, script):
    runner = ProofRunner(env)
    return runner.run("test_thm", statement, script)


def _eq(a, b):
    return App(App(App(Const("Eq", (level_one(),)), Const("Nat")), a), b)


def test_intro_rfl_eq_refl():
    env = build_stdlib()
    Nat = Const("Nat")
    stmt = Pi("n", Nat, _eq(Var(0), Var(0)))
    term = _run(env, stmt, lambda: (intro(), rfl()))
    assert term is not None


def test_exact_with_proof_term():
    env = build_stdlib()
    Nat = Const("Nat")
    stmt = Pi("n", Nat, _eq(Var(0), Var(0)))
    proof = App(App(Const("Eq.refl", (level_one(),)), Nat), Var(0))
    term = _run(env, stmt, lambda: (intro(), exact(proof)))
    assert term is not None


def test_assumption():
    env = build_stdlib()
    Nat = Const("Nat")
    # (n : Nat) -> (h : n = n) -> n = n
    stmt = Pi("n", Nat,
              Pi("h", _eq(Var(0), Var(0)), _eq(Var(1), Var(1))))
    term = _run(env, stmt, lambda: (intro(), intro(), assumption()))
    assert term is not None


def test_apply_theorem():
    env = build_stdlib()
    Nat = Const("Nat")
    two = App(Const("Nat.succ"), App(Const("Nat.succ"), Const("Nat.zero")))
    # add_zero n : add n 0 = n; goal: add two 0 = two
    goal = _eq(App(App(Const("Nat.add"), two), Const("Nat.zero")), two)
    term = _run(env, goal, lambda: apply("add_zero", [two]))
    assert term is not None


def test_rfl_rejects_false_equation():
    env = build_stdlib()
    Nat = Const("Nat")
    false_eq = _eq(Const("Nat.zero"), App(Const("Nat.succ"), Const("Nat.zero")))
    with pytest.raises(TacticError):
        _run(env, false_eq, lambda: rfl())


def test_exfalso_from_false_hypothesis():
    env = build_stdlib()
    Nat = Const("Nat")
    # False -> Nat = Nat -- any goal follows from False
    stmt = Pi("h", Const("False"), _eq(Const("Nat.zero"), Const("Nat.zero")))
    term = _run(env, stmt, lambda: (intro(), contradiction()))
    assert term is not None


def test_contradiction_from_not_pair():
    env = build_stdlib()
    Nat = Const("Nat")
    from pylean.kernel import app_n
    # (n : Nat) -> (Not (n = n)) -> (n = n)
    # not_eq is written in the scope [n]  -> Var(0) is n;
    # the body is written in the scope [h, n] -> Var(1) is n
    not_eq = app_n(Const("Not"), [_eq(Var(0), Var(0))])
    stmt = Pi("n", Nat, Pi("h", not_eq, _eq(Var(1), Var(1))))
    term = _run(env, stmt, lambda: (intro(), intro(), contradiction()))
    assert term is not None


def test_trivial_closes_true_goal():
    env = build_stdlib()
    term = _run(env, Const("True"), lambda: trivial())
    assert term is not None


def test_tauto_propositional():
    env = build_stdlib()
    from pylean.logic.propositions import mk_and, implies
    from pylean.kernel import Const
    A = Const("True")
    B = Const("True")
    stmt = implies(mk_and(A, B), A)
    term = _run(env, stmt, lambda: tauto())
    assert term is not None


def test_have_adds_hypothesis():
    env = build_stdlib()
    Nat = Const("Nat")
    n = Var(0)
    # (n : Nat) -> (add n 0 = n) proven by have + show + assumption
    stmt = Pi("n", Nat, _eq(App(App(Const("Nat.add"), Var(0)),
                                Const("Nat.zero")), Var(0)))
    def script():
        intro()
        # add_zero n : add n 0 = n   (Var(0) is n in the current scope)
        have("h", _eq(App(App(Const("Nat.add"), Var(0)), Const("Nat.zero")),
                      Var(0)),
             App(Const("add_zero"), Var(0)))
        # the goal is unchanged, but it is now written in the scope that
        # also binds h, so n has moved from Var(0) to Var(1)
        show(_eq(App(App(Const("Nat.add"), Var(1)), Const("Nat.zero")),
                 Var(1)))
        assumption()
    term = _run(env, stmt, script)
    assert term is not None


def test_show_changes_goal_defeq():
    env = build_stdlib()
    Nat = Const("Nat")
    two = App(Const("Nat.succ"), App(Const("Nat.succ"), Const("Nat.zero")))
    # goal: add two 0 = two -- show: two = two (defeq after add two 0 -> two)
    goal = _eq(App(App(Const("Nat.add"), two), Const("Nat.zero")), two)
    term = _run(env, goal, lambda: (show(_eq(two, two)), rfl()))
    assert term is not None


def test_proof_failure_leaves_no_trace():
    env = build_stdlib()
    Nat = Const("Nat")
    false_eq = _eq(Const("Nat.zero"), App(Const("Nat.succ"), Const("Nat.zero")))
    with pytest.raises(TacticError):
        _run(env, false_eq, lambda: rfl())
    # the environment is untouched
    assert not env.has("test_thm")
