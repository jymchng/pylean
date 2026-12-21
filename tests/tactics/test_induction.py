import sys, os
import pytest
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", ".."))
from pylean.stdlib import build_stdlib
from pylean.kernel import Const, Pi, App, Var, level_one, TypeChecker, Reducer
from pylean.tactics import intro, induction, exact, ProofRunner, TacticError
from pylean.automation.simplifier import simp_goal
from pylean.tactics.engine import CURRENT, ProofState, Goal, TacticError as TE
from pylean.elaboration.metavariables import MetaContext
from pylean.kernel import LocalContext


def _run_with_simp(env, statement, script):
    """Run a script, then run simp to close the remaining arithmetic goals."""
    runner = ProofRunner(env)
    def full():
        script()
        with CURRENT.run(runner_state[0]):
            simp_goal(runner_state[0])
    runner_state = [None]
    metas = MetaContext()
    root = metas.new_meta(statement, 0)
    state = ProofState(env, metas, Goal(LocalContext(), statement, root, "t"))
    runner_state[0] = state
    from pylean.tactics.engine import CURRENT as C
    with C.run(state):
        script()
        simp_goal(state)
    if state.goals:
        raise TacticError("goals remain")
    term = metas.instantiate_mvars(root)
    if metas.has_unassigned(term):
        raise TacticError("unsolved metas")
    TypeChecker(env).check_proof(term, statement)
    return term


def _eq(a, b):
    return App(App(App(Const("Eq", (level_one(),)), Const("Nat")), a), b)


def test_add_zero_by_induction_and_simp():
    env = build_stdlib()
    Nat = Const("Nat")
    stmt = Pi("n", Nat,
              _eq(App(App(Const("Nat.add"), Var(0)), Const("Nat.zero")),
                  Var(0)))
    term = _run_with_simp(env, stmt, lambda: intro("n") or None) if False else None
    # the full proof: intro n; induction n; (simp closes both cases)
    def script():
        intro("n")
        induction("n")
    term = _run_with_simp(env, stmt, script)
    assert term is not None
