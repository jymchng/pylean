"""Tests for automated proof search (pylean.automation.search).

The search must never return an unverified "proof": only a completed
search whose proof term passes the kernel counts as success.
"""
import pytest

from pylean.stdlib import build_stdlib
from pylean.kernel import Const, App, Pi, Var, LocalContext, level_one
from pylean.automation.search import (
    ProofSearch,
    SearchLimits,
    SearchResult,
    _snap,
    _restore,
)


def _nat_eq(a, b):
    Nat = Const("Nat")
    return App(App(App(Const("Eq", (level_one(),)), Nat), a), b)


@pytest.fixture()
def env():
    return build_stdlib()


def test_search_limits_defaults():
    limits = SearchLimits()
    assert limits.max_depth == 12
    assert limits.max_states == 5000
    assert limits.max_time_s == 20.0
    assert limits.strategy == "iterative_deepening"


def test_search_rfl_goal_iterative_deepening(env):
    search = ProofSearch(env, SearchLimits(max_depth=4, max_states=200,
                                           max_time_s=20.0))
    result = search.search(_nat_eq(Const("Nat.zero"), Const("Nat.zero")))
    assert isinstance(result, SearchResult)
    assert result.success
    assert result.proof_term is not None
    assert result.states_explored > 0
    assert result.time_s >= 0.0
    assert result.reason == ""
    # the found proof is a real kernel-checked term
    from pylean.kernel import TypeChecker
    TypeChecker(env).check_proof(result.proof_term,
                                 _nat_eq(Const("Nat.zero"),
                                         Const("Nat.zero")))


def test_search_dfs_strategy(env):
    search = ProofSearch(env, SearchLimits(max_depth=4, max_states=200,
                                           strategy="dfs"))
    result = search.search(_nat_eq(Const("Nat.zero"), Const("Nat.zero")))
    assert result.success
    assert "rfl" in result.tactic_trace


def test_search_bfs_strategy(env):
    search = ProofSearch(env, SearchLimits(max_depth=4, max_states=200,
                                           strategy="bfs"))
    result = search.search(_nat_eq(Const("Nat.zero"), Const("Nat.zero")))
    assert result.success


def test_search_intro_then_rfl(env):
    """Pi n : Nat, n = n needs intro followed by rfl."""
    Nat = Const("Nat")
    stmt = Pi("n", Nat, _nat_eq(Var(0), Var(0)))
    search = ProofSearch(env, SearchLimits(max_depth=4, max_states=300))
    result = search.search(stmt)
    assert result.success
    assert result.proof_term is not None
    from pylean.kernel import TypeChecker
    TypeChecker(env).check_proof(result.proof_term, stmt)


def test_search_unprovable_goal_fails_closed(env):
    """0 = 1 is false; the search must NOT claim a proof."""
    search = ProofSearch(env, SearchLimits(max_depth=4, max_states=400,
                                           max_time_s=20.0))
    result = search.search(_nat_eq(Const("Nat.zero"),
                                   App(Const("Nat.succ"),
                                       Const("Nat.zero"))))
    assert not result.success
    assert result.proof_term is None
    assert result.reason != ""


def test_search_state_limit(env):
    search = ProofSearch(env, SearchLimits(max_depth=4, max_states=0))
    result = search.search(_nat_eq(Const("Nat.zero"), Const("Nat.zero")))
    assert not result.success
    assert result.reason == "state limit exceeded"


def test_search_time_limit(env):
    search = ProofSearch(env, SearchLimits(max_depth=4, max_states=5000,
                                           max_time_s=-1.0, strategy="dfs"))
    result = search.search(_nat_eq(Const("Nat.zero"), Const("Nat.zero")))
    assert not result.success
    assert result.reason == "time limit exceeded"


def test_search_unknown_strategy_falls_back_to_deepening(env):
    """An unrecognised strategy string is treated as iterative deepening."""
    search = ProofSearch(env, SearchLimits(max_depth=3, max_states=200,
                                           strategy="nonsense"))
    result = search.search(_nat_eq(Const("Nat.zero"), Const("Nat.zero")))
    assert result.success


def test_snap_and_restore_roundtrip(env):
    """_restore rewinds goals, the trace and new metavariable assignments
    (created metavariables keep their ids but become unassigned)."""
    from pylean.tactics.engine import ProofState, Goal, tactic_intro, CURRENT

    Nat = Const("Nat")
    stmt = Pi("n", Nat, _nat_eq(Var(0), Var(0)))
    from pylean.elaboration.metavariables import MetaContext
    metas = MetaContext()
    root = metas.new_meta(stmt, 0)
    state = ProofState(env, metas, Goal(LocalContext(), stmt, root, "t"))

    snap = _snap(state)
    goals_before = list(state.goals)
    trace_before = len(state.trace)

    with CURRENT.run(state):
        tactic_intro()                 # succeeds, mutating the state
        assert len(state.trace) > trace_before
    _restore(state, snap)
    assert list(state.goals) == goals_before
    assert len(state.trace) == trace_before
    # the metavariable created by intro is no longer assigned
    for mid in range(metas._next_id):
        if mid >= snap["meta_count"]:
            assert not metas.is_assigned(mid)


def test_restore_unassigns_new_metas(env):
    from pylean.tactics.engine import ProofState, Goal
    from pylean.elaboration.metavariables import MetaContext

    goal = _nat_eq(Const("Nat.zero"), Const("Nat.zero"))
    metas = MetaContext()
    root = metas.new_meta(goal, 0)
    state = ProofState(env, metas, Goal(LocalContext(), goal, root, "t"))
    snap = _snap(state)
    # simulate a tactic that assigns a freshly created metavariable
    extra = metas.new_meta(goal, 0)
    metas.assign(extra.id, Const("Nat.zero"))
    state.trace.append("fake")
    _restore(state, snap)
    assert not metas.is_assigned(extra.id)
