"""Tests for ``norm_num`` on subtraction goals (pylean.automation.arithmetic).

``Nat.sub`` is truncated subtraction defined in the standard library
(``sub n zero = n``, ``sub n (succ m) = pred (sub n m)``), so a subtraction goal
is decided by computation: ``n - 0`` reduces to ``n`` and ``succ a - 1`` to
``a``.  ``norm_num`` closes a goal only when both sides convert, and the proof
it returns is ``rfl`` -- kernel-checked here, so a "proof" of a false goal
would fail this test rather than pass it.

Each closed case is proved and checked; the negative cases assert the goal is
still open *and* its metavariable unassigned, so a tactic that claimed success
without closing anything cannot slip through.
"""
import pytest

from pylean.stdlib import build_stdlib
from pylean.kernel import Const, Pi, App, Var, LocalContext, level_one, TypeChecker
from pylean.tactics import intro
from pylean.tactics.engine import CURRENT, ProofState, Goal
from pylean.elaboration.metavariables import MetaContext
from pylean.automation.arithmetic import norm_num_goal

Nat = Const("Nat")
_ZERO = Const("Nat.zero")


def _eq(a, b):
    return App(App(App(Const("Eq", (level_one(),)), Nat), a), b)


def _succ(a):
    return App(Const("Nat.succ"), a)


def _sub(a, b):
    return App(App(Const("Nat.sub"), a), b)


def _add(a, b):
    return App(App(Const("Nat.add"), a), b)


def _run(env, statement, num_intros=0):
    """Run ``norm_num`` on ``statement`` after ``num_intros`` intros.

    Returns the proof term when the goal is closed (after the kernel has
    checked it), or ``None`` when the tactic leaves the goal open -- and in
    that case asserts the goal really is still there and unassigned.
    """
    metas = MetaContext()
    root = metas.new_meta(statement, 0)
    state = ProofState(env, metas, Goal(LocalContext(), statement, root, "t"))
    with CURRENT.run(state):
        for i in range(num_intros):
            intro("x%d" % i)
        closed = norm_num_goal(state)
        if not closed:
            assert state.goals, "norm_num reported failure but the goal is gone"
            mvar = state.goals[0].mvar
            assert metas.deref(mvar) == mvar, \
                "norm_num reported failure but assigned the goal metavariable"
            return None
        assert state.goals == [], "norm_num reported success but left goals"
        term = metas.instantiate_mvars(root)
        TypeChecker(env).check_proof(term, statement)
        return term


@pytest.fixture()
def env():
    return build_stdlib()


def test_subtraction_lemmas_are_axiom_free(env):
    """The lemmas norm_num relies on are proved, not assumed."""
    for lemma in ("pred_zero", "pred_succ", "sub_zero", "sub_succ",
                  "succ_sub_one"):
        assert env.find(lemma) is not None, lemma
        assert env.transitive_axioms(lemma) == [], lemma


def test_norm_num_closes_sub_zero(env):
    """``n - 0 = n``: the goal before is unsolved, after it is proved."""
    stmt = Pi("n", Nat, _eq(_sub(Var(0), _ZERO), Var(0)))
    assert _run(env, stmt, num_intros=1) is not None


def test_norm_num_closes_succ_sub_one(env):
    """``succ a - 1 = a`` (``1`` is ``succ zero``)."""
    stmt = Pi("a", Nat, _eq(_sub(_succ(Var(0)), _succ(_ZERO)), Var(0)))
    assert _run(env, stmt, num_intros=1) is not None


def test_norm_num_closes_closed_subtraction(env):
    """``5 - 2 = 3`` is a closed subtraction, evaluated by the kernel."""
    five = _succ(_succ(_succ(_succ(_succ(_ZERO)))))
    two = _succ(_succ(_ZERO))
    three = _succ(_succ(_succ(_ZERO)))
    assert _run(env, _eq(_sub(five, two), three)) is not None


def test_norm_num_closes_addition(env):
    """The existing addition case still works: ``2 + 3 = 5``."""
    two = _succ(_succ(_ZERO))
    three = _succ(_succ(_succ(_ZERO)))
    five = _succ(_succ(_succ(_succ(_succ(_ZERO)))))
    assert _run(env, _eq(_add(two, three), five)) is not None


def test_norm_num_leaves_unprovable_subtraction_unsolved(env):
    """``n - 1 = n`` is false for ``n = 0``: the goal must stay open."""
    stmt = Pi("n", Nat, _eq(_sub(Var(0), _succ(_ZERO)), Var(0)))
    assert _run(env, stmt, num_intros=1) is None


def test_norm_num_leaves_wrong_closed_subtraction_unsolved(env):
    """``5 - 2 = 4`` does not convert, so no proof is produced."""
    five = _succ(_succ(_succ(_succ(_succ(_ZERO)))))
    two = _succ(_succ(_ZERO))
    four = _succ(_succ(_succ(_succ(_ZERO))))
    assert _run(env, _eq(_sub(five, two), four)) is None


def test_norm_num_leaves_distinct_variables_unsolved(env):
    """``a - 0 = b`` normalises to ``a = b``, which is not provable."""
    stmt = Pi("a", Nat, Pi("b", Nat, _eq(_sub(Var(1), _ZERO), Var(0))))
    assert _run(env, stmt, num_intros=2) is None


def test_a_failed_norm_num_names_the_goal_it_could_not_close(env):
    """The failure result carries the goal, rendered, so the caller can say
    which obligation stopped it - and the goal is still open and unassigned,
    never reported as proved."""
    stmt = Pi("n", Nat, _eq(_sub(Var(0), _succ(_ZERO)), Var(0)))
    metas = MetaContext()
    root = metas.new_meta(stmt, 0)
    state = ProofState(env, metas, Goal(LocalContext(), stmt, root, "t"))
    with CURRENT.run(state):
        intro("n")
        result = norm_num_goal(state)
        assert not result
        # The goal is named through the context, not printed as #0: the
        # reason a reader sees is `(Eq.{1} Nat (Nat.sub n (Nat.succ
        # Nat.zero)) n)` under `n : Nat`.
        assert "n : Nat" in result.goal, result.goal
        assert "#0" not in result.goal, result.goal
        assert "(Eq.{1} Nat (Nat.sub n (Nat.succ Nat.zero)) n)" in result.goal, \
            result.goal
        assert state.goals, "the failed norm_num dropped the goal"
        assert metas.deref(state.goals[0].mvar) == state.goals[0].mvar, \
            "the failed norm_num assigned the goal metavariable"


def test_a_closed_norm_num_carries_no_goal(env):
    """The success path is unaffected: closed is true and there is no reason."""
    two = _succ(_succ(_ZERO))
    three = _succ(_succ(_succ(_ZERO)))
    five = _succ(_succ(_succ(_succ(_succ(_ZERO)))))
    stmt = _eq(_add(two, three), five)
    metas = MetaContext()
    root = metas.new_meta(stmt, 0)
    state = ProofState(env, metas, Goal(LocalContext(), stmt, root, "t"))
    with CURRENT.run(state):
        result = norm_num_goal(state)
        assert result
        assert result.closed is True
        assert result.goal == ""
        assert state.goals == []
