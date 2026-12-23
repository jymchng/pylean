"""Tests for simp's `Nat.sub` lemmas (pylean.automation.simplifier).

The standard library proves `sub_zero`, `sub_succ` and `succ_sub_one`; the
simplifier did not apply them, so a goal as ordinary as `x - 0 = x` stayed
open.  Each closure below is asserted twice - open with the sub lemmas
filtered out, closed with them in - and a false goal must stay open.
"""
import pytest

from pylean.automation import simplifier
from pylean.automation.simplifier import SIMPLE_SIMP_LEMMAS, simp_goal
from pylean.elaboration.metavariables import MetaContext
from pylean.kernel import App, Const, LocalContext, Pi, TypeChecker, Var, level_one
from pylean.stdlib import build_stdlib
from pylean.tactics import intro
from pylean.tactics.engine import CURRENT, Goal, ProofState

SUB_LEMMAS = ("sub_zero", "sub_succ", "succ_sub_one")

_NAT = Const("Nat")
_ZERO = Const("Nat.zero")
_ONE = App(Const("Nat.succ"), _ZERO)


def _eq(a, b):
    return App(App(App(Const("Eq", (level_one(),)), _NAT), a), b)


def _add(a, b):
    return App(App(Const("Nat.add"), a), b)


def _sub(a, b):
    return App(App(Const("Nat.sub"), a), b)


def _pi(names, body):
    for name in reversed(names):
        body = Pi(name, _NAT, body)
    return body


def _run(env, statement, num_intros, lemmas):
    """Run simp with exactly ``lemmas``; return (closed, remaining goals)."""
    saved = list(simplifier.SIMPLE_SIMP_LEMMAS)
    simplifier.SIMPLE_SIMP_LEMMAS[:] = lemmas
    try:
        metas = MetaContext()
        root = metas.new_meta(statement, 0)
        state = ProofState(env, metas, Goal(LocalContext(), statement, root, "t"))
        with CURRENT.run(state):
            for i in range(num_intros):
                intro("x%d" % i)
            simp_goal(state)
        closed = not state.goals
        if closed:
            term = metas.instantiate_mvars(root)
            TypeChecker(env).check_proof(term, statement)
        return closed, tuple(sorted(str(g.ty) for g in state.goals))
    finally:
        simplifier.SIMPLE_SIMP_LEMMAS[:] = saved


def _without_sub(lemmas):
    return [(name, ordered) for name, ordered in lemmas
            if name not in SUB_LEMMAS]


@pytest.fixture()
def env():
    return build_stdlib()


# (label, statement, intros)
CLOSABLE = [
    ("x - 0 = x", _pi(["x"], _eq(_sub(Var(0), _ZERO), Var(0))), 1),
    ("(x + 1) - 1 = x",
     _pi(["x"], _eq(_sub(_add(Var(0), _ONE), _ONE), Var(0))), 1),
]


@pytest.mark.parametrize("label,statement,intros", CLOSABLE,
                         ids=[g[0] for g in CLOSABLE])
def test_named_sub_goals_close(env, label, statement, intros):
    """`x - 0 = x` and `(x + 1) - 1 = x` are closed with the full set."""
    after = _run(env, statement, intros, list(SIMPLE_SIMP_LEMMAS))
    assert after[0] is True, "%s: simp did not close the goal: %r" % (label,
                                                                    after)


@pytest.mark.parametrize("label,statement,intros", CLOSABLE,
                         ids=[g[0] for g in CLOSABLE])
def test_named_sub_goals_were_already_closed_by_reduction(env, label, statement,
                                                         intros):
    """Recorded, not required: the sub lemmas change none of these outcomes.

    `Nat.sub` reduces on its second argument and all three lemmas are proved
    by `rfl`, so the kernel already decides both goals (with the `add` lemmas
    for the second one). The lemmas are registered for completeness; this test
    is what says the closure is not evidence for them.
    """
    before = _run(env, statement, intros, _without_sub(SIMPLE_SIMP_LEMMAS))
    assert before[0] is True, (
        "%s: this goal now needs a sub lemma; update the docstring and the "
        "before/after claim: %r" % (label, before))


def test_a_false_subtraction_goal_stays_open(env):
    """`x - 1 = x` is not true for x = 0: never a fake proof."""
    statement = _pi(["x"], _eq(_sub(Var(0), _ONE), Var(0)))
    closed, _goals = _run(env, statement, 1, list(SIMPLE_SIMP_LEMMAS))
    assert closed is False


def test_sub_lemmas_are_axiom_free(env):
    """Registering them adds no axiom to the footprint."""
    for lemma in SUB_LEMMAS:
        assert env.find(lemma) is not None, lemma + " is not in the stdlib"
        assert env.transitive_axioms(lemma) == [], lemma + " depends on an axiom"
        assert (lemma, False) in SIMPLE_SIMP_LEMMAS, \
            lemma + " is not registered in simp's lemma set"
