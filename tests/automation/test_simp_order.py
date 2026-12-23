"""Tests for simp's order lemmas (pylean.automation.simplifier).

``Nat.le`` has its own inductive in the standard library, so the order lemmas
(``le_refl``, ``le_succ``, ``zero_le``, ``le_step``, ``le_trans``) are
propositions rather than equations: the simplifier cannot rewrite with them,
it closes a goal with them (``_try_close_lemma``).  These tests pin each
closure, the negative direction (a false order goal stays open and is never
claimed as a proof), and that the new lemmas are axiom-free.
"""
import pytest

from pylean.automation import simplifier
from pylean.automation.simplifier import SIMPLE_SIMP_LEMMAS, simp_goal
from pylean.elaboration.metavariables import MetaContext
from pylean.kernel import App, Const, LocalContext, Pi, TypeChecker, Var
from pylean.stdlib import build_stdlib
from pylean.tactics import intro
from pylean.tactics.engine import CURRENT, Goal, ProofState

# The order lemmas under test: the ones the simplifier closes goals with.
ORDER_LEMMAS = ("le_refl", "le_succ", "zero_le", "le_step", "le_trans")

_NAT = Const("Nat")
_ZERO = Const("Nat.zero")


def _le(a, b):
    return App(App(Const("Nat.le"), a), b)


def _succ(a):
    return App(Const("Nat.succ"), a)


def _pi(names, body):
    for name in reversed(names):
        body = Pi(name, _NAT, body)
    return body


def _imp(a, b):
    return Pi("_h", a, b)


def _run(env, statement, num_intros, lemmas):
    """Run simp with exactly ``lemmas``; return (closed, remaining goals).

    A closed run also kernel-checks the assembled proof term, so "closed" is
    never a tactic's word alone.
    """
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


def _without_order(lemmas):
    return [(name, ordered) for name, ordered in lemmas
            if name not in ORDER_LEMMAS]


@pytest.fixture()
def env():
    return build_stdlib()


# (label, statement, intros)
CLOSABLE = [
    ("x <= x", _pi(["x"], _le(Var(0), Var(0))), 1),
    ("0 <= x", _pi(["x"], _le(_ZERO, Var(0))), 1),
    ("x <= succ x", _pi(["x"], _le(Var(0), _succ(Var(0)))), 1),
    # under x y, the premise is x <= y; under its binder every index shifts
    ("x <= y -> x <= succ y",
     _pi(["x", "y"], _imp(_le(Var(1), Var(0)), _le(Var(2), _succ(Var(1))))), 3),
    # under x y z: h1 : x <= y; under h1: h2 : y <= z; under both: x <= z
    ("x <= y -> y <= z -> x <= z",
     _pi(["x", "y", "z"],
         _imp(_le(Var(2), Var(1)),
              _imp(_le(Var(2), Var(1)), _le(Var(4), Var(2))))), 5),
]

NOT_CLOSABLE = [
    ("succ x <= x", _pi(["x"], _le(_succ(Var(0)), Var(0))), 1),
    ("x <= 0", _pi(["x"], _le(Var(0), _ZERO)), 1),
]


@pytest.mark.parametrize("label,statement,intros", CLOSABLE,
                         ids=[g[0] for g in CLOSABLE])
def test_order_lemma_closes_what_it_could_not_before(env, label, statement,
                                                     intros):
    """Each goal is open without the order lemmas and closed with them."""
    before = _run(env, statement, intros, _without_order(SIMPLE_SIMP_LEMMAS))
    assert before[0] is False, (
        "%s: the goal closed without any order lemma, so it does not pin the "
        "new ones: %r" % (label, before))

    after = _run(env, statement, intros, list(SIMPLE_SIMP_LEMMAS))
    assert after[0] is True, "%s: simp did not close the goal: %r" % (label,
                                                                    after)


@pytest.mark.parametrize("label,statement,intros", NOT_CLOSABLE,
                         ids=[g[0] for g in NOT_CLOSABLE])
def test_a_false_order_goal_stays_open(env, label, statement, intros):
    """A goal that is not true is left open - never a fake proof."""
    after = _run(env, statement, intros, list(SIMPLE_SIMP_LEMMAS))
    assert after[0] is False, (
        "%s: simp claimed to close a goal that is not true: %r" % (label, after))


def test_order_lemmas_are_axiom_free(env):
    """Registering the order lemmas adds no axiom to the footprint."""
    for lemma in ORDER_LEMMAS:
        assert env.find(lemma) is not None, lemma + " is not in the stdlib"
        assert env.transitive_axioms(lemma) == [], lemma + " depends on an axiom"
        assert (lemma, False) in SIMPLE_SIMP_LEMMAS, \
            lemma + " is not registered in simp's lemma set"
