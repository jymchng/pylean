"""The simplifier's result does not depend on the order lemmas are listed in.

``simp`` applies a lemma set, and the set is a list that callers (and the
``@simp`` registry) may hand over in any order.  A proof automation whose
output decides whether a proof closes must not change its normal form - or its
closed/open verdict - because an unrelated lemma was registered first, so each
goal below is simplified twice, once with the default order and once with a
fixed-seed shuffle of the same lemmas, and the two runs must agree.
"""

import random

import pytest

from pylean.automation import simplifier
from pylean.automation.simplifier import SIMPLE_SIMP_LEMMAS, simp_goal
from pylean.elaboration.metavariables import MetaContext
from pylean.kernel import App, Const, LocalContext, Pi, Var, level_one
from pylean.stdlib import build_stdlib
from pylean.tactics import intro
from pylean.tactics.engine import CURRENT, Goal, ProofState


def _eq(a, b):
    return App(App(App(Const("Eq", (level_one(),)), Const("Nat")), a), b)


def _add(a, b):
    return App(App(Const("Nat.add"), a), b)


def _mul(a, b):
    return App(App(Const("Nat.mul"), a), b)


_ZERO = Const("Nat.zero")


def _succ_zero():
    return App(Const("Nat.succ"), _ZERO)


def _pi(names, body):
    for name in reversed(names):
        body = Pi(name, Const("Nat"), body)
    return body


# (label, binder names, statement) - every one is a Nat goal the default lemma
# set can act on.
GOALS = [
    ("n + 0 = n", ["n"], _pi(["n"], _eq(_add(Var(0), _ZERO), Var(0)))),
    ("0 + n = n", ["n"], _pi(["n"], _eq(_add(_ZERO, Var(0)), Var(0)))),
    ("n * 1 = n", ["n"], _pi(["n"], _eq(_mul(Var(0), _succ_zero()), Var(0)))),
    ("1 * n = n", ["n"], _pi(["n"], _eq(_mul(_succ_zero(), Var(0)), Var(0)))),
    ("n * 0 = 0", ["n"], _pi(["n"], _eq(_mul(Var(0), _ZERO), _ZERO))),
    ("n + 0 = 0 + n", ["n"],
     _pi(["n"], _eq(_add(Var(0), _ZERO), _add(_ZERO, Var(0))))),
    ("a + b = b + a", ["a", "b"],
     _pi(["a", "b"], _eq(_add(Var(1), Var(0)), _add(Var(0), Var(1))))),
    ("(a + b) + c = a + (b + c)", ["a", "b", "c"],
     _pi(["a", "b", "c"],
         _eq(_add(_add(Var(2), Var(1)), Var(0)),
             _add(Var(2), _add(Var(1), Var(0)))))),
]


def _run(env, statement, num_intros, lemmas):
    """Simplify ``statement`` with exactly ``lemmas``.

    Returns ``(closed, normal_form)``: whether every goal was discharged, and
    the sorted rendered types of the goals still open (empty when closed).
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
        return (not state.goals,
                tuple(sorted(str(g.ty) for g in state.goals)))
    finally:
        simplifier.SIMPLE_SIMP_LEMMAS[:] = saved


@pytest.fixture()
def env():
    return build_stdlib()


@pytest.mark.parametrize("label,names,statement", GOALS,
                         ids=[g[0] for g in GOALS])
def test_simp_is_order_independent(env, label, names, statement):
    """The default order and a fixed-seed shuffle agree on every goal."""
    shuffled = list(SIMPLE_SIMP_LEMMAS)
    random.Random(0).shuffle(shuffled)
    assert shuffled != list(SIMPLE_SIMP_LEMMAS), \
        "the shuffle must actually change the order"

    first = _run(env, statement, len(names), list(SIMPLE_SIMP_LEMMAS))
    second = _run(env, statement, len(names), shuffled)

    assert first == second, (
        "%s: the simplifier depends on the lemma order\n  default: %r\n"
        "  shuffled: %r" % (label, first, second))
