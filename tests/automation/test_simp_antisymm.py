"""``simp`` uses ``Nat`` antisymmetry.

``le_antisymm : forall a b, a <= b -> b <= a -> a = b`` is what turns an order
goal into an equality goal - the shape most loop invariants end in. The order
lemmas already in the simp set are closing rules (``_try_close_lemma``), and
antisymmetry is the one whose conclusion is an *equation*: the goal is matched
against ``a = b``, and the two proof arguments are filled from the local
hypotheses.

The before/after is measured, not assumed: the same goal is run with the
default set and with the default set minus ``le_antisymm``, and only the first
closes. The negative cases are a goal with one of the two order hypotheses and
a goal whose hypotheses order the two sides the right way but name the wrong
pair, so a rule that closed on any ``<=`` hypothesis would fail here.
"""
import pytest

from pylean.stdlib import build_stdlib
from pylean.kernel import (
    LocalContext, TypeChecker, level_one,
)
from pylean.logic.named import nvar, nconst, npi, napp, to_de_brujin
from pylean.tactics import intro
from pylean.tactics.engine import CURRENT, ProofState, Goal
from pylean.elaboration.metavariables import MetaContext
from pylean.automation import simplifier
from pylean.automation.simplifier import simp_goal, SIMPLE_SIMP_LEMMAS


Nat = nconst("Nat")


def _le(a, b):
    return napp(nconst("Nat.le"), a, b)


def _eq(a, b):
    return napp(nconst("Eq", level_one()), Nat, a, b)


def _goal(named):
    return to_de_brujin(named, [])


def _antisymm_goal():
    """forall a b, a <= b -> b <= a -> a = b."""
    return _goal(npi("a", Nat, npi("b", Nat,
                npi("h1", _le(nvar("a"), nvar("b")),
                    npi("h2", _le(nvar("b"), nvar("a")),
                        _eq(nvar("a"), nvar("b")))))))


def _close(env, statement, num_intros, lemmas):
    """Run simp with exactly ``lemmas``; the proof term if every goal closed
    and the term kernel-checks, else None."""
    saved = list(simplifier.SIMPLE_SIMP_LEMMAS)
    simplifier.SIMPLE_SIMP_LEMMAS[:] = lemmas
    try:
        metas = MetaContext()
        root = metas.new_meta(statement, 0)
        state = ProofState(env, metas,
                           Goal(LocalContext(), statement, root, "t"))
        with CURRENT.run(state):
            for i in range(num_intros):
                intro("x%d" % i)
            simp_goal(state)
        if state.goals:
            return None
        term = metas.instantiate_mvars(root)
        TypeChecker(env).check_proof(term, statement)
        return term
    finally:
        simplifier.SIMPLE_SIMP_LEMMAS[:] = saved


@pytest.fixture()
def env():
    return build_stdlib()


def test_le_antisymm_is_registered_and_axiom_free(env):
    """The lemma is in the default set and rests on no axiom."""
    assert ("le_antisymm", False) in SIMPLE_SIMP_LEMMAS
    assert env.find("le_antisymm") is not None
    assert env.transitive_axioms("le_antisymm") == []


def test_simp_closes_antisymmetry_goal(env):
    """After: two order hypotheses in both directions close `a = b`."""
    assert _close(env, _antisymm_goal(), 4, SIMPLE_SIMP_LEMMAS) is not None


def test_simp_without_antisymm_leaves_the_goal(env):
    """Before: the same goal stays open without `le_antisymm`."""
    without = [l for l in SIMPLE_SIMP_LEMMAS if l[0] != "le_antisymm"]
    assert _close(env, _antisymm_goal(), 4, without) is None


def test_simp_does_not_close_a_one_sided_order_goal(env):
    """One direction of the order is not antisymmetry: the goal stays open."""
    one_sided = _goal(npi("a", Nat, npi("b", Nat,
                      npi("h1", _le(nvar("a"), nvar("b")),
                          _eq(nvar("a"), nvar("b"))))))
    assert _close(env, one_sided, 3, SIMPLE_SIMP_LEMMAS) is None


def test_simp_does_not_close_an_unrelated_equality(env):
    """Hypotheses about other terms must not close `a = b`."""
    unrelated = _goal(npi("a", Nat, npi("b", Nat, npi("c", Nat,
                        npi("h1", _le(nvar("c"), nvar("b")),
                            npi("h2", _le(nvar("b"), nvar("c")),
                                _eq(nvar("a"), nvar("b"))))))))
    assert _close(env, unrelated, 5, SIMPLE_SIMP_LEMMAS) is None
