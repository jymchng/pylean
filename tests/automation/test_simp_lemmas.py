"""Tests for the simplifier's lemma set (pylean.automation.simplifier).

The extended set must contain the standard Nat lemmas, each new lemma must
be axiom-free, and a goal must genuinely need a new lemma to close.
"""
import pytest

from pylean.stdlib import build_stdlib
from pylean.kernel import Const, Pi, App, Var, LocalContext, level_one, TypeChecker
from pylean.tactics import intro
from pylean.tactics.engine import CURRENT, ProofState, Goal
from pylean.elaboration.metavariables import MetaContext
from pylean.automation import simplifier
from pylean.automation.simplifier import simp_goal, SIMPLE_SIMP_LEMMAS


def _eq(a, b):
    return App(App(App(Const("Eq", (level_one(),)), Const("Nat")), a), b)


def _add(a, b):
    return App(App(Const("Nat.add"), a), b)


def _mul(a, b):
    return App(App(Const("Nat.mul"), a), b)


def _succ(a):
    return App(Const("Nat.succ"), a)


_ZERO = Const("Nat.zero")


def _close_with(env, statement, num_intros, lemmas):
    """Run simp with exactly ``lemmas`` on ``statement``; return the proof
    term when every goal is closed and kernel-checks, else ``None``."""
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


def test_simp_set_contains_extended_nat_lemmas():
    names = {name for name, _ordered in SIMPLE_SIMP_LEMMAS}
    for lemma in ("zero_add", "mul_one", "one_mul", "add_assoc",
                  "add_right_comm", "mul_assoc", "left_distrib",
                  "right_distrib"):
        assert lemma in names


def test_new_lemmas_are_axiom_free(env):
    for lemma in ("zero_add", "mul_one", "one_mul", "right_distrib",
                  "mul_assoc"):
        assert env.find(lemma) is not None
        assert env.transitive_axioms(lemma) == []


def _assoc_stmt():
    return Pi("a", Const("Nat"),
              Pi("b", Const("Nat"),
                 Pi("c", Const("Nat"),
                    _eq(_add(_add(Var(2), Var(1)), Var(0)),
                        _add(Var(2), _add(Var(1), Var(0)))))))


def test_add_assoc_closes_only_with_add_assoc(env):
    stmt = _assoc_stmt()
    without = [("add_zero", False), ("add_succ", False)]
    with_assoc = without + [("add_assoc", False)]
    assert _close_with(env, stmt, 3, without) is None
    assert _close_with(env, stmt, 3, with_assoc) is not None


def test_one_mul_closes_with_full_set(env):
    stmt = Pi("n", Const("Nat"), _eq(_mul(_succ(_ZERO), Var(0)), Var(0)))
    assert _close_with(env, stmt, 1, list(SIMPLE_SIMP_LEMMAS)) is not None


def test_rfl_lemma_rewrites_to_a_strictly_smaller_goal(env):
    """``zero_add`` is proved by ``rfl``; the rewrite must use the lemma's
    statement, not the reflexive type of its proof (which would be a
    no-op rewrite that succeeds forever)."""
    from pylean.tactics.engine import CURRENT
    from pylean.automation.simplifier import _try_rewrite_lemma

    stmt = Pi("n", Const("Nat"), _eq(_add(_ZERO, Var(0)), Var(0)))
    metas = MetaContext()
    root = metas.new_meta(stmt, 0)
    state = ProofState(env, metas, Goal(LocalContext(), stmt, root, "t"))
    with CURRENT.run(state):
        intro("n")
        decl = env.get("zero_add")
        assert _try_rewrite_lemma(state, "zero_add", decl.type, False)
        assert state.current.ty == _eq(Var(0), Var(0))


def test_simp_does_not_loop_on_rfl_lemmas(env):
    """The succ case of ``n + 0 = 0 + n``: ``zero_add`` used to rewrite
    ``0 + succ n`` to itself forever, so simp never reached ``rfl``."""
    stmt = Pi("n", Const("Nat"),
              _eq(_succ(Var(0)), _add(_ZERO, _succ(Var(0)))))
    assert _close_with(env, stmt, 1, list(SIMPLE_SIMP_LEMMAS)) is not None


# ---------------------------------------------------------------------------
# multiplication: distributivity, associativity and commutativity
# ---------------------------------------------------------------------------

def _forall3(body):
    return Pi("a", Const("Nat"),
              Pi("b", Const("Nat"), Pi("c", Const("Nat"), body)))


def test_right_distrib_closes(env):
    """a * (b + c) = a * b + a * c, closed by right_distrib."""
    stmt = _forall3(_eq(_mul(Var(2), _add(Var(1), Var(0))),
                        _add(_mul(Var(2), Var(1)), _mul(Var(2), Var(0)))))
    assert _close_with(env, stmt, 3, list(SIMPLE_SIMP_LEMMAS)) is not None


def test_left_distrib_closes(env):
    """(a + b) * c = a * c + b * c, closed by left_distrib."""
    stmt = _forall3(_eq(_mul(_add(Var(2), Var(1)), Var(0)),
                        _add(_mul(Var(2), Var(0)), _mul(Var(1), Var(0)))))
    assert _close_with(env, stmt, 3, list(SIMPLE_SIMP_LEMMAS)) is not None


def test_mul_assoc_closes(env):
    """(a * b) * c = a * (b * c), closed by mul_assoc."""
    stmt = _forall3(_eq(_mul(_mul(Var(2), Var(1)), Var(0)),
                        _mul(Var(2), _mul(Var(1), Var(0)))))
    assert _close_with(env, stmt, 3, list(SIMPLE_SIMP_LEMMAS)) is not None


def test_mul_zero_closes(env):
    """a * 0 = 0, closed by mul_zero."""
    stmt = Pi("n", Const("Nat"), _eq(_mul(Var(0), _ZERO), _ZERO))
    assert _close_with(env, stmt, 1, list(SIMPLE_SIMP_LEMMAS)) is not None


def test_mul_comm_closes(env):
    """a * b = b * a: the ordered lemma is compared on the instantiated
    equation, so it rewrites once and rfl finishes instead of looping."""
    stmt = Pi("a", Const("Nat"),
              Pi("b", Const("Nat"),
                 _eq(_mul(Var(1), Var(0)), _mul(Var(0), Var(1)))))
    assert _close_with(env, stmt, 2, list(SIMPLE_SIMP_LEMMAS)) is not None


def test_a_false_multiplication_goal_stays_open(env):
    """a * (b + c) = a * b is not true, and simp must not "close" it."""
    stmt = _forall3(_eq(_mul(Var(2), _add(Var(1), Var(0))),
                        _mul(Var(2), Var(1))))
    assert _close_with(env, stmt, 3, list(SIMPLE_SIMP_LEMMAS)) is None


def test_a_false_mul_zero_goal_stays_open(env):
    """a * 0 = a is not true, and simp must not "close" it."""
    stmt = Pi("n", Const("Nat"), _eq(_mul(Var(0), _ZERO), Var(0)))
    assert _close_with(env, stmt, 1, list(SIMPLE_SIMP_LEMMAS)) is None
