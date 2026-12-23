"""Tests for the elaboration unification engine (``pylean.elaboration.unification``).

Covered fragment:

* identical terms and binder-name alpha-equivalence,
* application-spine unification with metavariable assignment,
* Miller pattern unification (``?m x``),
* occurs checks and the ``UnificationError`` paths (step / depth limits),
* structural descent through lambda / Pi / let / sorts,
* eta expansion, whnf-backed equality, and the ``_reindex`` helper.
"""

import pytest

from pylean.kernel import (
    App,
    Const,
    Lam,
    Let,
    Meta,
    Pi,
    Sort,
    Var,
    level_one,
    level_zero,
)
from pylean.elaboration.metavariables import MetaContext
from pylean.elaboration.unification import UnificationError, Unifier, _reindex
from pylean.stdlib import build_stdlib

Nat = Const("Nat")
Zero = Const("Nat.zero")
Succ = Const("Nat.succ")
NatAdd = Const("Nat.add")


def make_unifier():
    """A fresh unifier over a fresh standard-library environment."""
    return Unifier(build_stdlib(), MetaContext())


def num(n):
    """The numeral ``n`` as a Nat term."""
    result = Zero
    for _ in range(n):
        result = App(Succ, result)
    return result


def nat_pi_type():
    return Pi("n", Nat, Nat)


# ---------------------------------------------------------------------------
# structural equality
# ---------------------------------------------------------------------------

def test_identical_terms_unify():
    u = make_unifier()
    assert u.unify(App(Succ, Zero), App(Succ, Zero)) is True
    assert u.steps >= 1


def test_identical_compound_terms_unify():
    u = make_unifier()
    e = Lam("f", nat_pi_type(), App(App(NatAdd, Var(0)), num(2)))
    assert u.unify(e, e) is True


def test_lambda_binder_names_are_ignored():
    u = make_unifier()
    assert u.unify(Lam("x", Nat, Var(0)), Lam("y", Nat, Var(0))) is True


def test_pi_binder_names_are_ignored():
    u = make_unifier()
    assert u.unify(Pi("x", Nat, Nat), Pi("y", Nat, Nat)) is True


def test_lambda_body_mismatch_fails():
    u = make_unifier()
    assert u.unify(Lam("x", Nat, Zero), Lam("x", Nat, App(Succ, Zero))) is False


def test_lambda_domain_mismatch_fails():
    u = make_unifier()
    assert u.unify(Lam("x", Nat, Var(0)), Lam("x", Const("Bool"), Var(0))) \
        is False


def test_pi_domain_mismatch_fails():
    u = make_unifier()
    assert u.unify(Pi("x", Nat, Nat), Pi("x", Const("Bool"), Nat)) is False


def test_distinct_variables_fail():
    u = make_unifier()
    assert u.unify(Var(0), Var(1)) is False


def test_same_variable_index_unifies():
    """Two occurrences of the same free variable are definitionally equal."""
    u = make_unifier()
    assert u.unify(Var(1), Var(1)) is True


def test_sorts_unify_by_level():
    u = make_unifier()
    assert u.unify(Sort(level_one()), Sort(level_one())) is True
    assert u.unify(Sort(level_zero()), Sort(level_one())) is False


def test_constant_mismatch_fails():
    u = make_unifier()
    assert u.unify(Const("Nat"), Const("Bool")) is False


def test_mixed_kind_falls_back_to_conversion():
    u = make_unifier()
    assert u.unify(Const("Nat"), Var(0)) is False


# ---------------------------------------------------------------------------
# zeta / whnf-backed equality
# ---------------------------------------------------------------------------

def test_let_zeta_reduction_on_left():
    u = make_unifier()
    let = Let("x", Nat, Zero, Var(0))
    assert u.unify(let, Zero) is True


def test_let_zeta_reduction_on_right():
    u = make_unifier()
    let = Let("x", Nat, Zero, Var(0))
    assert u.unify(Zero, let) is True


def test_whnf_delta_iota_equality():
    """``Nat.add 0 b`` reduces (delta + iota) to ``b``."""
    u = make_unifier()
    add_zero = Lam("b", Nat, App(App(NatAdd, Zero), Var(0)))
    assert u.unify(add_zero, Lam("b", Nat, Var(0))) is True


def test_whnf_numeral_equality():
    u = make_unifier()
    assert u.unify(App(Succ, Zero), num(1)) is True


# ---------------------------------------------------------------------------
# eta expansion
# ---------------------------------------------------------------------------

def test_eta_expansion_lambda_vs_constant():
    u = make_unifier()
    assert u.unify(Lam("n", Nat, App(Succ, Var(0))), Succ) is True


def test_eta_expansion_failure():
    u = make_unifier()
    lhs = Lam("n", Nat, App(Succ, Var(0)))
    assert u.unify(lhs, Zero) is False


def test_eta_expansion_constant_vs_lambda():
    """The mirror eta case: a bare constant against a lambda."""
    u = make_unifier()
    assert u.unify(Succ, Lam("n", Nat, App(Succ, Var(0)))) is True


def test_whnf_produces_meta_on_the_left():
    """A beta-reduction under whnf can expose a metavariable head."""
    u = make_unifier()
    redex = App(Lam("x", Nat, Meta(0)), Zero)
    assert u.unify(redex, App(Succ, Zero)) is True
    assert u.metas.assignment(0) == App(Succ, Zero)


def test_whnf_produces_meta_on_the_right():
    u = make_unifier()
    redex = App(Lam("x", Nat, Meta(0)), Zero)
    assert u.unify(App(Succ, Zero), redex) is True
    assert u.metas.assignment(0) == App(Succ, Zero)


# ---------------------------------------------------------------------------
# metavariable assignment (first order)
# ---------------------------------------------------------------------------

def test_meta_assigned_from_left():
    u = make_unifier()
    m = u.metas.new_meta(Nat)
    assert u.unify(m, App(Succ, Zero)) is True
    assert u.metas.assignment(m.id) == App(Succ, Zero)


def test_meta_assigned_from_right():
    u = make_unifier()
    m = u.metas.new_meta(Nat)
    assert u.unify(Zero, m) is True
    assert u.metas.assignment(m.id) == Zero


def test_already_assigned_meta_is_rechecked():
    u = make_unifier()
    m = u.metas.new_meta(Nat)
    u.metas.assign(m.id, App(Succ, Zero))
    # structurally equal after deref
    assert u.unify(m, App(Succ, Zero)) is True
    # and still consistent with an equal-but-distinct term
    assert u.unify(m, num(1)) is True


def test_solve_meta_direct_call_with_assignment():
    """Directly exercising the assigned-meta shortcut of ``_solve_meta``."""
    u = make_unifier()
    m = u.metas.new_meta(Nat)
    u.metas.assign(m.id, Zero)
    assert u._solve_meta(m, Zero) is True


def test_meta_assignment_inside_app_spine():
    """Spine-wise unification with a metavariable argument; the head is
    the (non-reducible) inductive ``Nat.le`` so both spines survive whnf."""
    u = make_unifier()
    m = u.metas.new_meta(Nat)
    le = Const("Nat.le")
    lhs = App(App(le, m), Zero)
    rhs = App(App(le, App(Succ, Zero)), Zero)
    assert u.unify(lhs, rhs) is True
    assert u.metas.assignment(m.id) == App(Succ, Zero)


def test_meta_head_of_spine_assigned_first_order():
    """``?f x == succ x`` with a non-variable argument stays first order."""
    u = make_unifier()
    m = u.metas.new_meta(nat_pi_type())
    assert u.unify(App(m, Zero), App(Succ, Zero)) is True
    assert u.metas.assignment(m.id) == Succ


def test_unsolved_meta_error_renders_types_and_context():
    """An unsolvable metavariable renders like a kernel error: expected
    type, actual term and the metavariable's non-empty local context."""
    from pylean.kernel import KernelError, LocalContext

    u = make_unifier()
    ctx = LocalContext().push("x", Nat)
    m = u.metas.new_meta(Nat, binders=1, context=ctx)
    with pytest.raises(KernelError) as excinfo:
        u.unify(m, App(m, Zero))
    err = excinfo.value
    # the unifier's own contract is preserved ...
    assert isinstance(err, UnificationError)
    assert err.left == m
    assert err.right == App(m, Zero)
    # ... and the kernel's rendering names both types and the context
    text = err.render()
    assert text.startswith("KERNEL ERROR (meta): occurs check failed")
    assert "expression: ?m0" in text
    assert "expected:   Nat" in text
    assert "actual:     (?m0 Nat.zero)" in text
    assert "context:" in text
    assert "x : Nat" in text


def test_meta_context_defaults_to_empty():
    """A meta created without a context reports an empty one, not None."""
    u = make_unifier()
    m = u.metas.new_meta(Nat)
    assert len(u.metas.meta_context(m.id)) == 0


def test_occurs_check_fails():
    u = make_unifier()
    m = u.metas.new_meta(Nat)
    with pytest.raises(UnificationError) as excinfo:
        u.unify(m, App(m, Zero))
    assert "occurs check failed" in str(excinfo.value)
    assert "?m0" in str(excinfo.value)
    assert excinfo.value.left == m
    assert excinfo.value.right == App(m, Zero)


def test_occurs_check_through_assigned_meta():
    """The occurs check also looks through existing assignments."""
    u = make_unifier()
    m = u.metas.new_meta(Nat)
    n = u.metas.new_meta(Nat)
    u.metas.assign(n.id, App(m, Zero))
    with pytest.raises(UnificationError):
        u.unify(m, n)


def test_occurs_helper_directly():
    """``_occurs`` follows assignments even when called on raw terms."""
    u = make_unifier()
    m = u.metas.new_meta(Nat)
    n = u.metas.new_meta(Nat)
    u.metas.assign(n.id, App(m, Zero))
    assert u._occurs(m, n) is True
    k = u.metas.new_meta(Nat)
    u.metas.assign(k.id, Zero)
    assert u._occurs(m, k) is False
    assert u._occurs(m, App(Succ, Zero)) is False


# ---------------------------------------------------------------------------
# Miller pattern unification (?m x)
# ---------------------------------------------------------------------------

def test_pattern_unification_single_binder():
    u = make_unifier()
    m = u.metas.new_meta(nat_pi_type())
    lhs = Lam("n", Nat, App(m, Var(0)))
    rhs = Lam("n", Nat, App(Succ, Var(0)))
    assert u.unify(lhs, rhs) is True
    solution = u.metas.assignment(m.id)
    assert solution == Lam("n", Nat, App(Succ, Var(0)))


def test_pattern_unification_uses_outer_binder():
    """``?m a == a + a`` under two binders abstracts the *outer* variable."""
    u = make_unifier()
    m = u.metas.new_meta(nat_pi_type())
    lhs = Lam("a", Nat, Lam("b", Nat, App(m, Var(1))))
    rhs = Lam("a", Nat, Lam("b", Nat, App(App(NatAdd, Var(1)), Var(1))))
    assert u.unify(lhs, rhs) is True
    solution = u.metas.assignment(m.id)
    assert isinstance(solution, Lam)
    assert solution.domain == Nat
    # applying the solution to `a` must be definitionally equal to a + a
    applied = App(solution, Var(1))
    other = App(App(NatAdd, Var(1)), Var(1))
    assert u.reducer.whnf(applied) == u.reducer.whnf(other)


def test_pattern_head_on_the_right_side():
    u = make_unifier()
    m = u.metas.new_meta(nat_pi_type())
    assert u.unify(App(Succ, Var(0)), App(m, Var(0))) is True
    assert u.metas.assignment(m.id) == Lam("n", Nat, App(Succ, Var(0)))


def test_pattern_requires_pi_typed_meta():
    u = make_unifier()
    m = u.metas.new_meta(Nat)
    with pytest.raises(UnificationError,
                       match="requires a Pi-typed metavariable"):
        u.unify(App(m, Var(0)), App(Succ, Var(0)))


def test_pattern_occurs_check():
    u = make_unifier()
    m = u.metas.new_meta(nat_pi_type())
    with pytest.raises(UnificationError,
                       match="occurs check failed for pattern"):
        u.unify(App(m, Var(0)), App(m, Zero))


def test_two_argument_spine_is_not_a_pattern():
    """``?m x y`` is outside the supported pattern fragment; the meta is
    assigned first-order instead."""
    u = make_unifier()
    m = u.metas.new_meta(Nat)
    lhs = App(App(m, Var(0)), Var(1))
    rhs = App(App(Succ, Var(0)), Var(1))
    assert u.unify(lhs, rhs) is True
    assert u.metas.assignment(m.id) == Succ


def test_spine_argument_mismatch_fails_mid_spine():
    """Equal-length spines whose heads match but a later argument fails."""
    u = make_unifier()
    le = Const("Nat.le")
    lhs = App(App(le, Zero), Zero)
    rhs = App(App(le, Zero), App(Succ, Zero))
    assert u.unify(lhs, rhs) is False


def test_spine_length_mismatch_falls_back_to_conversion():
    u = make_unifier()
    le = Const("Nat.le")
    assert u.unify(App(App(le, Var(0)), Zero), App(le, Var(0))) is False


def test_is_pattern_direct():
    u = make_unifier()
    m = u.metas.new_meta(nat_pi_type())
    assert u._is_pattern(m, [Var(0)]) is True
    assert u._is_pattern(m, [Zero]) is False
    assert u._is_pattern(m, [Var(0), Var(1)]) is False
    assert u._is_pattern(m, []) is False


def test_solve_pattern_direct_with_existing_assignment():
    """Directly exercising the already-assigned branch of ``_solve_pattern``."""
    u = make_unifier()
    m = u.metas.new_meta(nat_pi_type())
    solution = Lam("n", Nat, App(Succ, Var(0)))
    u.metas.assign(m.id, solution)
    assert u._solve_pattern(m, [Var(0)], App(Succ, Var(0))) is True


# ---------------------------------------------------------------------------
# limits and error plumbing
# ---------------------------------------------------------------------------

def test_step_limit_raises():
    u = make_unifier()
    u.max_steps = 0
    with pytest.raises(UnificationError, match="step limit exceeded") as exc:
        u.unify(Zero, App(Succ, Zero))
    assert exc.value.left == Zero
    assert exc.value.right == App(Succ, Zero)


def test_depth_limit_raises():
    u = make_unifier()
    with pytest.raises(UnificationError, match="depth limit exceeded"):
        u.unify(Zero, Zero, depth=101)


def test_unification_error_is_an_exception_with_sides():
    err = UnificationError("boom")
    assert str(err) == "boom"
    assert err.left is None
    assert err.right is None
    lhs, rhs = Zero, App(Succ, Zero)
    err2 = UnificationError("boom2", lhs, rhs)
    assert err2.left is lhs
    assert err2.right is rhs


def test_default_step_budget_is_bounded():
    u = make_unifier()
    assert u.max_steps == 5000


def test_unifier_holds_env_and_metas():
    u = make_unifier()
    assert u.env.has("Nat")
    assert isinstance(u.metas, MetaContext)


# ---------------------------------------------------------------------------
# _reindex helper
# ---------------------------------------------------------------------------

def test_reindex_matching_var():
    assert _reindex(Var(3), 3, 9) == Var(9)


def test_reindex_non_matching_var_untouched():
    assert _reindex(Var(4), 3, 9) == Var(4)


def test_reindex_inside_app():
    e = App(Var(2), Var(3))
    assert _reindex(e, 3, 0) == App(Var(2), Var(0))


def test_reindex_shifts_under_lambda():
    e = Lam("x", Nat, Var(1))   # body: index 0+1
    assert _reindex(e, 0, 3) == Lam("x", Nat, Var(4))


def test_reindex_shifts_under_pi():
    e = Pi("x", Var(1), Var(2))
    assert _reindex(e, 1, 5) == Pi("x", Var(5), Var(6))


def test_reindex_let_all_components():
    e = Let("l", Var(2), Var(2), Var(3))
    assert _reindex(e, 2, 7) == Let("l", Var(7), Var(7), Var(8))


def test_reindex_leaves_other_nodes_alone():
    c = Const("Nat.add", ())
    assert _reindex(c, 0, 5) is c
    m = Meta(3)
    assert _reindex(m, 0, 5) is m
    s = Sort(level_zero())
    assert _reindex(s, 0, 5) is s
