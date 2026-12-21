"""Extra substitution tests: binder-aware edge cases of ``lift``/``lower``,
``instantiate`` and ``replace_var`` (Let nodes, cutoff interactions,
multiple shifts, capture avoidance) plus ``subst_binder`` error paths.

The basic operations are covered in ``test_substitution.py``; this module
targets the branches that were not exercised there.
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
    instantiate,
    instantiate_many,
    lift,
    level_zero,
    lower,
    occurs,
    occurs_with_lift,
    replace_var,
    subst_binder,
)

T = Const("T")
C = Const("c")


# ---------------------------------------------------------------------------
# lift
# ---------------------------------------------------------------------------

def test_lift_lets():
    """lift descends into Let nodes: value in the outer scope, body shifted."""
    e = Let("x", T, Var(0), App(Var(1), Var(0)))
    assert lift(e, 1) == Let("x", T, Var(1), App(Var(2), Var(0)))


def test_lift_multiple_shifts():
    """n > 1 shifts every free variable by n at once."""
    assert lift(Var(0), 3) == Var(3)
    assert lift(App(Var(0), Var(1)), 2) == App(Var(2), Var(3))


def test_lift_under_two_binders():
    """The depth accumulates: under two binders Var(2) is the outer Var(0)."""
    inner = Lam("a", T, Lam("b", T, Var(2)))
    assert lift(inner, 1) == Lam("a", T, Lam("b", T, Var(3)))


def test_lift_cutoff_interacts_with_depth():
    """The cutoff is compared against ``index - depth`` under binders."""
    # under one binder, Var(1) refers to outer Var(0): with cutoff 1 it
    # must not be shifted
    e = Lam("y", T, App(Var(1), Var(0)))
    assert lift(e, 1, cutoff=1) == Lam("y", T, App(Var(1), Var(0)))
    # Var(2) under one binder is outer Var(1): shifted by 1
    assert lift(Lam("y", T, Var(2)), 1, cutoff=1) == \
        Lam("y", T, Var(3))


def test_lift_lower_round_trip():
    """lower undoes lift on a term with free variables."""
    e = App(Var(0), Var(1))
    assert lower(lift(e, 2), 2) == e


def test_lift_neutral_nodes_are_untouched():
    """Sort/Const/Meta carry no variables and are returned unchanged."""
    for e in (Sort(level_zero()), C, Meta(0)):
        assert lift(e, 5) == e


# ---------------------------------------------------------------------------
# lower
# ---------------------------------------------------------------------------

def test_lower_zero_is_identity():
    e = App(Var(0), Var(1))
    assert lower(e, 0) is e


def test_lower_cutoff_leaves_small_indices_alone():
    """Indices below the cutoff are untouched (also under binders)."""
    assert lower(Var(0), 1, cutoff=1) == Var(0)
    assert lower(Var(1), 1, cutoff=1) == Var(0)


def test_lower_lams_and_pis():
    """lower descends into Lam and Pi, shifting only free variables."""
    assert lower(Lam("x", T, App(Var(2), Var(0))), 1) == \
        Lam("x", T, App(Var(1), Var(0)))
    assert lower(Pi("x", T, App(Var(2), Var(0))), 1) == \
        Pi("x", T, App(Var(1), Var(0)))


def test_lower_lets():
    """lower treats the Let value like an outer term and the body as bound."""
    e = Let("x", T, Var(2), App(Var(3), Var(0)))
    assert lower(e, 1) == Let("x", T, Var(1), App(Var(2), Var(0)))


def test_lower_neutral_nodes_are_untouched():
    assert lower(C, 1) == C
    assert lower(Sort(level_zero()), 1) == Sort(level_zero())
    assert lower(Meta(3), 1) == Meta(3)


def test_lower_under_binder_that_would_dangle_raises():
    """A free variable that would collapse onto the binder is an error."""
    # Var(1) under one binder refers to the outer scope; lowering it
    # would make it point at the binder itself.
    with pytest.raises(ValueError, match="below the binder depth"):
        lower(Lam("x", T, Var(1)), 1)


# ---------------------------------------------------------------------------
# instantiate
# ---------------------------------------------------------------------------

def test_instantiate_inside_a_let():
    """instantiate substitutes in Let values and shifts the body scope."""
    e = Let("x", T, Var(1), App(Var(0), Var(2)))
    assert instantiate(e, C, 0) == Let("x", T, Var(0), App(Var(0), Var(1)))


def test_instantiate_lifts_a_variable_replacement():
    """If the replacement is itself a variable it is lifted per binder."""
    e = Lam("y", T, App(Var(0), Var(1)))
    assert instantiate(e, Var(5), 0) == Lam("y", T, App(Var(0), Var(6)))


def test_instantiate_at_a_nonzero_index():
    """Substituting Var(1) leaves Var(0) alone and decrements Var(2)."""
    e = App(App(Var(0), Var(1)), Var(2))
    assert instantiate(e, C, 1) == App(App(Var(0), C), Var(1))


def test_instantiate_many_no_arguments_is_identity():
    e = App(Var(0), Var(1))
    assert instantiate_many(e, []) is e


def test_instantiate_many_three_arguments():
    """All telescopes are consumed simultaneously."""
    e = App(App(App(Var(0), Var(1)), Var(2)), Var(3))
    result = instantiate_many(e, [Const("a"), Const("b"), Const("d")])
    assert result == App(App(App(Const("a"), Const("b")), Const("d")), Var(0))


# ---------------------------------------------------------------------------
# replace_var
# ---------------------------------------------------------------------------

def test_replace_var_in_pis():
    """replace_var descends into Pi domains and codomains."""
    e = Pi("x", T, App(Var(0), Var(1)))
    assert replace_var(e, 0, C) == Pi("x", T, App(C, Var(1)))


def test_replace_var_lifts_a_variable_replacement():
    """When the replacement is a variable it is lifted per binder."""
    e = Lam("y", T, Var(0))
    assert replace_var(e, 0, Var(0)) == Lam("y", T, Var(1))


def test_replace_var_in_lets():
    """replace_var rewrites the Let value and lifts inside the body."""
    e = Let("x", T, Var(0), App(Var(0), Var(1)))
    assert replace_var(e, 0, C) == Let("x", T, C, App(C, Var(1)))


def test_replace_var_in_lambda_domain():
    """The binder domain is rewritten too; other indices keep their meaning."""
    e = Lam("x", Var(0), Var(1))
    assert replace_var(e, 0, C) == Lam("x", C, Var(1))


def test_replace_var_neutral_nodes_are_untouched():
    """Const/Sort/Meta never contain Var(k)."""
    assert replace_var(C, 0, Var(7)) == C
    assert replace_var(Sort(level_zero()), 0, Var(7)) == Sort(level_zero())
    assert replace_var(Meta(1), 0, Var(7)) == Meta(1)


def test_replace_var_no_occurrence_is_structurally_equal():
    e = Lam("y", T, Var(0))
    assert replace_var(e, 5, C) == e


# ---------------------------------------------------------------------------
# subst_binder
# ---------------------------------------------------------------------------

def test_subst_binder_on_a_let():
    """Let nodes also have a binder body (zeta-style opening)."""
    e = Let("x", Const("Nat"), Const("Nat.zero"), App(Var(0), Var(1)))
    assert subst_binder(e, C) == App(C, Var(0))


def test_subst_binder_rejects_non_binders():
    """Terms without a binder body fail with a TypeError."""
    with pytest.raises(TypeError, match="binder body"):
        subst_binder(C, C)
    with pytest.raises(TypeError, match="binder body"):
        subst_binder(Var(0), C)


# ---------------------------------------------------------------------------
# occurs / occurs_with_lift (supplementary cases)
# ---------------------------------------------------------------------------

def test_occurs_inside_pi_and_let():
    e = Pi("x", T, Let("y", T, Var(0), Var(3)))
    assert occurs(e, 3)
    assert not occurs(e, 1)


def test_occurs_with_lift_under_nested_binders():
    """Var(k + depth) matches an outer free variable under k binders."""
    e = Lam("a", T, Lam("b", T, Var(2)))   # outer Var(0) at depth 2
    assert occurs_with_lift(e, 0)
    assert not occurs_with_lift(e, 3)


def test_subst_binder_on_lam_and_pi():
    """Lam and Pi bodies are opened the same way (Lam: body, Pi: codomain)."""
    pi = Pi("x", Const("Nat"), App(Var(0), Var(1)))
    assert subst_binder(pi, C) == App(C, Var(0))
    lam = Lam("x", Const("Nat"), App(Var(0), Var(1)))
    assert subst_binder(lam, C) == App(C, Var(0))
