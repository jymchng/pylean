import pytest
from pylean.kernel import (
    Var, Const, App, Lam, Pi, lift, lower, instantiate, instantiate_many,
    replace_var, subst_binder, occurs, occurs_with_lift,
)


def test_lift_basic():
    e = App(Var(0), Var(1))
    lifted = lift(e, 1)
    assert lifted == App(Var(1), Var(2))


def test_lift_with_cutoff():
    e = App(Var(0), Var(1))
    lifted = lift(e, 1, cutoff=1)
    assert lifted == App(Var(0), Var(2))


def test_lift_zero_is_identity():
    e = App(Var(0), Var(1))
    assert lift(e, 0) is e


def test_lift_under_binders():
    body = App(Var(1), Var(0))   # Var(1) free, Var(0) bound
    lifted = lift(Lam("x", Const("Nat"), body), 1)
    # the free var shifts, the bound one does not
    assert lifted.body == App(Var(2), Var(0))


def test_lower():
    e = App(Var(1), Var(2))
    assert lower(e, 1) == App(Var(0), Var(1))


def test_lower_below_zero_raises():
    with pytest.raises(ValueError):
        lower(Var(0), 1)


def test_instantiate_top():
    # (fun x => f x) instantiated at zero: Var(0) -> c, Var(1) -> Var(0)
    e = App(Var(0), Var(1))
    result = instantiate(e, Const("c"), 0)
    assert result == App(Const("c"), Var(0))


def test_instantiate_nested_binder():
    # body under one extra binder: Var(0) is the inner binder, Var(1) the
    # target; substituting the target must lift the replacement
    e = Lam("y", Const("Nat"), App(Var(0), Var(1)))
    result = instantiate(e, Const("c"), 0)
    assert result.body == App(Var(0), Const("c"))


def test_instantiate_many():
    # telescope elimination: Var(0..k) replaced simultaneously
    e = App(App(Var(0), Var(1)), Var(2))
    result = instantiate_many(e, [Const("a"), Const("b")])
    # Var(0) -> a, Var(1) -> b, Var(2) -> Var(0)
    assert result == App(App(Const("a"), Const("b")), Var(0))


def test_replace_var_keeps_other_indices():
    e = App(Var(2), Var(0))
    result = replace_var(e, 2, Const("c"))
    assert result == App(Const("c"), Var(0))


def test_replace_var_lifts_replacement_under_binders():
    e = Lam("y", Const("Nat"), App(Var(0), Var(1)))
    result = replace_var(e, 1, Const("c"))
    assert result.body == App(Var(0), Const("c"))


def test_subst_binder():
    p = Pi("x", Const("Nat"), App(Var(0), Var(1)))
    result = subst_binder(p, Const("c"))
    # body[c/x] with decrementing
    assert result == App(Const("c"), Var(0))


def test_occurs():
    e = App(Var(0), Var(5))
    assert occurs(e, 5)
    assert not occurs(e, 3)


def test_occurs_with_lift():
    e = Lam("x", Const("Nat"), Var(1))   # Var(1) at depth 1 -> outer Var(0)
    assert occurs_with_lift(e, 0)
    assert not occurs_with_lift(e, 1)
