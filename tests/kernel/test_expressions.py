import pytest
from pylean.kernel import (
    Sort, Var, Const, App, Lam, Pi, Let, Meta, BinderInfo,
    level_zero, level_one, level_param, level_max, level_imax, app_n,
    unfold_app, substitute_levels_in_expr,
)
from pylean.kernel.universes import level_le, level_is_def_eq, level_of_int


def test_expr_equality_and_hashing():
    a = App(Const("f"), Var(0))
    b = App(Const("f"), Var(0))
    assert a == b
    assert hash(a) == hash(b)
    assert a != App(Const("g"), Var(0))


def test_sort_rendering():
    assert Sort(level_zero()).to_string() == "Prop"
    assert Sort(level_one()).to_string() == "Type"
    assert Sort(level_of_int(2)).to_string() == "Type 1"


def test_var_index_must_be_nonnegative():
    with pytest.raises(ValueError):
        Var(-1)


def test_app_spine_helpers():
    fn = Const("f")
    e = app_n(fn, [Var(2), Var(1), Var(0)])
    head, args = unfold_app(e)
    assert head == fn
    assert len(args) == 3


def test_lam_pi_to_string():
    e = Lam("x", Const("Nat"), Var(0))
    assert "fun" in e.to_string()
    p = Pi("x", Const("Nat"), Var(0))
    assert "->" in p.to_string()


def test_let_node():
    e = Let("x", Const("Nat"), Const("Nat.zero"), Var(0))
    assert e.kind() == "let"
    assert e.value == Const("Nat.zero")


def test_meta_node():
    m = Meta(7)
    assert m.to_string() == "?m7"
    assert m.has_meta()


def test_has_meta_and_loose_bvars():
    e = App(Var(0), Meta(1))
    assert e.has_meta()
    assert e.has_loose_bvars()
    closed = App(Const("f"), Const("g"))
    assert not closed.has_loose_bvars()


def test_max_var():
    e = App(Var(3), App(Var(1), Const("c")))
    assert e.max_var() == 4
    assert App(Var(0), Var(1)).max_var() == 2


def test_level_normalization_commutativity():
    u = level_param("u")
    v = level_param("v")
    assert level_max(u, v) == level_max(v, u)
    assert level_max(level_one(), u) == level_max(u, level_one())


def test_level_succ_max_distribution():
    u = level_param("u")
    assert level_of_int(1).succ() == level_of_int(2)
    assert level_max(level_of_int(1), level_of_int(2)) == level_of_int(2)
    # succ distributes over max: succ(max(a,b)) == max(succ a, succ b)
    a = level_max(level_param("u"), level_of_int(1))
    assert a.succ() == level_max(level_param("u").succ(), level_of_int(2))


def test_level_imax_rules():
    zero = level_zero()
    one = level_of_int(1)
    u = level_param("u")
    # imax l zero == zero
    assert level_imax(u, zero) == zero
    # imax l (succ m) == max l (succ m)
    assert level_imax(u, one) == level_max(u, one)


def test_level_le_decisions():
    zero = level_zero()
    one = level_of_int(1)
    two = level_of_int(2)
    u = level_param("u")
    assert level_le(zero, one)
    assert level_le(one, two)
    assert not level_le(one, zero)
    assert level_le(u, level_max(one, u))
    assert not level_le(one, u)


def test_level_is_def_eq():
    assert level_is_def_eq(level_max(level_param("u"), level_param("u")),
                           level_param("u"))
    assert not level_is_def_eq(level_param("u"), level_param("v"))


def test_substitute_levels_in_expr():
    u = level_param("u")
    e = App(Const("List", (u,)), Sort(u))
    mapping = {"u": level_one()}
    e2 = substitute_levels_in_expr(e, mapping)
    assert "1" in e2.to_string()


def test_substitute_levels_in_expr_no_mapping():
    e = Const("c")
    assert substitute_levels_in_expr(e, {}) is e


def test_binder_info_enum():
    assert BinderInfo.IMPLICIT.value == 1
    assert BinderInfo.DEFAULT.value == 0
