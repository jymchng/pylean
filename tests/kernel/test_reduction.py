import pytest
from pylean.stdlib import build_stdlib
from pylean.kernel import (
    Const, App, Var, Lam, Reducer, ReductionError, TypeChecker, level_one,
)


def test_beta_reduction():
    env = build_stdlib()
    red = Reducer(env)
    fn = Lam("x", Const("Nat"), App(Const("Nat.succ"), Var(0)))
    e = App(fn, Const("Nat.zero"))
    assert red.whnf(e) == App(Const("Nat.succ"), Const("Nat.zero"))


def _num(n):
    r = Const("Nat.zero")
    for _ in range(n):
        r = App(Const("Nat.succ"), r)
    return r


def test_delta_unfolds_definitions():
    env = build_stdlib()
    red = Reducer(env)
    e = App(App(Const("Nat.add"), _num(2)), _num(3))
    assert red.nf(e) == _num(5)


def test_zeta_reduces_lets():
    env = build_stdlib()
    red = Reducer(env)
    from pylean.kernel import Let
    e = Let("x", Const("Nat"), Const("Nat.zero"), App(Const("Nat.succ"), Var(0)))
    assert red.whnf(e) == App(Const("Nat.succ"), Const("Nat.zero"))


def test_iota_reduces_recursors():
    env = build_stdlib()
    red = Reducer(env)
    e = App(App(Const("Nat.add"), _num(2)), _num(2))
    assert red.is_constructor_app(e) is not None


def test_stuck_reduction_returns_term():
    env = build_stdlib()
    red = Reducer(env)
    e = App(App(Const("Nat.add"), Var(0)), Const("Nat.zero"))
    w = red.whnf(e)
    assert w.kind() == "app"


def test_fuel_exhaustion_fails_closed(stdlib_env):
    red = Reducer(stdlib_env, fuel=3)
    e = App(App(Const("Nat.add"), _num(2)), _num(3))
    with pytest.raises(ReductionError):
        red.whnf(e)


def test_mul_reduces():
    env = build_stdlib()
    red = Reducer(env)
    assert red.nf(App(App(Const("Nat.mul"), _num(2)), _num(3))) == _num(6)


def test_is_lambda():
    env = build_stdlib()
    red = Reducer(env)
    assert red.is_lambda(Lam("x", Const("Nat"), Var(0)))
    assert not red.is_lambda(Const("Nat.zero"))
