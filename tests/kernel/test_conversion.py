import pytest
from pylean.stdlib import build_stdlib
from pylean.kernel import (
    Const, App, Var, Lam, Converter, TypeChecker, level_one,
)


def test_beta_equivalence():
    env = build_stdlib()
    conv = Converter(env)
    fn = Lam("x", Const("Nat"), App(Const("Nat.succ"), Var(0)))
    e1 = App(fn, Const("Nat.zero"))
    e2 = App(Const("Nat.succ"), Const("Nat.zero"))
    assert conv.is_def_eq(e1, e2)


def test_delta_equivalence():
    env = build_stdlib()
    conv = Converter(env)
    two = App(Const("Nat.succ"), App(Const("Nat.succ"), Const("Nat.zero")))
    three = App(Const("Nat.succ"), two)
    assert conv.is_def_eq(App(App(Const("Nat.add"), two), three),
                          App(App(Const("Nat.add"), three), two))


def test_not_def_eq_different_terms():
    env = build_stdlib()
    conv = Converter(env)
    two = App(Const("Nat.succ"), App(Const("Nat.succ"), Const("Nat.zero")))
    three = App(Const("Nat.succ"), two)
    assert not conv.is_def_eq(two, three)


def test_eta_equivalence():
    env = build_stdlib()
    conv = Converter(env)
    Nat = Const("Nat")
    f = Const("Nat.succ")
    assert conv.is_def_eq(f, Lam("x", Nat, App(f, Var(0))))


def test_variables_must_match():
    env = build_stdlib()
    conv = Converter(env)
    assert conv.is_def_eq(Var(0), Var(0))
    assert not conv.is_def_eq(Var(0), Var(1))


def test_via_typechecker(stdlib_env):
    tc = TypeChecker(stdlib_env)
    assert tc.is_def_eq(App(App(Const("Nat.add"), Const("Nat.zero")),
                            Const("Nat.zero")),
                        Const("Nat.zero"))
