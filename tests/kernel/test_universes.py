import pytest
from pylean.stdlib import build_stdlib
from pylean.kernel import (
    Sort, Const, App, Lam, Pi, Var, level_zero, level_one, level_param,
    declare_inductive, KernelError, TypeChecker,
)


def test_universe_formation(stdlib_env):
    tc = TypeChecker(stdlib_env)
    assert tc.infer(Sort(level_one())) == Sort(level_param("u") and
                                               __import__("pylean.kernel",
                                                          fromlist=["level_of_int"]
                                                          ).level_of_int(2))


def test_pi_type_sorts(stdlib_env):
    tc = TypeChecker(stdlib_env)
    Nat = Const("Nat")
    # Nat -> Nat : Type 0 (Sort 1)
    t = tc.infer(Pi("n", Nat, Nat))
    assert t == Sort(level_one())


def test_prop_is_impredicative(stdlib_env):
    tc = TypeChecker(stdlib_env)
    Nat = Const("Nat")
    # quantifying over data into a proposition stays a proposition
    # (impredicative Prop):  Pi n : Nat, True : Prop
    e = Pi("n", Nat, Const("True"))
    assert tc.infer(e) == Sort(level_zero())
    # quantifying over the family itself lifts to Type (predicative layer)
    e2 = Pi("P", Pi("n", Nat, Sort(level_zero())), Sort(level_zero()))
    assert tc.infer(e2) == Sort(level_one())


def test_list_polymorphism(stdlib_env):
    tc = TypeChecker(stdlib_env)
    Nat = Const("Nat")
    # List : Sort u -> Sort u -- instantiated at u := 1 for Nat
    lst = App(Const("List", (level_one(),)), Nat)
    ty = tc.infer(lst)
    assert ty == Sort(level_one())


def test_motive_level_constraint_via_recursor(stdlib_env):
    # Nat.rec eliminates into any sort; using a Type motive works
    env = build_stdlib()
    tc = TypeChecker(env)
    Nat = Const("Nat")
    motive = Lam("n", Nat, Nat)      # Nat -> Sort 1
    from pylean.kernel import app_n
    rec = app_n(Const("Nat.rec", (level_one(),)), [
        motive,
        Const("Nat.zero"),
        Lam("n", Nat, Lam("ih", Nat, App(Const("Nat.succ"), Var(0)))),
        Const("Nat.zero"),
    ])
    assert tc.infer(rec) == Nat
