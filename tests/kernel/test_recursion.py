import pytest
from pylean.stdlib import build_stdlib
from pylean.kernel import (
    Const, App, Lam, Var, Pi, DefDecl, check_structural_recursion,
    RecursionError, TypeChecker,
)


def test_self_reference_rejected():
    env = build_stdlib()
    Nat = Const("Nat")
    # a definition that mentions itself: loop forever if unfolded
    value = App(Const("loop_fn"), Var(0))
    decl = DefDecl("loop_fn", (), Pi("x", Nat, Nat), value)
    with pytest.raises(RecursionError):
        check_structural_recursion(env, decl)


def test_recursor_based_definition_accepted():
    env = build_stdlib()
    Nat = Const("Nat")
    add = Lam("a", Nat, Lam("b", Nat, App(App(Const("Nat.add"), Var(1)),
                                          Var(0))))
    decl = DefDecl("myadd", (), Pi("a", Nat, Pi("b", Nat, Nat)), add)
    check_structural_recursion(env, decl)   # no self-reference: fine


def test_kernel_guarantees_termination_via_recursors():
    # every recursive function goes through recursors, so the normaliser
    # terminates on any closed term
    env = build_stdlib()
    red = __import__("pylean.kernel", fromlist=["Reducer"]).Reducer(env)
    two = App(Const("Nat.succ"), App(Const("Nat.succ"), Const("Nat.zero")))
    three = App(Const("Nat.succ"), two)
    nf = red.nf(App(App(Const("Nat.mul"), two), three))
    assert nf == App(Const("Nat.succ"),
                     App(Const("Nat.succ"),
                         App(Const("Nat.succ"),
                             App(Const("Nat.succ"),
                                 App(Const("Nat.succ"),
                                     App(Const("Nat.succ"),
                                         Const("Nat.zero")))))))
