"""``Nat.strong_rec``: the well-founded recursor derived from ``Nat.rec``.

The kernel only has structural recursors.  ``Nat.strong_rec`` is built in
``pylean.stdlib.primes`` from ``Nat.rec`` plus a decision-carrying
``Sumbool``; these tests check its type, its computation rule by
definitional equality, and that ill-typed uses are rejected.
"""

import pytest

from pylean.kernel import (
    App,
    Const,
    Converter,
    KernelError,
    Lam,
    Pi,
    TypeChecker,
    Var,
    app_n,
    level_one,
)

Nat = Const("Nat")
U1 = level_one()


def _num(n):
    term = Const("Nat.zero")
    for _ in range(n):
        term = App(Const("Nat.succ"), term)
    return term


def _lt(a, b):
    return App(App(Const("Lt"), a), b)


def _eq(a, b):
    return app_n(Const("Eq", (U1,)), [Nat, a, b])


def _motive():
    return Lam("_n", Nat, Nat)


def _step_ty():
    return Pi("m", Nat, Pi("_h", _lt(Var(0), Var(1)), Nat))


def _step():
    # step n ih := n
    return Lam("n", Nat, Lam("ih", _step_ty(), Var(1)))


def _strong_rec(n):
    return app_n(Const("Nat.strong_rec", (U1,)),
                 [_motive(), _step(), _num(n)])


def test_strong_rec_applies_and_has_the_expected_result_type(stdlib_env):
    tc = TypeChecker(stdlib_env)
    conv = Converter(stdlib_env)
    assert conv.is_def_eq(tc.infer(_strong_rec(3)), Nat)
    assert conv.is_def_eq(tc.infer(_strong_rec(0)), Nat)


def test_strong_rec_reduces_on_a_concrete_number(stdlib_env):
    """strong_rec 3 reduces to step 3 with the hypothesis restricted to < 3."""
    tc = TypeChecker(stdlib_env)
    aux = Const("Nat.strong_rec_aux", (U1,))
    restricted = Lam(
        "j", Nat,
        Lam("hj", _lt(Var(1), _num(3)),
            app_n(aux, [_motive(), _step(), _num(2), Var(1),
                        app_n(Const("le_succ_succ"),
                              [Var(1), _num(2), Var(0)])])))
    rhs = App(App(_step(), _num(3)), restricted)
    # 3 : strong_rec 3 = rhs, checked by conversion
    tc.check(app_n(Const("Eq.refl", (U1,)), [Nat, _num(3)]),
             _eq(_strong_rec(3), rhs))


def test_strong_rec_reduction_is_computed_by_the_kernel(stdlib_env):
    conv = Converter(stdlib_env, budget=1_000_000)
    assert conv.is_def_eq(_strong_rec(3), _num(3))


def test_strong_rec_rejects_a_non_sort_motive(stdlib_env):
    tc = TypeChecker(stdlib_env)
    bad = app_n(Const("Nat.strong_rec", (U1,)),
                [Lam("_n", Nat, Var(0)), _step(), _num(3)])
    with pytest.raises(KernelError):
        tc.infer(bad)


def test_strong_rec_rejects_a_bad_step(stdlib_env):
    tc = TypeChecker(stdlib_env)
    # the hypothesis function is a function, not a Nat
    bad_step = Lam("n", Nat, Lam("ih", _step_ty(), Var(0)))
    bad = app_n(Const("Nat.strong_rec", (U1,)),
                [_motive(), bad_step, _num(3)])
    with pytest.raises(KernelError):
        tc.infer(bad)
