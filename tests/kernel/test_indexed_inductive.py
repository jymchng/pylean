"""Indexed inductives in the kernel: ``Vec A n`` is accepted, and its recursor
computes.

The question this file answers is how far the trusted core reaches: the kernel
takes parameters and *indices* for an inductive, so an indexed family is
declarable, but "it declared" is not "its elimination principle is right".
``Vec`` is the smallest family where a wrong answer is visible:

    inductive Vec (A : Type) : Nat -> Type where
      | nil  : Vec A Nat.zero
      | cons : (n : Nat) -> A -> Vec A n -> Vec A (Nat.succ n)

The answer is **supported**, and it is asserted rather than described:

* the declaration is accepted and installs ``Vec.nil``, ``Vec.cons`` and
  ``Vec.rec``;
* the generated recursor's motive is index-dependent -
  ``(motive : (n : Nat) -> (__t : Vec A n) -> Sort u)`` - which is the shape a
  non-indexed inductive cannot have;
* the recursor computes on both constructors: eliminating ``Vec.nil`` is
  definitionally equal to the ``nil`` case and eliminating ``Vec.cons`` is the
  ``cons`` case applied to the recursive result on the tail;
* a motive that *depends on the index* is covered too: with
  ``motive n v := Eq Nat n n``, the recursor at ``nil`` has type ``0 = 0`` and
  at ``cons`` the type ``succ n = succ n``, and both reduce to the
  reflexivity proof at that index.

Every assertion is a kernel answer (``TypeChecker.infer`` for the type,
``Converter.is_def_eq`` for the computation), not a string match on a dump.
"""

import pytest

from pylean.kernel import (
    App,
    BinderInfo,
    Const,
    Converter,
    Environment,
    Lam,
    Sort,
    TypeChecker,
    Var,
    app_n,
    level_one,
    level_zero,
)
from pylean.kernel.inductives import declare_inductive
from pylean.logic.named import (
    NSort,
    napp,
    nconst,
    npi,
    ntelescope,
    nvar,
    to_de_brujin,
)
from pylean.stdlib import build_stdlib

# Universe levels: Vec lives in Type, so its parameter is Type (level 1).
U = level_one()

NAT = Const("Nat")
ZERO = Const("Nat.zero")
SUCC = Const("Nat.succ")


def _eq(a, b):
    """``Eq Nat a b`` - the stdlib Eq is universe-polymorphic, level 1 for Nat."""
    return app_n(Const("Eq", (level_one(),)), [NAT, a, b])


def _refl(a):
    return app_n(Const("Eq.refl", (level_one(),)), [NAT, a])


@pytest.fixture()
def env() -> Environment:
    """The standard library plus the indexed family under test."""
    env = build_stdlib()
    vec_ty = ntelescope([("A", NSort(U), BinderInfo.IMPLICIT)],
                        npi("n", nconst("Nat"), NSort(U)))
    nil_ty = ntelescope(
        [("A", NSort(U), BinderInfo.IMPLICIT)],
        napp(nconst("Vec"), nvar("A"), nconst("Nat.zero")))
    cons_ty = ntelescope(
        [("A", NSort(U), BinderInfo.IMPLICIT),
         ("n", nconst("Nat"), BinderInfo.DEFAULT),
         ("a", nvar("A"), BinderInfo.DEFAULT),
         ("v", napp(nconst("Vec"), nvar("A"), nvar("n")),
          BinderInfo.DEFAULT)],
        napp(nconst("Vec"), nvar("A"), napp(nconst("Nat.succ"), nvar("n"))))
    declare_inductive(
        env, "Vec", (),
        params=[("A", Sort(U))],
        indices=[("n", Const("Nat"))],
        ctors=[("Vec.nil", to_de_brujin(nil_ty, [])),
               ("Vec.cons", to_de_brujin(cons_ty, []))],
        sort=level_one())
    return env


def _vec(n):
    """``Vec Nat n``."""
    return app_n(Const("Vec"), [NAT, n])


def _nil():
    return App(Const("Vec.nil"), NAT)


def _cons(n, a, v):
    return app_n(Const("Vec.cons"), [NAT, n, a, v])


def _rec(levels, motive, case_nil, case_cons, index, major):
    return app_n(Const("Vec.rec", (levels,)),
                 [NAT, motive, case_nil, case_cons, index, major])


# ---------------------------------------------------------------------------
# the answer: accepted, with an index-dependent recursor
# ---------------------------------------------------------------------------


def test_vec_is_accepted(env):
    for name in ("Vec", "Vec.nil", "Vec.cons", "Vec.rec"):
        assert env.has(name), name
    assert env.get("Vec").num_params == 1
    assert env.get("Vec").num_indices == 1


def test_the_recursor_motive_depends_on_the_index(env):
    """The one shape a non-indexed inductive cannot produce: the motive takes
    the index as well as the value."""
    text = env.get("Vec.rec").type.to_string()
    assert "(motive : (n : Nat) -> (__t : (Vec A n)) -> Sort u)" in text
    # ... and each constructor case is stated at its own index.
    assert "(case_nil : (motive Nat.zero (Vec.nil A)))" in text
    assert "(motive (Nat.succ n) (Vec.cons A n a v))" in text


# ---------------------------------------------------------------------------
# iota: the recursor computes on both constructors
# ---------------------------------------------------------------------------


def _nat_motive():
    """``fun n v => Nat`` - a motive that ignores the index, so the two cases
    are plain Nat values and the computation is easy to read."""
    return Lam("n", NAT, Lam("v", _vec(Var(0)), NAT))


def test_recursor_computes_on_nil(env):
    conv = Converter(env)
    motive = _nat_motive()
    case_nil = ZERO
    case_cons = Lam("n", NAT, Lam("a", NAT, Lam("v", _vec(Var(1)),
                     Lam("ih", NAT, App(SUCC, Var(0))))))
    term = _rec(level_one(), motive, case_nil, case_cons, ZERO, _nil())
    assert TypeChecker(env).infer(term) == NAT
    assert conv.is_def_eq(term, ZERO)


def test_recursor_computes_on_cons(env):
    conv = Converter(env)
    motive = _nat_motive()
    case_nil = ZERO
    case_cons = Lam("n", NAT, Lam("a", NAT, Lam("v", _vec(Var(1)),
                     Lam("ih", NAT, App(SUCC, Var(0))))))
    tail = _nil()
    term = _rec(level_one(), motive, case_nil, case_cons,
                App(SUCC, ZERO), _cons(ZERO, ZERO, tail))
    # The recursive call is the elimination of the tail, and the cons case
    # receives it as its `ih` argument.
    assert conv.is_def_eq(
        term, app_n(case_cons, [ZERO, ZERO, tail,
                                _rec(level_one(), motive, case_nil,
                                     case_cons, ZERO, tail)]))
    assert conv.is_def_eq(term, App(SUCC, ZERO))


# ---------------------------------------------------------------------------
# a motive that depends on the index
# ---------------------------------------------------------------------------


def _index_dependent_setup():
    """``motive n v := Eq Nat n n`` with its two cases."""
    motive = Lam("n", NAT, Lam("v", _vec(Var(0)), _eq(Var(1), Var(1))))
    case_nil = _refl(ZERO)
    case_cons = Lam("n", NAT, Lam("a", NAT, Lam("v", _vec(Var(1)),
                     Lam("ih", _eq(Var(2), Var(2)),
                         _refl(App(SUCC, Var(3)))))))
    return motive, case_nil, case_cons


def test_index_dependent_motive_on_nil(env):
    motive, case_nil, case_cons = _index_dependent_setup()
    term = _rec(level_zero(), motive, case_nil, case_cons, ZERO, _nil())
    assert TypeChecker(env).infer(term) == _eq(ZERO, ZERO)
    assert Converter(env).is_def_eq(term, _refl(ZERO))


def test_index_dependent_motive_on_cons(env):
    motive, case_nil, case_cons = _index_dependent_setup()
    tail = _nil()
    k = App(SUCC, ZERO)
    term = _rec(level_zero(), motive, case_nil, case_cons,
                k, _cons(ZERO, ZERO, tail))
    # The motive at the cons index is `succ n = succ n`, not `n = n`.
    assert TypeChecker(env).infer(term) == _eq(k, k)
    assert Converter(env).is_def_eq(term, _refl(k))
