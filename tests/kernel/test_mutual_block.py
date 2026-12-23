"""A mutual inductive block: declared atomically, with per-member recursors.

``declare_mutual_inductives`` declares several inductives that may refer to
each other.  The shape is the classic pair

    Even: zero : Even, succ : Odd -> Even
    Odd:  succ : Even -> Odd

and the properties pinned here are the ones that make a mutual block safe to
trust:

* it is all or nothing - a block whose second member has a bad field type, or
  a negative occurrence across the pair, leaves the environment exactly as it
  was (asserted name by name, not just by "an exception was raised");
* each member gets a recursor that computes on its constructors, asserted by
  definitional equality rather than by "it reduced".

The *mutual* elimination principle is not generated yet: a field of another
member is an ordinary argument to the recursor's case, without an induction
hypothesis, and ``test_the_other_member_gets_no_induction_hypothesis`` records
that as the remaining step (docs/ARCHITECTURE.md says the same).
"""

import pytest

from pylean.kernel import (
    App,
    Const,
    Converter,
    Environment,
    KernelError,
    Lam,
    PositiveOccurrenceError,
    Pi,
    TypeChecker,
    Var,
    app_n,
    level_one,
)
from pylean.kernel.inductives import MutualInductive, declare_mutual_inductives
from pylean.kernel.substitution import instantiate
from pylean.stdlib import build_stdlib

U = level_one()
NAT = Const("Nat")
EVEN = Const("Even")
ODD = Const("Odd")


def _pair():
    return [
        MutualInductive("Even",
                        [("Even.zero", EVEN),
                         ("Even.succ", Pi("o", ODD, EVEN))], U),
        MutualInductive("Odd",
                        [("Odd.succ", Pi("e", EVEN, ODD))], U),
    ]


@pytest.fixture()
def env() -> Environment:
    env = build_stdlib()
    declare_mutual_inductives(env, _pair())
    return env


def _even_rec(env, major, case_zero, case_succ):
    """Eliminate an Even with the motive ``fun _ => Nat``."""
    return app_n(Const("Even.rec", (level_one(),)),
                 [Lam("e", EVEN, NAT), case_zero, case_succ, major])


# ---------------------------------------------------------------------------
# the block
# ---------------------------------------------------------------------------


def test_the_block_declares_every_member_and_their_recursors(env):
    for name in ("Even", "Even.zero", "Even.succ", "Even.rec",
                 "Odd", "Odd.succ", "Odd.rec"):
        assert env.has(name), name


# ---------------------------------------------------------------------------
# the recursors compute
# ---------------------------------------------------------------------------


def test_even_recursor_computes_on_each_constructor(env):
    conv = Converter(env)
    odd = App(Const("Odd.succ"), Const("Even.zero"))
    # Even.rec ... Even.zero is the zero case ...
    assert conv.is_def_eq(_even_rec(env, Const("Even.zero"),
                                    Const("Nat.zero"), Lam("o", ODD, NAT)),
                          Const("Nat.zero"))
    # ... and Even.rec ... (Even.succ o) is the succ case applied to o.
    case_succ = Lam("o", ODD, App(Const("Nat.succ"), Const("Nat.zero")))
    assert conv.is_def_eq(_even_rec(env, App(Const("Even.succ"), odd),
                                    Const("Nat.zero"), case_succ),
                          App(case_succ, odd))
    assert conv.is_def_eq(_even_rec(env, App(Const("Even.succ"), odd),
                                    Const("Nat.zero"), case_succ),
                          App(Const("Nat.succ"), Const("Nat.zero")))


def test_odd_recursor_computes_on_its_constructor(env):
    conv = Converter(env)
    even = Const("Even.zero")
    term = app_n(Const("Odd.rec", (level_one(),)),
                 [Lam("o", ODD, NAT), Lam("e", EVEN, NAT),
                  App(Const("Odd.succ"), even)])
    assert conv.is_def_eq(term, App(Lam("e", EVEN, NAT), even))


def test_the_other_member_gets_no_induction_hypothesis(env):
    """The remaining step, recorded rather than hidden: Even.rec's succ case
    takes the Odd field and nothing about it - no induction hypothesis - so a
    function by mutual recursion over the pair cannot be defined yet."""
    ty = env.get("Even.rec").type
    # peel motive and case_zero: the next binder is case_succ
    for arg in (Lam("e", EVEN, NAT), Const("Nat.zero")):
        assert isinstance(ty, Pi), ty.to_string()
        ty = instantiate(ty.codomain, arg)
    # ty is now the binder `(case_succ : ...)`; its domain is
    # (o : Odd) -> motive (Even.succ o) - one binder for the field and no
    # second one for an induction hypothesis.
    assert isinstance(ty, Pi)
    succ_ty = ty.domain
    assert isinstance(succ_ty, Pi)
    assert succ_ty.domain == ODD
    assert not isinstance(succ_ty.codomain, Pi), succ_ty.codomain.to_string()


# ---------------------------------------------------------------------------
# atomicity
# ---------------------------------------------------------------------------


def _names(env):
    return set(env.decl_names())


def test_a_bad_second_member_installs_nothing():
    env = Environment()
    before = _names(env)
    with pytest.raises(KernelError) as exc:
        declare_mutual_inductives(env, [
            MutualInductive("Even", [("Even.zero", EVEN)], U),
            MutualInductive("Odd",
                            [("Odd.succ", Pi("e", Const("Nope"), ODD))], U),
        ])
    assert "unknown constant 'Nope'" in exc.value.message
    assert _names(env) == before


def test_a_negative_occurrence_across_the_pair_is_rejected():
    """Even's field ``(Even -> Odd)`` puts Even in a domain: rejected, and
    nothing installed - the first member is already in the environment when
    the check runs, so this is the rollback path."""
    env = Environment()
    before = _names(env)
    with pytest.raises(PositiveOccurrenceError) as exc:
        declare_mutual_inductives(env, [
            MutualInductive("Even",
                            [("Even.zero", EVEN),
                             ("Even.succ", Pi("f", Pi("x", EVEN, ODD),
                                              EVEN))], U),
            MutualInductive("Odd", [("Odd.succ", Pi("e", EVEN, ODD))], U),
        ])
    assert "not strictly positive" in exc.value.message
    assert _names(env) == before


def test_a_duplicate_member_is_rejected():
    env = Environment()
    with pytest.raises(KernelError) as exc:
        declare_mutual_inductives(env, [
            MutualInductive("Even", [("Even.zero", EVEN)], U),
            MutualInductive("Even", [("Even.one", EVEN)], U),
        ])
    assert "duplicate inductive declaration: Even" in exc.value.message
    assert _names(env) == set()
