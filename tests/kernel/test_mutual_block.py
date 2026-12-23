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

The *mutual* elimination principle is generated for a block whose members
share one parameter telescope and have no indices: ``Even.rec`` carries a
motive for both members, an induction hypothesis for an ``Odd`` field (typed
by the ``Odd`` motive), and a case for every constructor of the block.
``to_nat`` by mutual recursion over the pair then reduces
``Even.succ (Odd.succ Even.zero)`` to ``2``, and the parameterised ``Box``/
``Box2`` pair does the same with ``A`` abstracted once - both asserted by
definitional equality. An *indexed* mutual block is refused with a message
saying why. A block that cannot get the principle is refused rather than
declared with per-member recursors.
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
    Sort,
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


def _to_nat_recursors(env):
    """The motives and cases of `to_nat` over the pair: each constructor adds 1."""
    me = Lam("e", EVEN, NAT)
    mo = Lam("o", ODD, NAT)
    case_zero = Const("Nat.zero")
    case_even = Lam("o", ODD, Lam("ih", NAT, App(Const("Nat.succ"), Var(0))))
    case_odd = Lam("e", EVEN, Lam("ih", NAT, App(Const("Nat.succ"), Var(0))))
    return (me, mo, case_zero, case_even, case_odd)


def _eliminate(env, member, major, cases=None):
    """Eliminate `major` with the `to_nat` motives and cases."""
    me, mo, case_zero, case_even, case_odd = cases or _to_nat_recursors(env)
    rec = Const(member + ".rec", (level_one(),))
    return app_n(rec, [me, mo, case_zero, case_even, case_odd, major])


# ---------------------------------------------------------------------------
# the mutual elimination principle
# ---------------------------------------------------------------------------


def test_the_even_recursor_carries_a_motive_for_both_members(env):
    text = env.get("Even.rec").type.to_string()
    assert "(motive_Even : (__t : Even) -> Sort u)" in text
    assert "(motive_Odd : (__t : Odd) -> Sort u)" in text


def test_an_odd_field_gets_an_induction_hypothesis(env):
    """The difference from the per-member recursor: Even.succ's Odd field is
    typed by the Odd motive in the IH."""
    text = env.get("Even.rec").type.to_string()
    assert "(case_Even_succ : (o : Odd) -> (ih_o : (motive_Odd o)) -> (motive_Even (Even.succ o)))" in text
    # ... and the other direction, on Odd's recursor.
    odd_text = env.get("Odd.rec").type.to_string()
    assert "(ih_e : (motive_Even e))" in odd_text


def test_to_nat_reduces_a_nested_even_succ_to_two(env):
    """`to_nat (Even.succ (Odd.succ Even.zero))` is 2, by definitional equality:
    the IH of the Odd field is the recursive result on it."""
    expr = App(Const("Even.succ"), App(Const("Odd.succ"), Const("Even.zero")))
    term = _eliminate(env, "Even", expr)
    assert TypeChecker(env).infer(term) == NAT
    conv = Converter(env)
    one = App(Const("Nat.succ"), Const("Nat.zero"))
    two = App(Const("Nat.succ"), one)
    assert conv.is_def_eq(term, two)
    assert not conv.is_def_eq(term, one)
    assert not conv.is_def_eq(term, Const("Nat.zero"))


def test_to_nat_reduces_on_each_base_case(env):
    conv = Converter(env)
    assert conv.is_def_eq(_eliminate(env, "Even", Const("Even.zero")),
                          Const("Nat.zero"))
    assert conv.is_def_eq(_eliminate(env, "Odd",
                                     App(Const("Odd.succ"), Const("Even.zero"))),
                          App(Const("Nat.succ"), Const("Nat.zero")))


def test_a_half_style_definition_type_checks(env):
    """A `half` motive over the pair: `Even` is the one that halves exactly."""
    # motive_Even e := Nat, motive_Odd o := Nat; each constructor adds one to
    # the count of its field, so this is the same shape as to_nat - what the
    # test pins is that a two-motive elimination is accepted by the kernel.
    me = Lam("e", EVEN, NAT)
    mo = Lam("o", ODD, NAT)
    case_zero = Const("Nat.zero")
    case_even = Lam("o", ODD, Lam("ih", NAT, App(Const("Nat.succ"), Var(0))))
    case_odd = Lam("e", EVEN, Lam("ih", NAT, App(Const("Nat.succ"), Var(0))))
    rec = Const("Even.rec", (level_one(),))
    term = app_n(rec, [me, mo, case_zero, case_even, case_odd,
                       App(Const("Even.succ"),
                           App(Const("Odd.succ"), Const("Even.zero")))])
    assert Converter(env).is_def_eq(term, App(Const("Nat.succ"),
                                             App(Const("Nat.succ"),
                                                 Const("Nat.zero"))))
    assert TypeChecker(env).infer(term) == NAT


# ---------------------------------------------------------------------------
# a parameterised block
# ---------------------------------------------------------------------------


def _box(n):
    return App(Const("Box"), n)


def _box2(n):
    return App(Const("Box2"), n)


@pytest.fixture()
def box_env() -> Environment:
    """`Box A` / `Box2 A`: one shared parameter, cross fields both ways."""
    env = build_stdlib()
    declare_mutual_inductives(env, [
        MutualInductive("Box", [
            ("Box.mk", Pi("A", Sort(U), Pi("a", Var(0), _box(Var(1))))),
            ("Box.other", Pi("A", Sort(U),
                             Pi("b", _box2(Var(0)), _box(Var(1))))),
        ], U, params=[("A", Sort(U))]),
        MutualInductive("Box2", [
            ("Box2.mk2", Pi("A", Sort(U),
                            Pi("b", _box(Var(0)), _box2(Var(1))))),
        ], U, params=[("A", Sort(U))]),
    ])
    return env


def _box_cases():
    """Motive and cases for `to_nat` over the pair: every constructor adds 1,
    `Box.mk` counts the payload."""
    mb = Lam("b", _box(NAT), NAT)
    mb2 = Lam("b", _box2(NAT), NAT)
    case_mk = Lam("a", NAT, Var(0))
    case_other = Lam("b", _box2(NAT),
                     Lam("ih", NAT, App(Const("Nat.succ"), Var(0))))
    case_mk2 = Lam("b", _box(NAT),
                   Lam("ih", NAT, App(Const("Nat.succ"), Var(0))))
    return mb, mb2, case_mk, case_other, case_mk2


def test_the_parameterised_recursor_abstracts_the_shared_parameter(box_env):
    text = box_env.get("Box.rec").type.to_string()
    assert text.startswith("(A : Type) -> (motive_Box : (__t : (Box A)) -> Sort u)")
    assert "(ih_b : (motive_Box2 b))" in text
    assert "(ih_b : (motive_Box b))" in text


def test_to_nat_over_the_parameterised_pair_reduces(box_env):
    """`Box.other (Box2.mk2 (Box.mk 0))` counts to 2 through the cross IHs."""
    tc = TypeChecker(box_env)
    conv = Converter(box_env)
    mb, mb2, case_mk, case_other, case_mk2 = _box_cases()
    term = app_n(Const("Box.rec", (level_one(),)),
                 [NAT, mb, mb2, case_mk, case_other, case_mk2,
                  App(App(Const("Box.other"), NAT),
                      App(App(Const("Box2.mk2"), NAT),
                          App(App(Const("Box.mk"), NAT), Const("Nat.zero"))))])
    assert tc.infer(term) == NAT
    one = App(Const("Nat.succ"), Const("Nat.zero"))
    two = App(Const("Nat.succ"), one)
    assert conv.is_def_eq(term, two)
    assert not conv.is_def_eq(term, one)

    # ... and eliminating on the second member uses the same motives and cases.
    mb, mb2, case_mk, case_other, case_mk2 = _box_cases()
    term2 = app_n(Const("Box2.rec", (level_one(),)),
                  [NAT, mb, mb2, case_mk, case_other, case_mk2,
                   App(App(Const("Box2.mk2"), NAT),
                       App(App(Const("Box.mk"), NAT), Const("Nat.zero")))])
    assert conv.is_def_eq(term2, one)


def test_an_indexed_mutual_block_is_refused():
    """Indices are not remapped across members, so the block is refused by name
    rather than declared without the mutual principle."""
    env = build_stdlib()
    before = set(env.decl_names())
    with pytest.raises(KernelError) as exc:
        declare_mutual_inductors_indexed(env)
    assert "mutual elimination principle" in exc.value.message
    assert set(env.decl_names()) == before


def declare_mutual_inductors_indexed(env):
    return declare_mutual_inductives(env, [
        MutualInductive("IdxA", [("IdxA.mk", Const("IdxA"))], U,
                        indices=[("n", Const("Nat"))]),
        MutualInductive("IdxB", [("IdxB.mk", Const("IdxB"))], U,
                        indices=[("n", Const("Nat"))]),
    ])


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
