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
share one parameter telescope and one universe-level tuple, indexed members
included: ``Even.rec`` carries a motive for both members, each motive
abstracting its member's own indices, an induction hypothesis for an ``Odd``
field (typed by the ``Odd`` motive at the field's index), and a case for every
constructor of the block. ``to_nat`` by mutual recursion over the pair then
reduces ``Even.succ (Odd.succ Even.zero)`` to ``2``, and the parameterised
``Box``/``Box2`` pair does the same with ``A`` abstracted once - both asserted
by definitional equality. The indexed pair ``Even : Nat -> Type`` /
``Odd : Nat -> Type`` is declared too: its recursor's motive takes the index,
a cross-member IH is at the field's index (``motive_Odd n o``), and a motive
that depends on the index is eliminated at the constructor's result index.
A block whose members disagree on universe levels is still refused, with a
message saying why. A block that cannot get the principle is refused rather
than declared with per-member recursors.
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
    level_zero,
)
from pylean.kernel.inductives import MutualInductive, declare_mutual_inductives
from pylean.kernel.substitution import instantiate
from pylean.stdlib import build_stdlib

U = level_one()
NAT = Const("Nat")
ZERO = Const("Nat.zero")
SUCC = Const("Nat.succ")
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


# ---------------------------------------------------------------------------
# an indexed block
# ---------------------------------------------------------------------------


def _idx_even(n):
    return App(Const("Even"), n)


def _idx_odd(n):
    return App(Const("Odd"), n)


def _indexed_pair():
    return [
        MutualInductive(
            "Even",
            [("Even.zero", _idx_even(ZERO)),
             ("Even.succ", Pi("n", NAT,
                              Pi("o", _idx_odd(Var(0)),
                                 _idx_even(App(SUCC, Var(1))))))],
            U, indices=[("n", NAT)]),
        MutualInductive(
            "Odd",
            [("Odd.succ", Pi("n", NAT,
                             Pi("e", _idx_even(Var(0)),
                                _idx_odd(App(SUCC, Var(1))))))],
            U, indices=[("n", NAT)]),
    ]


@pytest.fixture()
def indexed_env() -> Environment:
    env = build_stdlib()
    declare_mutual_inductives(env, _indexed_pair())
    return env


def test_an_indexed_mutual_block_gets_the_block_wide_principle(indexed_env):
    """Each motive abstracts its member's index and a cross-member IH is at
    the field's index, not at the constructor's result index."""
    text = indexed_env.get("Even.rec").type.to_string()
    assert "(motive_Even : (n : Nat) -> (__t : (Even n)) -> Sort u)" in text
    assert "(motive_Odd : (n : Nat) -> (__t : (Odd n)) -> Sort u)" in text
    assert "(ih_o : (motive_Odd n o))" in text
    assert "(motive_Even (Nat.succ n) (Even.succ n o))" in text
    assert "(ih_e : (motive_Even n e))" in text
    assert "(motive_Odd (Nat.succ n) (Odd.succ n e))" in text


def _indexed_e2():
    """``Even.succ 1 (Odd.succ 0 Even.zero) : Even 2``."""
    e0 = Const("Even.zero")
    o1 = app_n(Const("Odd.succ"), [ZERO, e0])
    return app_n(Const("Even.succ"), [App(SUCC, ZERO), o1])


def test_an_indexed_mutual_elimination_reduces(indexed_env):
    """`to_nat` over the indexed pair: the cross-member IH is a real recursive
    call at the field's index, so it reduces to a numeral."""
    me = Lam("n", NAT, Lam("e", _idx_even(Var(0)), NAT))
    mo = Lam("n", NAT, Lam("o", _idx_odd(Var(0)), NAT))
    cz = ZERO
    ces = Lam("n", NAT, Lam("o", _idx_odd(Var(0)),
                           Lam("ih", NAT, App(SUCC, Var(0)))))
    cos = Lam("n", NAT, Lam("e", _idx_even(Var(0)),
                           Lam("ih", NAT, App(SUCC, Var(0)))))
    term = app_n(Const("Even.rec", (U,)),
                 [me, mo, cz, ces, cos,
                  App(SUCC, App(SUCC, ZERO)), _indexed_e2()])
    assert TypeChecker(indexed_env).infer(term) == NAT
    one = App(SUCC, ZERO)
    two = App(SUCC, one)
    assert Converter(indexed_env).is_def_eq(term, two)
    assert not Converter(indexed_env).is_def_eq(term, one)
    # the reduced term is still well-typed (a wrong recursive index would
    # leave an ill-typed recursive call behind)
    from pylean.kernel.reduction import Reducer
    assert TypeChecker(indexed_env).infer(
        Reducer(indexed_env).nf(term)) == NAT


def _param_indexed_pair():
    """Members indexed by their shared parameter: ``P A : A -> Type`` and
    ``Q A : A -> Type`` with fields crossing both ways.  The index telescope of
    the second motive mentions the parameter, so it must be lifted over the
    first motive."""
    def p(a, b):
        return app_n(Const("P"), [a, b])

    def q(a, b):
        return app_n(Const("Q"), [a, b])

    return [
        MutualInductive("P", [
            ("P.mk", Pi("A", Sort(U), Pi("a", Var(0), p(Var(1), Var(0))))),
            ("P.other", Pi("A", Sort(U),
                           Pi("a", Var(0),
                              Pi("q", q(Var(1), Var(0)),
                                 p(Var(2), Var(1)))))),
        ], U, params=[("A", Sort(U))], indices=[("a", Var(0))]),
        MutualInductive("Q", [
            ("Q.mk", Pi("A", Sort(U),
                        Pi("a", Var(0),
                           Pi("p", p(Var(1), Var(0)),
                              q(Var(2), Var(1)))))),
        ], U, params=[("A", Sort(U))], indices=[("a", Var(0))]),
    ]


def test_a_parameterised_index_telescope_is_lifted_over_the_motives():
    env = build_stdlib()
    declare_mutual_inductives(env, _param_indexed_pair())
    text = env.get("Q.rec").type.to_string()
    # the second motive's index has type A, the shared parameter, not the
    # first motive that sits between them
    assert "(motive_Q : (a : A) -> (__t : (Q A a)) -> Sort u)" in text
    assert "(ih_q : (motive_Q a q))" in text


def _eq(a, b):
    return app_n(Const("Eq", (U,)), [NAT, a, b])


def _refl(a):
    return app_n(Const("Eq.refl", (U,)), [NAT, a])


def _cong(n, ih):
    f = Lam("x", NAT, App(SUCC, Var(0)))
    return app_n(Const("cong"), [NAT, NAT, f, n, n, ih])


def test_the_result_index_is_remapped_in_the_case_type(indexed_env):
    """With an index-dependent motive (``fun n e => n = n``) the recursor at
    ``Even 2`` has type ``2 = 2``: the case for ``Even.succ`` is stated at
    ``motive_Even (succ n)`` and its IH at ``motive_Odd n``.  A constructor
    result index that was not remapped would make this application fail to
    type-check."""
    me = Lam("n", NAT, Lam("e", _idx_even(Var(0)), _eq(Var(1), Var(1))))
    mo = Lam("n", NAT, Lam("o", _idx_odd(Var(0)), _eq(Var(1), Var(1))))
    cz = _refl(ZERO)
    ces = Lam("n", NAT, Lam("o", _idx_odd(Var(0)),
                           Lam("ih", _eq(Var(1), Var(1)),
                               _cong(Var(2), Var(0)))))
    cos = Lam("n", NAT, Lam("e", _idx_even(Var(0)),
                           Lam("ih", _eq(Var(1), Var(1)),
                               _cong(Var(2), Var(0)))))
    term = app_n(Const("Even.rec", (level_zero(),)),
                 [me, mo, cz, ces, cos,
                  App(SUCC, App(SUCC, ZERO)), _indexed_e2()])
    two = App(SUCC, App(SUCC, ZERO))
    assert TypeChecker(indexed_env).infer(term) == _eq(two, two)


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
