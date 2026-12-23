"""Mutually recursive inductives in the kernel: the single-inductive boundary.

The question is the one after indexed families (``test_indexed_inductive.py``):
can a pair be declared together, each with a constructor taking the other?
The *block* API that does declare them is ``declare_mutual_inductives``
(``test_mutual_block.py``); this file measures what the ordinary single
``declare_inductive`` does with the same source, which is the boundary the
block was built around.

    Even: zero : Even, succ : Odd -> Even
    Odd:  succ : Even -> Odd

For the single-inductive API the answer is **no**, and it is measured rather
than described: ``declare_inductive`` validates and installs one inductive at a
time against the environment as it stands, so the second name of a mutual pair
does not exist when the first one's constructors are checked. Whichever order
is tried, the kernel reports ``unknown constant '<the other>'`` (kind
``unknown-constant``) and installs nothing. A mutual block needs the API in
``test_mutual_block.py``, which installs every header before validating any of
them.

The boundary is pinned in both directions so the answer is "single-inductive"
and not "cannot refer to another inductive at all": a constructor may have a
field of an inductive that was declared *earlier* (``Odd`` first, then
``Even.succ : Odd -> Even``), and its recursor computes.
"""

import pytest

from pylean.kernel import (
    App,
    Const,
    Converter,
    Environment,
    KernelError,
    Lam,
    Pi,
    Sort,
    TypeChecker,
    Var,
    app_n,
    level_one,
    level_zero,
)
from pylean.kernel.inductives import declare_inductive
from pylean.stdlib import build_stdlib

U = level_one()
NAT = Const("Nat")


def _declare(env, name, ctors):
    return declare_inductive(env, name, (), [], [], ctors, U)


def test_a_mutual_pair_is_rejected_in_either_order():
    """Even needs Odd and Odd needs Even; one of them is always missing."""
    for first, second in (("Even", "Odd"), ("Odd", "Even")):
        env = Environment()
        field = Pi("x", Const(second), Const(first))
        with pytest.raises(KernelError) as exc:
            _declare(env, first,
                     [(first + ".base", Const(first)),
                      (first + ".step", field)])
        err = exc.value
        assert err.kind == "unknown-constant"
        assert "unknown constant '%s'" % second in err.message
        # Fail closed: the rejected declaration leaves nothing behind, so no
        # half-declared member of a mutual block can be used.
        assert not env.has(first)
        assert not env.has(first + ".base")
        assert not env.has(first + ".rec")
        assert not env.has(second)


def test_a_constructor_may_refer_to_an_earlier_inductive():
    """The boundary: a *backward* reference is an ordinary field, not a mutual
    one - which is why order decides, and why a mutual pair is inexpressible."""
    env = build_stdlib()
    _declare(env, "Odd", [("Odd.mk", Const("Odd"))])
    _declare(env, "Even",
             [("Even.zero", Const("Even")),
              ("Even.succ", Pi("o", Const("Odd"), Const("Even")))])
    assert env.has("Even.succ")
    assert env.has("Even.rec")


def test_the_recursor_of_the_backward_reference_computes():
    """Even.rec selects the case for the constructor and passes the field.

    The motive is `fun e => Nat`, so the answer is a Nat: 0 for `zero` and
    `succ 0` for `succ` whatever the Odd field is.
    """
    env = build_stdlib()
    _declare(env, "Odd", [("Odd.mk", Const("Odd"))])
    _declare(env, "Even",
             [("Even.zero", Const("Even")),
              ("Even.succ", Pi("o", Const("Odd"), Const("Even")))])
    motive = Lam("e", Const("Even"), NAT)
    case_zero = Const("Nat.zero")
    case_succ = Lam("o", Const("Odd"), App(Const("Nat.succ"), Const("Nat.zero")))
    rec = Const("Even.rec", (level_one(),))

    def eliminate(major):
        return app_n(rec, [motive, case_zero, case_succ, major])

    conv = Converter(env)
    odd = Const("Odd.mk")
    assert TypeChecker(env).infer(eliminate(Const("Even.zero"))) == NAT
    # The `succ` case is selected, and the field is handed to it.
    assert conv.is_def_eq(eliminate(App(Const("Even.succ"), odd)),
                          App(case_succ, odd))
    assert conv.is_def_eq(eliminate(App(Const("Even.succ"), odd)),
                          App(Const("Nat.succ"), Const("Nat.zero")))
    assert not conv.is_def_eq(eliminate(App(Const("Even.succ"), odd)),
                              Const("Nat.zero"))
