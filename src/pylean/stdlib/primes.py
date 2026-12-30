"""Standard library, part 4: divisibility, primes and Euclid's theorem.

Declares the number-theoretic vocabulary on top of :mod:`pylean.stdlib.nat`
-- ``Nat.pred``, ``Lt``, ``dvd``, ``Prime``, ``fact`` -- and proves, with
explicit kernel-checked proof terms and no axioms, that there are
infinitely many primes: for every ``n`` there is a prime ``p`` with
``n < p``.

The development is constructive: every case split is decided by a proof
(``eq_dec``, ``le_total``, ``dvd_dec``), never by excluded middle.
"""

from __future__ import annotations

from pylean.kernel import (
    Environment,
    BinderInfo,
    declare_inductive,
    level_imax,
    level_param,
    level_zero,
    level_one,
)
from pylean.logic.builder import TermBuilder
from pylean.logic.named import (
    nvar, nconst, nlam, npi, nimp, napp, ntelescope, n_lambdas,
    to_de_brujin, NSort,
)

Nat = nconst("Nat")
Zero = nconst("Nat.zero")
Succ = nconst("Nat.succ")
U1 = level_one()
NProp = NSort(level_zero())

FalseC = nconst("False")
TrueC = nconst("True")


# -- term notation ------------------------------------------------------------
def _eq(a, b):
    return napp(nconst("Eq", U1), Nat, a, b)


def _rfl(a):
    return napp(nconst("Eq.refl", U1), Nat, a)


def _sym(a, b, h):
    return napp(nconst("eq_symm"), Nat, a, b, h)


def _trans(a, b, c, h1, h2):
    return napp(nconst("eq_trans"), Nat, a, b, c, h1, h2)


def _cong(f, a, b, h):
    return napp(nconst("cong"), Nat, Nat, f, a, b, h)


def _subst(P, a, b, h, ha):
    return napp(nconst("eq_subst"), Nat, a, b, P, h, ha)


def _succ(x):
    return napp(Succ, x)


def _add(x, y):
    return napp(nconst("Nat.add"), x, y)


def _sub(x, y):
    return napp(nconst("Nat.sub"), x, y)


def _mul(x, y):
    return napp(nconst("Nat.mul"), x, y)


def _le(a, b):
    return napp(nconst("Nat.le"), a, b)


def _lt(a, b):
    return napp(nconst("Lt"), a, b)


def _one():
    return _succ(Zero)


def _dvd(a, b):
    return napp(nconst("dvd"), a, b)


def _and(a, b):
    return napp(nconst("And"), a, b)


def _or(a, b):
    return napp(nconst("Or"), a, b)


def _not(a):
    return napp(nconst("Not"), a)


def _exists(pred):
    return napp(nconst("Exists", U1), Nat, pred)


def _false_elim(C, h):
    return napp(nconst("False.elim", level_zero()), C, h)


def _and_intro(a, b, ha, hb):
    return napp(nconst("And.intro"), a, b, ha, hb)


def _and_left(a, b, h):
    return napp(nconst("and_elim_left"), a, b, h)


def _and_right(a, b, h):
    return napp(nconst("and_elim_right"), a, b, h)


def _or_inl(a, b, h):
    return napp(nconst("Or.inl"), a, b, h)


def _or_inr(a, b, h):
    return napp(nconst("Or.inr"), a, b, h)


def _or_elim(a, b, c, hac, hbc, h):
    return napp(nconst("or_elim"), a, b, c, hac, hbc, h)


def _exists_intro(pred, w, h):
    return napp(nconst("Exists.intro", U1), Nat, pred, w, h)


def _exists_elim(pred, motive, minor, h,
                 e_name="__e", w_name="__w", h_name="__hw"):
    """Eliminate ``h : Exists pred`` into a proposition.

    ``motive`` is a proposition possibly mentioning ``e_name`` (the proof
    being eliminated); ``minor`` is a proof of the motive for a witness,
    possibly mentioning ``w_name`` (the witness) and ``h_name`` (its proof).
    """
    return napp(
        nconst("Exists.rec", U1), Nat, pred,
        nlam(e_name, _exists(pred), motive),
        nlam(w_name, Nat,
             nlam(h_name, napp(pred, nvar(w_name)), minor)),
        h)


def _nat_rec(motive, case_zero, case_succ, target, level=None):
    if level is None:
        level = level_zero()
    return napp(nconst("Nat.rec", level), motive, case_zero, case_succ,
                target)


def _le_rec(param, motive, case_refl, case_step, index, h):
    return napp(nconst("Nat.le.rec"), param, motive, case_refl,
                case_step, index, h)


def _nat_cases(n):
    """``Or (n = 0) (Exists j, n = succ j)``."""
    motive = nlam("k", Nat,
                  _or(_eq(nvar("k"), Zero),
                      _exists(nlam("j", Nat,
                                   _eq(nvar("k"), _succ(nvar("j")))))))
    case_zero = _or_inl(
        _eq(Zero, Zero),
        _exists(nlam("j", Nat, _eq(Zero, _succ(nvar("j"))))),
        _rfl(Zero))
    case_succ = nlam(
        "k", Nat,
        nlam("ih",
             _or(_eq(nvar("k"), Zero),
                 _exists(nlam("j", Nat,
                              _eq(nvar("k"), _succ(nvar("j")))))),
             _or_inr(
                 _eq(_succ(nvar("k")), Zero),
                 _exists(nlam("j", Nat,
                              _eq(_succ(nvar("k")), _succ(nvar("j"))))),
                 _exists_intro(
                     nlam("j", Nat,
                          _eq(_succ(nvar("k")), _succ(nvar("j")))),
                     nvar("k"), _rfl(_succ(nvar("k")))))))
    return _nat_rec(motive, case_zero, case_succ, n)


# -- Nat: predecessor, successor injectivity ----------------------------------
def _declare_nat_extra(env: Environment, b: TermBuilder) -> None:
    # succ_inj : forall n m, succ n = succ m -> n = m
    ty = npi("n", Nat, npi("m", Nat,
                          nimp(_eq(_succ(nvar("n")), _succ(nvar("m"))),
                               _eq(nvar("n"), nvar("m")))))
    val = nlam(
        "n", Nat, nlam(
            "m", Nat, nlam(
                "h", _eq(_succ(nvar("n")), _succ(nvar("m"))),
                _cong(nlam("x", Nat, napp(nconst("Nat.pred"), nvar("x"))),
                      _succ(nvar("n")), _succ(nvar("m")), nvar("h")))))
    b.add_theorem("succ_inj", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # is_zero : Nat -> Prop,  is_zero 0 = True, is_zero (succ n) = False
    is_zero_val = nlam(
        "n", Nat,
        _nat_rec(nlam("_k", Nat, NProp), TrueC,
                 nlam("k", Nat, nlam("ih", NProp, FalseC)),
                 nvar("n"), level=level_one()))
    b.add_def("Nat.is_zero", to_de_brujin(npi("n", Nat, NProp), []),
              to_de_brujin(is_zero_val, []))

    # succ_ne_zero : forall n, Not (succ n = 0)
    ty = npi("n", Nat, _not(_eq(_succ(nvar("n")), Zero)))
    motive = nlam("x", Nat,
                  nimp(napp(nconst("Nat.is_zero"), nvar("x")), FalseC))
    from_succ = nlam("f", napp(nconst("Nat.is_zero"), _succ(nvar("n"))),
                     nvar("f"))
    transported = _subst(motive, _succ(nvar("n")), Zero, nvar("h"),
                         from_succ)
    val = nlam("n", Nat,
               nlam("h", _eq(_succ(nvar("n")), Zero),
                    napp(transported, nconst("True.intro"))))
    b.add_theorem("succ_ne_zero", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # zero_ne_succ : forall n, Not (0 = succ n)
    ty = npi("n", Nat, _not(_eq(Zero, _succ(nvar("n")))))
    val = nlam("n", Nat,
               nlam("h", _eq(Zero, _succ(nvar("n"))),
                    napp(nconst("succ_ne_zero"), nvar("n"),
                         _sym(Zero, _succ(nvar("n")), nvar("h")))))
    b.add_theorem("zero_ne_succ", to_de_brujin(ty, []),
                  to_de_brujin(val, []))


# -- arithmetic: cancellation, associativity, zero products -------------------
def _declare_arith_extra(env: Environment, b: TermBuilder) -> None:
    # add_left_cancel : forall a b c, add a b = add a c -> b = c
    ty = ntelescope(
        [("a", Nat, BinderInfo.DEFAULT), ("b", Nat, BinderInfo.DEFAULT),
         ("c", Nat, BinderInfo.DEFAULT),
         ("h", _eq(_add(nvar("a"), nvar("b")), _add(nvar("a"), nvar("c"))),
          BinderInfo.DEFAULT)],
        _eq(nvar("b"), nvar("c")))
    motive = nlam(
        "a", Nat,
        npi("b", Nat,
            npi("c", Nat,
                nimp(_eq(_add(nvar("a"), nvar("b")),
                         _add(nvar("a"), nvar("c"))),
                     _eq(nvar("b"), nvar("c"))))))
    case_zero = nlam(
        "b", Nat, nlam(
            "c", Nat, nlam(
                "h", _eq(_add(Zero, nvar("b")), _add(Zero, nvar("c"))),
                nvar("h"))))
    case_succ = nlam(
        "a", Nat, nlam(
            "ih", npi("b", Nat,
                      npi("c", Nat,
                          nimp(_eq(_add(nvar("a"), nvar("b")),
                                   _add(nvar("a"), nvar("c"))),
                               _eq(nvar("b"), nvar("c"))))),
            nlam(
                "b", Nat, nlam(
                    "c", Nat, nlam(
                        "h",
                        _eq(_add(_succ(nvar("a")), nvar("b")),
                            _add(_succ(nvar("a")), nvar("c"))),
                        napp(napp(napp(nvar("ih"), nvar("b")), nvar("c")),
                             napp(nconst("succ_inj"),
                                  _add(nvar("a"), nvar("b")),
                                  _add(nvar("a"), nvar("c")),
                                  nvar("h"))))))))
    val = nlam(
        "a", Nat, nlam(
            "b", Nat, nlam(
                "c", Nat, nlam(
                    "h",
                    _eq(_add(nvar("a"), nvar("b")),
                        _add(nvar("a"), nvar("c"))),
                    napp(napp(napp(
                        _nat_rec(motive, case_zero, case_succ, nvar("a")),
                        nvar("b")), nvar("c")), nvar("h"))))))
    b.add_theorem("add_left_cancel", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # add_right_cancel : forall a b c, add a c = add b c -> a = b
    ty = ntelescope(
        [("a", Nat, BinderInfo.DEFAULT), ("b", Nat, BinderInfo.DEFAULT),
         ("c", Nat, BinderInfo.DEFAULT),
         ("h", _eq(_add(nvar("a"), nvar("c")), _add(nvar("b"), nvar("c"))),
          BinderInfo.DEFAULT)],
        _eq(nvar("a"), nvar("b")))
    # add c a = add c b, then left-cancel
    h1 = _trans(_add(nvar("c"), nvar("a")), _add(nvar("a"), nvar("c")),
                _add(nvar("c"), nvar("b")),
                _sym(_add(nvar("a"), nvar("c")),
                     _add(nvar("c"), nvar("a")),
                     napp(nconst("add_comm"), nvar("a"), nvar("c"))),
                _trans(_add(nvar("a"), nvar("c")),
                       _add(nvar("b"), nvar("c")),
                       _add(nvar("c"), nvar("b")),
                       nvar("h"),
                       napp(nconst("add_comm"), nvar("b"), nvar("c"))))
    val = nlam("a", Nat, nlam(
        "b", Nat, nlam(
            "c", Nat, nlam(
                "h", _eq(_add(nvar("a"), nvar("c")),
                         _add(nvar("b"), nvar("c"))),
                napp(napp(napp(napp(nconst("add_left_cancel"), nvar("c")),
                               nvar("a")), nvar("b")), h1)))))
    b.add_theorem("add_right_cancel", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # add_eq_zero : forall a b, add a b = 0 -> And (a = 0) (b = 0)
    ty = npi("a", Nat, npi("b", Nat,
                          nimp(_eq(_add(nvar("a"), nvar("b")), Zero),
                               _and(_eq(nvar("a"), Zero),
                                    _eq(nvar("b"), Zero)))))
    motive = nlam(
        "a", Nat,
        npi("b", Nat,
            nimp(_eq(_add(nvar("a"), nvar("b")), Zero),
                 _and(_eq(nvar("a"), Zero), _eq(nvar("b"), Zero)))))
    case_zero = nlam(
        "b", Nat, nlam(
            "h", _eq(_add(Zero, nvar("b")), Zero),
            _and_intro(_eq(Zero, Zero), _eq(nvar("b"), Zero), _rfl(Zero),
                       nvar("h"))))
    case_succ = nlam(
        "a", Nat, nlam(
            "ih", npi("b", Nat,
                      nimp(_eq(_add(nvar("a"), nvar("b")), Zero),
                           _and(_eq(nvar("a"), Zero),
                                _eq(nvar("b"), Zero)))),
            nlam(
                "b", Nat, nlam(
                    "h", _eq(_add(_succ(nvar("a")), nvar("b")), Zero),
                    _false_elim(
                        _and(_eq(_succ(nvar("a")), Zero),
                             _eq(nvar("b"), Zero)),
                        napp(nconst("succ_ne_zero"),
                             _add(nvar("a"), nvar("b")), nvar("h")))))))
    val = nlam("a", Nat, nlam(
        "b", Nat, nlam(
            "h", _eq(_add(nvar("a"), nvar("b")), Zero),
            napp(napp(
                _nat_rec(motive, case_zero, case_succ, nvar("a")),
                nvar("b")), nvar("h")))))
    b.add_theorem("add_eq_zero", to_de_brujin(ty, []),
                  to_de_brujin(val, []))


# -- order: totality, antisymmetry, strictness --------------------------------
def _declare_le_extra(env: Environment, b: TermBuilder) -> None:
    # le_succ_of_le : forall a b, a <= b -> succ a <= succ b
    ty = npi("a", Nat, npi("b", Nat,
                          nimp(_le(nvar("a"), nvar("b")),
                               _le(_succ(nvar("a")), _succ(nvar("b"))))))
    motive = nlam("m", Nat,
                  nlam("_h", _le(nvar("a"), nvar("m")),
                       _le(_succ(nvar("a")), _succ(nvar("m")))))
    case_refl = napp(nconst("Nat.le.refl"), _succ(nvar("a")))
    case_step = nlam(
        "m", Nat, nlam(
            "h", _le(nvar("a"), nvar("m")), nlam(
                "ih", _le(_succ(nvar("a")), _succ(nvar("m"))),
                napp(nconst("Nat.le.step"), _succ(nvar("a")),
                     _succ(nvar("m")), nvar("ih")))))
    val = nlam("a", Nat, nlam(
        "b", Nat, nlam(
            "h", _le(nvar("a"), nvar("b")),
            _le_rec(nvar("a"), motive, case_refl, case_step, nvar("b"),
                    nvar("h")))))
    b.add_theorem("le_succ_of_le", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # exists_add_of_le : forall a b, a <= b -> Exists k, b = a + k
    ty = npi("a", Nat, npi("b", Nat,
                          nimp(_le(nvar("a"), nvar("b")),
                               _exists(nlam("k", Nat,
                                            _eq(nvar("b"),
                                                _add(nvar("a"),
                                                     nvar("k"))))))))
    motive = nlam(
        "m", Nat,
        nlam("_h", _le(nvar("a"), nvar("m")),
             _exists(nlam("k", Nat,
                          _eq(nvar("m"), _add(nvar("a"), nvar("k")))))))
    case_refl = _exists_intro(
        nlam("k", Nat, _eq(nvar("a"), _add(nvar("a"), nvar("k")))),
        Zero,
        _sym(_add(nvar("a"), Zero), nvar("a"),
             napp(nconst("add_zero"), nvar("a"))))
    pred_m = nlam("k", Nat, _eq(nvar("m"), _add(nvar("a"), nvar("k"))))
    pred_sm = nlam("k", Nat, _eq(_succ(nvar("m")),
                                _add(nvar("a"), nvar("k"))))
    case_step = nlam(
        "m", Nat, nlam(
            "h", _le(nvar("a"), nvar("m")), nlam(
                "ih", _exists(pred_m),
                _exists_elim(
                    pred_m, _exists(pred_sm),
                    _exists_intro(
                        pred_sm, _succ(nvar("__w")),
                        _trans(
                            _succ(nvar("m")),
                            _succ(_add(nvar("a"), nvar("__w"))),
                            _add(nvar("a"), _succ(nvar("__w"))),
                            _cong(nlam("x", Nat, _succ(nvar("x"))),
                                  nvar("m"), _add(nvar("a"), nvar("__w")),
                                  nvar("__hw")),
                            _sym(_add(nvar("a"), _succ(nvar("__w"))),
                                 _succ(_add(nvar("a"), nvar("__w"))),
                                 napp(nconst("add_succ"), nvar("a"),
                                      nvar("__w"))))),
                    nvar("ih")))))
    val = nlam("a", Nat, nlam(
        "b", Nat, nlam(
            "h", _le(nvar("a"), nvar("b")),
            _le_rec(nvar("a"), motive, case_refl, case_step, nvar("b"),
                    nvar("h")))))
    b.add_theorem("exists_add_of_le", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # le_add_right : forall a b, a <= a + b
    ty = npi("a", Nat, npi("b", Nat, _le(nvar("a"),
                                        _add(nvar("a"), nvar("b")))))
    motive = nlam("k", Nat, _le(nvar("a"), _add(nvar("a"), nvar("k"))))
    case_zero = _subst(
        nlam("x", Nat, _le(nvar("a"), nvar("x"))),
        nvar("a"), _add(nvar("a"), Zero),
        _sym(_add(nvar("a"), Zero), nvar("a"),
             napp(nconst("add_zero"), nvar("a"))),
        napp(nconst("Nat.le.refl"), nvar("a")))
    case_succ = nlam(
        "k", Nat, nlam(
            "ih", _le(nvar("a"), _add(nvar("a"), nvar("k"))),
            _subst(
                nlam("x", Nat, _le(nvar("a"), nvar("x"))),
                _succ(_add(nvar("a"), nvar("k"))),
                _add(nvar("a"), _succ(nvar("k"))),
                _sym(_add(nvar("a"), _succ(nvar("k"))),
                     _succ(_add(nvar("a"), nvar("k"))),
                     napp(nconst("add_succ"), nvar("a"), nvar("k"))),
                napp(nconst("Nat.le.step"), nvar("a"),
                     _add(nvar("a"), nvar("k")), nvar("ih")))))
    val = nlam("a", Nat, nlam(
        "b", Nat, _nat_rec(motive, case_zero, case_succ, nvar("b"))))
    b.add_theorem("le_add_right", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # le_add_left : forall a b, b <= a + b
    ty = npi("a", Nat, npi("b", Nat, _le(nvar("b"),
                                        _add(nvar("a"), nvar("b")))))
    val = nlam("a", Nat, nlam(
        "b", Nat,
        _subst(nlam("x", Nat, _le(nvar("b"), nvar("x"))),
               _add(nvar("b"), nvar("a")), _add(nvar("a"), nvar("b")),
               _sym(_add(nvar("a"), nvar("b")),
                    _add(nvar("b"), nvar("a")),
                    napp(nconst("add_comm"), nvar("a"), nvar("b"))),
               napp(nconst("le_add_right"), nvar("b"), nvar("a")))))
    b.add_theorem("le_add_left", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # le_of_exists_add : forall a b, (Exists k, b = a + k) -> a <= b
    ty = npi("a", Nat, npi("b", Nat,
                          nimp(_exists(nlam("k", Nat,
                                           _eq(nvar("b"),
                                               _add(nvar("a"),
                                                    nvar("k"))))),
                               _le(nvar("a"), nvar("b")))))
    pred = nlam("k", Nat, _eq(nvar("b"), _add(nvar("a"), nvar("k"))))
    val = nlam("a", Nat, nlam(
        "b", Nat, nlam(
            "h", _exists(pred),
            _exists_elim(
                pred, _le(nvar("a"), nvar("b")),
                _subst(nlam("x", Nat, _le(nvar("a"), nvar("x"))),
                       _add(nvar("a"), nvar("__w")), nvar("b"),
                       _sym(nvar("b"), _add(nvar("a"), nvar("__w")),
                            nvar("__hw")),
                       napp(nconst("le_add_right"), nvar("a"),
                            nvar("__w"))),
                nvar("h")))))
    b.add_theorem("le_of_exists_add", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # le_zero : forall a, a <= 0 -> a = 0
    ty = npi("a", Nat, nimp(_le(nvar("a"), Zero), _eq(nvar("a"), Zero)))
    pred = nlam("k", Nat, _eq(Zero, _add(nvar("a"), nvar("k"))))
    val = nlam("a", Nat, nlam(
        "h", _le(nvar("a"), Zero),
        _exists_elim(
            pred, _eq(nvar("a"), Zero),
            _and_left(_eq(nvar("a"), Zero), _eq(nvar("__w"), Zero),
                      napp(nconst("add_eq_zero"), nvar("a"),
                           nvar("__w"),
                           _sym(Zero, _add(nvar("a"), nvar("__w")),
                                nvar("__hw")))),
            napp(nconst("exists_add_of_le"), nvar("a"), Zero, nvar("h")))))
    b.add_theorem("le_zero", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # le_succ_succ : forall a b, succ a <= succ b -> a <= b
    ty = npi("a", Nat, npi("b", Nat,
                          nimp(_le(_succ(nvar("a")), _succ(nvar("b"))),
                               _le(nvar("a"), nvar("b")))))
    pred = nlam("k", Nat,
                _eq(_succ(nvar("b")),
                    _add(_succ(nvar("a")), nvar("k"))))
    val = nlam("a", Nat, nlam(
        "b", Nat, nlam(
            "h", _le(_succ(nvar("a")), _succ(nvar("b"))),
            _exists_elim(
                pred, _le(nvar("a"), nvar("b")),
                napp(nconst("le_of_exists_add"), nvar("a"), nvar("b"),
                     _exists_intro(
                         nlam("k", Nat,
                              _eq(nvar("b"),
                                  _add(nvar("a"), nvar("k")))),
                         nvar("__w"),
                         napp(nconst("succ_inj"), nvar("b"),
                              _add(nvar("a"), nvar("__w")),
                              nvar("__hw")))),
                napp(nconst("exists_add_of_le"), _succ(nvar("a")),
                     _succ(nvar("b")), nvar("h"))))))
    b.add_theorem("le_succ_succ", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # le_antisymm : forall a b, a <= b -> b <= a -> a = b
    ty = npi("a", Nat, npi("b", Nat,
                          nimp(_le(nvar("a"), nvar("b")),
                               nimp(_le(nvar("b"), nvar("a")),
                                    _eq(nvar("a"), nvar("b"))))))
    pred_ab = nlam("k", Nat, _eq(nvar("b"), _add(nvar("a"), nvar("k"))))
    pred_ba = nlam("j", Nat, _eq(nvar("a"), _add(nvar("b"), nvar("j"))))
    step1 = _cong(nlam("x", Nat, _add(nvar("x"), nvar("j"))),
                  nvar("b"), _add(nvar("a"), nvar("k")), nvar("hk"))
    h1 = _trans(
        nvar("a"), _add(nvar("b"), nvar("j")),
        _add(nvar("a"), _add(nvar("k"), nvar("j"))),
        nvar("hj"),
        _trans(_add(nvar("b"), nvar("j")),
               _add(_add(nvar("a"), nvar("k")), nvar("j")),
               _add(nvar("a"), _add(nvar("k"), nvar("j"))),
               step1, napp(nconst("add_assoc"), nvar("a"), nvar("k"),
                           nvar("j"))))
    h2 = _trans(_add(nvar("a"), Zero),
                nvar("a"),
                _add(nvar("a"), _add(nvar("k"), nvar("j"))),
                napp(nconst("add_zero"), nvar("a")), h1)
    h3 = napp(napp(napp(napp(nconst("add_left_cancel"), nvar("a")),
                       Zero), _add(nvar("k"), nvar("j"))), h2)
    h4 = _and_left(_eq(nvar("k"), Zero), _eq(nvar("j"), Zero),
                   napp(nconst("add_eq_zero"), nvar("k"), nvar("j"),
                        _sym(Zero, _add(nvar("k"), nvar("j")), h3)))
    h5 = _trans(
        nvar("b"), _add(nvar("a"), nvar("k")), nvar("a"), nvar("hk"),
        _trans(_add(nvar("a"), nvar("k")), _add(nvar("a"), Zero),
               nvar("a"),
               _cong(nlam("x", Nat, _add(nvar("a"), nvar("x"))),
                     nvar("k"), Zero, h4),
               napp(nconst("add_zero"), nvar("a"))))
    val = nlam("a", Nat, nlam(
        "b", Nat, nlam(
            "hab", _le(nvar("a"), nvar("b")), nlam(
                "hba", _le(nvar("b"), nvar("a")),
                _exists_elim(
                    pred_ab, _eq(nvar("a"), nvar("b")),
                    _exists_elim(
                        pred_ba, _eq(nvar("a"), nvar("b")),
                        _sym(nvar("b"), nvar("a"), h5),
                        napp(nconst("exists_add_of_le"), nvar("b"),
                             nvar("a"), nvar("hba")),
                        e_name="ej", w_name="j", h_name="hj"),
                    napp(nconst("exists_add_of_le"), nvar("a"),
                         nvar("b"), nvar("hab")),
                    e_name="ek", w_name="k", h_name="hk")))))
    b.add_theorem("le_antisymm", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # le_total : forall a b, Or (a <= b) (succ b <= a)
    ty = npi("a", Nat, npi("b", Nat,
                          _or(_le(nvar("a"), nvar("b")),
                              _le(_succ(nvar("b")), nvar("a")))))
    motive_a = nlam(
        "a", Nat,
        npi("b", Nat,
            _or(_le(nvar("a"), nvar("b")),
                _le(_succ(nvar("b")), nvar("a")))))
    case_zero = nlam(
        "b", Nat,
        _or_inl(_le(Zero, nvar("b")), _le(_succ(nvar("b")), Zero),
                napp(nconst("zero_le"), nvar("b"))))
    motive_b = nlam(
        "k", Nat,
        _or(_le(_succ(nvar("a")), nvar("k")),
            _le(_succ(nvar("k")), _succ(nvar("a")))))
    case_b_zero = _or_inr(
        _le(_succ(nvar("a")), Zero), _le(_succ(Zero), _succ(nvar("a"))),
        napp(nconst("le_succ_of_le"), Zero, nvar("a"),
             napp(nconst("zero_le"), nvar("a"))))
    case_b_succ = nlam(
        "k", Nat, nlam(
            "ih_b", _or(_le(_succ(nvar("a")), nvar("k")),
                        _le(_succ(nvar("k")), _succ(nvar("a")))),
            _or_elim(
                _le(nvar("a"), nvar("k")),
                _le(_succ(nvar("k")), nvar("a")),
                _or(_le(_succ(nvar("a")), _succ(nvar("k"))),
                    _le(_succ(_succ(nvar("k"))), _succ(nvar("a")))),
                nlam("hab", _le(nvar("a"), nvar("k")),
                     _or_inl(_le(_succ(nvar("a")), _succ(nvar("k"))),
                             _le(_succ(_succ(nvar("k"))),
                                 _succ(nvar("a"))),
                             napp(nconst("le_succ_of_le"), nvar("a"),
                                  nvar("k"), nvar("hab")))),
                nlam("hba", _le(_succ(nvar("k")), nvar("a")),
                     _or_inr(_le(_succ(nvar("a")), _succ(nvar("k"))),
                             _le(_succ(_succ(nvar("k"))),
                                 _succ(nvar("a"))),
                             napp(nconst("le_succ_of_le"),
                                  _succ(nvar("k")), nvar("a"),
                                  nvar("hba")))),
                napp(nvar("ih"), nvar("k")))))
    case_succ = nlam(
        "a", Nat, nlam(
            "ih", npi("b", Nat,
                      _or(_le(nvar("a"), nvar("b")),
                          _le(_succ(nvar("b")), nvar("a")))),
            nlam("b", Nat,
                 _nat_rec(motive_b, case_b_zero, case_b_succ,
                          nvar("b")))))
    val = nlam("a", Nat, nlam(
        "b", Nat, napp(_nat_rec(motive_a, case_zero, case_succ,
                                nvar("a")), nvar("b"))))
    b.add_theorem("le_total", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # not_succ_le_self : forall n, Not (succ n <= n)
    ty = npi("n", Nat, _not(_le(_succ(nvar("n")), nvar("n"))))
    motive = nlam("n", Nat, _not(_le(_succ(nvar("n")), nvar("n"))))
    case_zero = nlam(
        "h", _le(_succ(Zero), Zero),
        napp(nconst("succ_ne_zero"), Zero,
             napp(nconst("le_zero"), _succ(Zero), nvar("h"))))
    case_succ = nlam(
        "n", Nat, nlam(
            "ih", _not(_le(_succ(nvar("n")), nvar("n"))),
            nlam("h", _le(_succ(_succ(nvar("n"))), _succ(nvar("n"))),
                 napp(nvar("ih"),
                      napp(nconst("le_succ_succ"), _succ(nvar("n")),
                           nvar("n"), nvar("h"))))))
    val = nlam("n", Nat,
               _nat_rec(motive, case_zero, case_succ, nvar("n")))
    b.add_theorem("not_succ_le_self", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # lt_of_le_ne : forall a b, a <= b -> Not (a = b) -> succ a <= b
    ty = npi("a", Nat, npi("b", Nat,
                          nimp(_le(nvar("a"), nvar("b")),
                               nimp(_not(_eq(nvar("a"), nvar("b"))),
                                    _le(_succ(nvar("a")),
                                        nvar("b"))))))
    pred = nlam("k", Nat, _eq(nvar("b"), _add(nvar("a"), nvar("k"))))
    goal_lt = _le(_succ(nvar("a")), nvar("b"))
    add_w = _add(nvar("a"), nvar("__w"))
    hab_core = _trans(
        add_w, _add(nvar("a"), Zero), nvar("a"),
        _cong(nlam("x", Nat, _add(nvar("a"), nvar("x"))),
              nvar("__w"), Zero, nvar("hw0")),
        napp(nconst("add_zero"), nvar("a")))
    hab0 = _trans(nvar("b"), add_w, nvar("a"), nvar("__hw"), hab_core)
    branch_zero = nlam(
        "hw0", _eq(nvar("__w"), Zero),
        _false_elim(goal_lt,
                    napp(nvar("hne"),
                         _sym(nvar("b"), nvar("a"), hab0))))
    pred_j = nlam("j", Nat, _eq(nvar("__w"), _succ(nvar("j"))))
    eq1 = _trans(
        nvar("b"), add_w, _add(nvar("a"), _succ(nvar("__w2"))),
        nvar("__hw"),
        _cong(nlam("x", Nat, _add(nvar("a"), nvar("x"))),
              nvar("__w"), _succ(nvar("__w2")), nvar("__hw2")))
    b_eq = _trans(
        nvar("b"), _add(nvar("a"), _succ(nvar("__w2"))),
        _add(_succ(nvar("a")), nvar("__w2")), eq1,
        napp(nconst("add_succ"), nvar("a"), nvar("__w2")))
    branch_succ = nlam(
        "hws", _exists(pred_j),
        _exists_elim(
            pred_j, goal_lt,
            napp(nconst("le_of_exists_add"), _succ(nvar("a")),
                 nvar("b"),
                 _exists_intro(
                     nlam("j", Nat,
                          _eq(nvar("b"),
                              _add(_succ(nvar("a")), nvar("j")))),
                     nvar("__w2"), b_eq)),
            nvar("hws"), w_name="__w2", h_name="__hw2"))
    val = nlam("a", Nat, nlam(
        "b", Nat, nlam(
            "h", _le(nvar("a"), nvar("b")), nlam(
                "hne", _not(_eq(nvar("a"), nvar("b"))),
                _exists_elim(
                    pred, goal_lt,
                    _or_elim(
                        _eq(nvar("__w"), Zero),
                        _exists(pred_j), goal_lt,
                        branch_zero, branch_succ,
                        _nat_cases(nvar("__w"))),
                    napp(nconst("exists_add_of_le"), nvar("a"), nvar("b"),
                         nvar("h")))))))
    b.add_theorem("lt_of_le_ne", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # le_succ_cases : forall a b, a <= succ b -> Or (a <= b) (a = succ b)
    ty = npi("a", Nat, npi("b", Nat,
                          nimp(_le(nvar("a"), _succ(nvar("b"))),
                               _or(_le(nvar("a"), nvar("b")),
                                   _eq(nvar("a"),
                                       _succ(nvar("b")))))))
    pred = nlam("k", Nat, _eq(_succ(nvar("b")), _add(nvar("a"), nvar("k"))))
    pred_j = nlam("j", Nat, _eq(nvar("__w"), _succ(nvar("j"))))
    goal = _or(_le(nvar("a"), nvar("b")),
               _eq(nvar("a"), _succ(nvar("b"))))
    a_eq_add = _sym(
        _add(nvar("a"), nvar("__w")), nvar("a"),
        _trans(_add(nvar("a"), nvar("__w")), _add(nvar("a"), Zero),
               nvar("a"),
               _cong(nlam("x", Nat, _add(nvar("a"), nvar("x"))),
                     nvar("__w"), Zero, nvar("hw0")),
               napp(nconst("add_zero"), nvar("a"))))
    branch_zero = nlam(
        "hw0", _eq(nvar("__w"), Zero),
        _or_inr(
            _le(nvar("a"), nvar("b")),
            _eq(nvar("a"), _succ(nvar("b"))),
            _trans(nvar("a"), _add(nvar("a"), nvar("__w")),
                   _succ(nvar("b")), a_eq_add,
                   _sym(_succ(nvar("b")), _add(nvar("a"), nvar("__w")),
                        nvar("__hw")))))
    eq_succ = _trans(
        _succ(nvar("b")), _add(nvar("a"), nvar("__w")),
        _succ(_add(nvar("a"), nvar("__w2"))),
        nvar("__hw"),
        _trans(_add(nvar("a"), nvar("__w")),
               _add(nvar("a"), _succ(nvar("__w2"))),
               _succ(_add(nvar("a"), nvar("__w2"))),
               _cong(nlam("x", Nat, _add(nvar("a"), nvar("x"))),
                     nvar("__w"), _succ(nvar("__w2")), nvar("__hw2")),
               napp(nconst("add_succ"), nvar("a"), nvar("__w2"))))
    b_eq = napp(nconst("succ_inj"), nvar("b"),
                _add(nvar("a"), nvar("__w2")), eq_succ)
    branch_succ = nlam(
        "hws", _exists(pred_j),
        _exists_elim(
            pred_j, goal,
            _or_inl(
                _le(nvar("a"), nvar("b")),
                _eq(nvar("a"), _succ(nvar("b"))),
                napp(nconst("le_of_exists_add"), nvar("a"), nvar("b"),
                     _exists_intro(
                         nlam("j", Nat,
                              _eq(nvar("b"), _add(nvar("a"), nvar("j")))),
                         nvar("__w2"), b_eq))),
            nvar("hws"), w_name="__w2", h_name="__hw2"))
    val = nlam("a", Nat, nlam(
        "b", Nat, nlam(
            "h", _le(nvar("a"), _succ(nvar("b"))),
            _exists_elim(
                pred, goal,
                _or_elim(
                    _eq(nvar("__w"), Zero), _exists(pred_j), goal,
                    branch_zero, branch_succ,
                    _nat_cases(nvar("__w"))),
                napp(nconst("exists_add_of_le"), nvar("a"),
                     _succ(nvar("b")), nvar("h"))))))
    b.add_theorem("le_succ_cases", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # eq_dec : forall a b, Or (a = b) (Not (a = b))
    ty = npi("a", Nat, npi("b", Nat,
                          _or(_eq(nvar("a"), nvar("b")),
                              _not(_eq(nvar("a"), nvar("b"))))))
    motive = nlam(
        "a", Nat,
        npi("b", Nat,
            _or(_eq(nvar("a"), nvar("b")),
                _not(_eq(nvar("a"), nvar("b"))))))
    case_zero = nlam(
        "b", Nat,
        _or_elim(
            _eq(nvar("b"), Zero),
            _exists(nlam("j", Nat, _eq(nvar("b"), _succ(nvar("j"))))),
            _or(_eq(Zero, nvar("b")), _not(_eq(Zero, nvar("b")))),
            nlam("hb0", _eq(nvar("b"), Zero),
                 _or_inl(_eq(Zero, nvar("b")),
                         _not(_eq(Zero, nvar("b"))),
                         _sym(nvar("b"), Zero, nvar("hb0")))),
            nlam("hbs", _exists(nlam("j", Nat,
                                     _eq(nvar("b"), _succ(nvar("j"))))),
                 _or_inr(
                     _eq(Zero, nvar("b")),
                     _not(_eq(Zero, nvar("b"))),
                     _exists_elim(
                         nlam("j", Nat,
                              _eq(nvar("b"), _succ(nvar("j")))),
                         _not(_eq(Zero, nvar("b"))),
                         _subst(
                             nlam("x", Nat, _not(_eq(Zero, nvar("x")))),
                             _succ(nvar("__w")), nvar("b"),
                             _sym(nvar("b"), _succ(nvar("__w")),
                                  nvar("__hw")),
                             napp(nconst("zero_ne_succ"), nvar("__w"))),
                         nvar("hbs")))),
            _nat_cases(nvar("b"))))
    case_succ = nlam(
        "a", Nat, nlam(
            "ih", npi("b", Nat,
                      _or(_eq(nvar("a"), nvar("b")),
                          _not(_eq(nvar("a"), nvar("b"))))),
            nlam(
                "b", Nat,
                _or_elim(
                    _eq(nvar("b"), Zero),
                    _exists(nlam("j", Nat,
                                 _eq(nvar("b"), _succ(nvar("j"))))),
                    _or(_eq(_succ(nvar("a")), nvar("b")),
                        _not(_eq(_succ(nvar("a")), nvar("b")))),
                    nlam("hb0", _eq(nvar("b"), Zero),
                         _or_inr(
                             _eq(_succ(nvar("a")), nvar("b")),
                             _not(_eq(_succ(nvar("a")), nvar("b"))),
                             _subst(
                                 nlam("x", Nat,
                                      _not(_eq(_succ(nvar("a")),
                                               nvar("x")))),
                                 Zero, nvar("b"),
                                 _sym(nvar("b"), Zero, nvar("hb0")),
                                 napp(nconst("succ_ne_zero"),
                                      nvar("a"))))),
                    nlam("hbs",
                         _exists(nlam("j", Nat,
                                      _eq(nvar("b"),
                                          _succ(nvar("j"))))),
                         _exists_elim(
                             nlam("j", Nat,
                                  _eq(nvar("b"), _succ(nvar("j")))),
                             _or(_eq(_succ(nvar("a")), nvar("b")),
                                 _not(_eq(_succ(nvar("a")),
                                          nvar("b")))),
                             _or_elim(
                                 _eq(nvar("a"), nvar("__w")),
                                 _not(_eq(nvar("a"), nvar("__w"))),
                                 _or(_eq(_succ(nvar("a")),
                                         nvar("b")),
                                     _not(_eq(_succ(nvar("a")),
                                              nvar("b")))),
                                 nlam("heq", _eq(nvar("a"), nvar("__w")),
                                      _or_inl(
                                          _eq(_succ(nvar("a")),
                                              nvar("b")),
                                          _not(_eq(_succ(nvar("a")),
                                                   nvar("b"))),
                                          _subst(
                                              nlam("x", Nat,
                                                   _eq(_succ(nvar("a")),
                                                       nvar("x"))),
                                              _succ(nvar("__w")),
                                              nvar("b"),
                                              _sym(nvar("b"),
                                                   _succ(nvar("__w")),
                                                   nvar("__hw")),
                                              _cong(nlam("x", Nat,
                                                         _succ(nvar("x"))),
                                                    nvar("a"),
                                                    nvar("__w"),
                                                    nvar("heq"))))),
                                 nlam("hne", _not(_eq(nvar("a"),
                                                     nvar("__w"))),
                                      _or_inr(
                                          _eq(_succ(nvar("a")),
                                              nvar("b")),
                                          _not(_eq(_succ(nvar("a")),
                                                   nvar("b"))),
                                          _subst(
                                              nlam("x", Nat,
                                                   _not(_eq(_succ(nvar("a")),
                                                            nvar("x")))),
                                              _succ(nvar("__w")),
                                              nvar("b"),
                                              _sym(nvar("b"),
                                                   _succ(nvar("__w")),
                                                   nvar("__hw")),
                                              nlam("h",
                                                   _eq(_succ(nvar("a")),
                                                       _succ(nvar("__w"))),
                                                   napp(nvar("hne"),
                                                        napp(nconst(
                                                            "succ_inj"),
                                                             nvar("a"),
                                                             nvar("__w"),
                                                             nvar("h"))))))),
                                 napp(nvar("ih"), nvar("__w"))),
                             nvar("hbs"))),
                    _nat_cases(nvar("b"))))))
    val = nlam("a", Nat, nlam(
        "b", Nat, napp(_nat_rec(motive, case_zero, case_succ,
                                nvar("a")), nvar("b"))))
    b.add_theorem("eq_dec", to_de_brujin(ty, []),
                  to_de_brujin(val, []))


# -- number theory: order, divisibility, primality, factorial -----------------
def _declare_numtheory_defs(env: Environment, b: TermBuilder) -> None:
    # Lt a b := a + 1 <= b  (strict order as a definition, so it unfolds)
    lt_val = nlam("a", Nat, nlam("b", Nat, _le(_succ(nvar("a")), nvar("b"))))
    b.add_def("Lt", to_de_brujin(npi("a", Nat, npi("b", Nat, NProp)), []),
              to_de_brujin(lt_val, []))

    # dvd a b := Exists k, b = a * k
    dvd_val = nlam(
        "a", Nat, nlam(
            "b", Nat,
            _exists(nlam("k", Nat, _eq(nvar("b"), _mul(nvar("a"), nvar("k")))))))
    b.add_def("dvd", to_de_brujin(npi("a", Nat, npi("b", Nat, NProp)), []),
              to_de_brujin(dvd_val, []))

    # Prime p := 1 < p and every divisor of p is 1 or p
    prime_val = nlam(
        "p", Nat,
        _and(_lt(_one(), nvar("p")),
             npi("d", Nat,
                 nimp(napp(nconst("dvd"), nvar("d"), nvar("p")),
                      _or(_eq(nvar("d"), _one()),
                          _eq(nvar("d"), nvar("p")))))))
    b.add_def("Prime", to_de_brujin(npi("p", Nat, NProp), []),
              to_de_brujin(prime_val, []))

    # fact n := n!  (fact 0 = 1, fact (succ n) = fact n * succ n)
    fact_val = nlam(
        "n", Nat,
        _nat_rec(nlam("_k", Nat, Nat), _one(),
                 nlam("k", Nat,
                      nlam("ih", Nat, _mul(nvar("ih"), _succ(nvar("k"))))),
                 nvar("n"), level=level_one()))
    b.add_def("fact", to_de_brujin(npi("n", Nat, Nat), []),
              to_de_brujin(fact_val, []))


def _declare_dvd_basics(env: Environment, b: TermBuilder) -> None:
    def pred(a, c):
        return nlam("k", Nat, _eq(c, _mul(a, nvar("k"))))

    # one_dvd : forall n, 1 | n
    ty = npi("n", Nat, _dvd(_one(), nvar("n")))
    val = nlam(
        "n", Nat,
        _exists_intro(
            pred(_one(), nvar("n")), nvar("n"),
            _sym(_mul(_one(), nvar("n")), nvar("n"),
                 napp(nconst("one_mul"), nvar("n")))))
    b.add_theorem("one_dvd", to_de_brujin(ty, []), to_de_brujin(val, []))

    # dvd_zero : forall n, n | 0
    ty = npi("n", Nat, _dvd(nvar("n"), Zero))
    val = nlam(
        "n", Nat,
        _exists_intro(
            pred(nvar("n"), Zero), Zero,
            _sym(_mul(nvar("n"), Zero), Zero,
                 napp(nconst("mul_zero"), nvar("n")))))
    b.add_theorem("dvd_zero", to_de_brujin(ty, []), to_de_brujin(val, []))

    # dvd_refl : forall n, n | n
    ty = npi("n", Nat, _dvd(nvar("n"), nvar("n")))
    val = nlam(
        "n", Nat,
        _exists_intro(
            pred(nvar("n"), nvar("n")), _one(),
            _sym(_mul(nvar("n"), _one()), nvar("n"),
                 napp(nconst("mul_one"), nvar("n")))))
    b.add_theorem("dvd_refl", to_de_brujin(ty, []), to_de_brujin(val, []))

    # dvd_trans : forall a b c, a | b -> b | c -> a | c
    ty = npi("a", Nat, npi("b", Nat, npi("c", Nat,
         nimp(_dvd(nvar("a"), nvar("b")),
              nimp(_dvd(nvar("b"), nvar("c")),
                   _dvd(nvar("a"), nvar("c")))))))
    hab = nlam("k", Nat, _eq(nvar("b"), _mul(nvar("a"), nvar("k"))))
    hbc = nlam("j", Nat, _eq(nvar("c"), _mul(nvar("b"), nvar("j"))))
    step1 = _cong(nlam("x", Nat, _mul(nvar("x"), nvar("__w2"))),
                  nvar("b"), _mul(nvar("a"), nvar("__w")), nvar("__hw"))
    step2 = napp(nconst("mul_assoc"), nvar("a"), nvar("__w"), nvar("__w2"))
    inner = _trans(
        nvar("c"), _mul(nvar("b"), nvar("__w2")),
        _mul(nvar("a"), _mul(nvar("__w"), nvar("__w2"))),
        nvar("__hw2"),
        _trans(_mul(nvar("b"), nvar("__w2")),
               _mul(_mul(nvar("a"), nvar("__w")), nvar("__w2")),
               _mul(nvar("a"), _mul(nvar("__w"), nvar("__w2"))),
               step1, step2))
    inner2 = _exists_intro(
        pred(nvar("a"), nvar("c")),
        _mul(nvar("__w"), nvar("__w2")), inner)
    inner1 = _exists_elim(
        hbc, _dvd(nvar("a"), nvar("c")), inner2,
        nvar("h2"), e_name="eb", w_name="__w2", h_name="__hw2")
    val = nlam("a", Nat, nlam(
        "b", Nat, nlam(
            "c", Nat, nlam(
                "h1", _dvd(nvar("a"), nvar("b")), nlam(
                    "h2", _dvd(nvar("b"), nvar("c")),
                    _exists_elim(
                        hab, _dvd(nvar("a"), nvar("c")), inner1,
                        nvar("h1"), e_name="ea", w_name="__w",
                        h_name="__hw"))))))
    b.add_theorem("dvd_trans", to_de_brujin(ty, []), to_de_brujin(val, []))

    # zero_dvd : forall m, 0 | m -> m = 0
    ty = npi("m", Nat, nimp(_dvd(Zero, nvar("m")), _eq(nvar("m"), Zero)))
    val = nlam(
        "m", Nat, nlam(
            "h", _dvd(Zero, nvar("m")),
            _exists_elim(
                pred(Zero, nvar("m")), _eq(nvar("m"), Zero),
                _trans(nvar("m"), _mul(Zero, nvar("__w")), Zero,
                       nvar("__hw"),
                       napp(nconst("zero_mul"), nvar("__w"))),
                nvar("h"))))
    b.add_theorem("zero_dvd", to_de_brujin(ty, []), to_de_brujin(val, []))

    # dvd_add : forall a b c, a | b -> a | c -> a | (b + c)
    ty = npi("a", Nat, npi("b", Nat, npi("c", Nat,
         nimp(_dvd(nvar("a"), nvar("b")),
              nimp(_dvd(nvar("a"), nvar("c")),
                   _dvd(nvar("a"), _add(nvar("b"), nvar("c"))))))))
    hab = nlam("k", Nat, _eq(nvar("b"), _mul(nvar("a"), nvar("k"))))
    hac = nlam("j", Nat, _eq(nvar("c"), _mul(nvar("a"), nvar("j"))))
    step1a = _cong(nlam("x", Nat, _add(nvar("x"), nvar("c"))),
                   nvar("b"), _mul(nvar("a"), nvar("__w")), nvar("__hw"))
    step1b = _cong(
        nlam("y", Nat,
             _add(_mul(nvar("a"), nvar("__w")), nvar("y"))),
        nvar("c"), _mul(nvar("a"), nvar("__w2")), nvar("__hw2"))
    step2 = _sym(
        _mul(nvar("a"), _add(nvar("__w"), nvar("__w2"))),
        _add(_mul(nvar("a"), nvar("__w")),
             _mul(nvar("a"), nvar("__w2"))),
        napp(nconst("right_distrib"), nvar("a"), nvar("__w"),
             nvar("__w2")))
    inner = _trans(
        _add(nvar("b"), nvar("c")),
        _add(_mul(nvar("a"), nvar("__w")),
             _mul(nvar("a"), nvar("__w2"))),
        _mul(nvar("a"), _add(nvar("__w"), nvar("__w2"))),
        _trans(_add(nvar("b"), nvar("c")),
               _add(_mul(nvar("a"), nvar("__w")), nvar("c")),
               _add(_mul(nvar("a"), nvar("__w")),
                    _mul(nvar("a"), nvar("__w2"))),
               step1a, step1b),
        step2)
    inner2 = _exists_intro(
        pred(nvar("a"), _add(nvar("b"), nvar("c"))),
        _add(nvar("__w"), nvar("__w2")), inner)
    inner1 = _exists_elim(
        hac, _dvd(nvar("a"), _add(nvar("b"), nvar("c"))), inner2,
        nvar("h2"), e_name="ec", w_name="__w2", h_name="__hw2")
    val = nlam("a", Nat, nlam(
        "b", Nat, nlam(
            "c", Nat, nlam(
                "h1", _dvd(nvar("a"), nvar("b")), nlam(
                    "h2", _dvd(nvar("a"), nvar("c")),
                    _exists_elim(
                        hab, _dvd(nvar("a"),
                                  _add(nvar("b"), nvar("c"))),
                        inner1, nvar("h1"), e_name="eb",
                        w_name="__w", h_name="__hw"))))))
    b.add_theorem("dvd_add", to_de_brujin(ty, []), to_de_brujin(val, []))

    # dvd_mul_right : forall a b c, a | b -> a | b * c
    ty = npi("a", Nat, npi("b", Nat, npi("c", Nat,
         nimp(_dvd(nvar("a"), nvar("b")),
              _dvd(nvar("a"), _mul(nvar("b"), nvar("c")))))))
    hab = nlam("k", Nat, _eq(nvar("b"), _mul(nvar("a"), nvar("k"))))
    step1 = _cong(nlam("x", Nat, _mul(nvar("x"), nvar("c"))),
                  nvar("b"), _mul(nvar("a"), nvar("__w")), nvar("__hw"))
    step2 = napp(nconst("mul_assoc"), nvar("a"), nvar("__w"), nvar("c"))
    inner = _trans(
        _mul(nvar("b"), nvar("c")),
        _mul(_mul(nvar("a"), nvar("__w")), nvar("c")),
        _mul(nvar("a"), _mul(nvar("__w"), nvar("c"))),
        step1, step2)
    val = nlam("a", Nat, nlam(
        "b", Nat, nlam(
            "c", Nat, nlam(
                "h", _dvd(nvar("a"), nvar("b")),
                _exists_elim(
                    hab, _dvd(nvar("a"), _mul(nvar("b"), nvar("c"))),
                    _exists_intro(
                        pred(nvar("a"), _mul(nvar("b"), nvar("c"))),
                        _mul(nvar("__w"), nvar("c")), inner),
                    nvar("h"))))))
    b.add_theorem("dvd_mul_right", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # dvd_mul_left : forall a b c, a | b -> a | c * b
    ty = npi("a", Nat, npi("b", Nat, npi("c", Nat,
         nimp(_dvd(nvar("a"), nvar("b")),
              _dvd(nvar("a"), _mul(nvar("c"), nvar("b")))))))
    h1 = napp(napp(napp(nconst("dvd_mul_right"), nvar("a")),
                   nvar("b")), nvar("c"), nvar("h"))
    h2 = napp(nconst("mul_comm"), nvar("b"), nvar("c"))
    val = nlam("a", Nat, nlam(
        "b", Nat, nlam(
            "c", Nat, nlam(
                "h", _dvd(nvar("a"), nvar("b")),
                _subst(nlam("x", Nat, _dvd(nvar("a"), nvar("x"))),
                       _mul(nvar("b"), nvar("c")),
                       _mul(nvar("c"), nvar("b")), h2, h1)))))
    b.add_theorem("dvd_mul_left", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # dvd_le : forall a b, a | b -> Not (b = 0) -> a <= b
    ty = npi("a", Nat, npi("b", Nat,
         nimp(_dvd(nvar("a"), nvar("b")),
              nimp(_not(_eq(nvar("b"), Zero)),
                   _le(nvar("a"), nvar("b"))))))
    hab = nlam("k", Nat, _eq(nvar("b"), _mul(nvar("a"), nvar("k"))))
    pred_j = nlam("j", Nat, _eq(nvar("__w"), _succ(nvar("j"))))
    b_zero = _trans(
        nvar("b"), _mul(nvar("a"), nvar("__w")), Zero,
        nvar("__hw"),
        _trans(_mul(nvar("a"), nvar("__w")), _mul(nvar("a"), Zero),
               Zero,
               _cong(nlam("x", Nat, _mul(nvar("a"), nvar("x"))),
                     nvar("__w"), Zero, nvar("hk0")),
               napp(nconst("mul_zero"), nvar("a"))))
    branch0 = nlam(
        "hk0", _eq(nvar("__w"), Zero),
        _false_elim(_exists(pred_j), napp(nvar("hbne"), b_zero)))
    branchs = nlam("hws", _exists(pred_j), nvar("hws"))
    h_exists = _or_elim(
        _eq(nvar("__w"), Zero), _exists(pred_j), _exists(pred_j),
        branch0, branchs, _nat_cases(nvar("__w")))
    core = _subst(
        nlam("x", Nat, _le(nvar("a"), nvar("x"))),
        _add(_mul(nvar("a"), nvar("__w2")), nvar("a")),
        _mul(nvar("a"), _succ(nvar("__w2"))),
        _sym(_mul(nvar("a"), _succ(nvar("__w2"))),
             _add(_mul(nvar("a"), nvar("__w2")), nvar("a")),
             napp(nconst("mul_succ"), nvar("a"), nvar("__w2"))),
        napp(nconst("le_add_left"), _mul(nvar("a"), nvar("__w2")),
             nvar("a")))
    mul_eq = _trans(
        nvar("b"), _mul(nvar("a"), nvar("__w")),
        _mul(nvar("a"), _succ(nvar("__w2"))), nvar("__hw"),
        _cong(nlam("x", Nat, _mul(nvar("a"), nvar("x"))),
              nvar("__w"), _succ(nvar("__w2")), nvar("__hw2")))
    le_ab = _subst(
        nlam("x", Nat, _le(nvar("a"), nvar("x"))),
        _mul(nvar("a"), _succ(nvar("__w2"))), nvar("b"),
        _sym(nvar("b"), _mul(nvar("a"), _succ(nvar("__w2"))), mul_eq),
        core)
    inner = _exists_elim(
        pred_j, _le(nvar("a"), nvar("b")), le_ab, h_exists,
        w_name="__w2", h_name="__hw2")
    val = nlam("a", Nat, nlam(
        "b", Nat, nlam(
            "h", _dvd(nvar("a"), nvar("b")), nlam(
                "hbne", _not(_eq(nvar("b"), Zero)),
                _exists_elim(
                    hab, _le(nvar("a"), nvar("b")), inner,
                    nvar("h"))))))
    b.add_theorem("dvd_le", to_de_brujin(ty, []), to_de_brujin(val, []))

# -- primality and factorial basics -------------------------------------------
def _declare_prime_basics(env: Environment, b: TermBuilder) -> None:
    # mul_eq_zero : forall a b, a * b = 0 -> Or (a = 0) (b = 0)
    ty = npi("a", Nat, npi("b", Nat,
         nimp(_eq(_mul(nvar("a"), nvar("b")), Zero),
              _or(_eq(nvar("a"), Zero), _eq(nvar("b"), Zero)))))
    motive = nlam("k", Nat,
                  nimp(_eq(_mul(nvar("a"), nvar("k")), Zero),
                       _or(_eq(nvar("a"), Zero), _eq(nvar("k"), Zero))))
    case_zero = nlam(
        "h", _eq(_mul(nvar("a"), Zero), Zero),
        _or_inr(_eq(nvar("a"), Zero), _eq(Zero, Zero), _rfl(Zero)))
    case_succ = nlam(
        "k", Nat, nlam(
            "ih", nimp(_eq(_mul(nvar("a"), nvar("k")), Zero),
                       _or(_eq(nvar("a"), Zero), _eq(nvar("k"), Zero))),
            nlam(
                "h", _eq(_mul(nvar("a"), _succ(nvar("k"))), Zero),
                _or_inl(
                    _eq(nvar("a"), Zero),
                    _eq(_succ(nvar("k")), Zero),
                    _and_right(
                        _eq(_mul(nvar("a"), nvar("k")), Zero),
                        _eq(nvar("a"), Zero),
                        napp(nconst("add_eq_zero"),
                             _mul(nvar("a"), nvar("k")), nvar("a"),
                             nvar("h")))))))
    val = nlam("a", Nat, nlam(
        "b", Nat, _nat_rec(motive, case_zero, case_succ, nvar("b"))))
    b.add_theorem("mul_eq_zero", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # mul_ne_zero : forall a b, Not (a = 0) -> Not (b = 0) -> Not (a * b = 0)
    ty = npi("a", Nat, npi("b", Nat,
         nimp(_not(_eq(nvar("a"), Zero)),
              nimp(_not(_eq(nvar("b"), Zero)),
                   _not(_eq(_mul(nvar("a"), nvar("b")), Zero))))))
    val = nlam("a", Nat, nlam(
        "b", Nat, nlam(
            "ha", _not(_eq(nvar("a"), Zero)), nlam(
                "hb", _not(_eq(nvar("b"), Zero)),
                nlam("h", _eq(_mul(nvar("a"), nvar("b")), Zero),
                     _or_elim(
                         _eq(nvar("a"), Zero), _eq(nvar("b"), Zero),
                         FalseC,
                         nlam("h0", _eq(nvar("a"), Zero),
                              napp(nvar("ha"), nvar("h0"))),
                         nlam("h0", _eq(nvar("b"), Zero),
                              napp(nvar("hb"), nvar("h0"))),
                         napp(nconst("mul_eq_zero"), nvar("a"),
                              nvar("b"), nvar("h"))))))))
    b.add_theorem("mul_ne_zero", to_de_brujin(ty, []), to_de_brujin(val, []))

    # dvd_one : forall a, a | 1 -> a = 1
    ty = npi("a", Nat, nimp(_dvd(nvar("a"), _one()), _eq(nvar("a"), _one())))
    one_ne_zero = napp(nconst("succ_ne_zero"), Zero)
    le_a_one = napp(napp(napp(nconst("dvd_le"), nvar("a")), _one()),
                    nvar("h"), one_ne_zero)
    case_le = nlam(
        "hle", _le(_one(), nvar("a")),
        napp(napp(napp(nconst("le_antisymm"), nvar("a")), _one()),
             le_a_one, nvar("hle")))
    case_gt = nlam(
        "hgt", _le(_succ(nvar("a")), _one()),
        _false_elim(
            _eq(nvar("a"), _one()),
            napp(one_ne_zero,
                 napp(nconst("zero_dvd"), _one(),
                      _subst(
                          nlam("x", Nat, _dvd(nvar("x"), _one())),
                          nvar("a"), Zero,
                          napp(nconst("le_zero"), nvar("a"),
                               napp(nconst("le_succ_succ"), nvar("a"),
                                    Zero, nvar("hgt"))),
                          nvar("h"))))))
    val = nlam("a", Nat, nlam(
        "h", _dvd(nvar("a"), _one()),
        _or_elim(
            _le(_one(), nvar("a")),
            _le(_succ(nvar("a")), _one()),
            _eq(nvar("a"), _one()),
            case_le, case_gt,
            napp(napp(nconst("le_total"), _one()), nvar("a")))))
    b.add_theorem("dvd_one", to_de_brujin(ty, []), to_de_brujin(val, []))

    # prime_gt_one : forall p, Prime p -> 1 < p
    ty = npi("p", Nat, nimp(napp(nconst("Prime"), nvar("p")),
                           _lt(_one(), nvar("p"))))
    val = nlam(
        "p", Nat, nlam(
            "hp", napp(nconst("Prime"), nvar("p")),
            _and_left(_lt(_one(), nvar("p")),
                      npi("d", Nat,
                          nimp(_dvd(nvar("d"), nvar("p")),
                               _or(_eq(nvar("d"), _one()),
                                   _eq(nvar("d"), nvar("p"))))),
                      nvar("hp"))))
    b.add_theorem("prime_gt_one", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # prime_dvd_cases : forall p d, Prime p -> d | p -> d = 1 or d = p
    ty = npi("p", Nat, npi("d", Nat,
         nimp(napp(nconst("Prime"), nvar("p")),
              nimp(_dvd(nvar("d"), nvar("p")),
                   _or(_eq(nvar("d"), _one()),
                       _eq(nvar("d"), nvar("p")))))))
    val = nlam(
        "p", Nat, nlam(
            "d", Nat, nlam(
                "hp", napp(nconst("Prime"), nvar("p")), nlam(
                    "hd", _dvd(nvar("d"), nvar("p")),
                    napp(
                        _and_right(
                            _lt(_one(), nvar("p")),
                            npi("d", Nat,
                                nimp(_dvd(nvar("d"), nvar("p")),
                                     _or(_eq(nvar("d"), _one()),
                                         _eq(nvar("d"), nvar("p"))))),
                            nvar("hp")),
                        nvar("d"), nvar("hd"))))))
    b.add_theorem("prime_dvd_cases", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # prime_ne_zero : forall p, Prime p -> Not (p = 0)
    ty = npi("p", Nat, nimp(napp(nconst("Prime"), nvar("p")),
                           _not(_eq(nvar("p"), Zero))))
    lt_p = napp(nconst("prime_gt_one"), nvar("p"), nvar("hp"))
    val = nlam(
        "p", Nat, nlam(
            "hp", napp(nconst("Prime"), nvar("p")),
            nlam("h0", _eq(nvar("p"), Zero),
                 napp(nconst("succ_ne_zero"), _one(),
                      napp(nconst("le_zero"), _succ(_one()),
                           _subst(nlam("x", Nat,
                                       _le(_succ(_one()), nvar("x"))),
                                  nvar("p"), Zero, nvar("h0"),
                                  lt_p))))))
    b.add_theorem("prime_ne_zero", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # prime_ne_one : forall p, Prime p -> Not (p = 1)
    ty = npi("p", Nat, nimp(napp(nconst("Prime"), nvar("p")),
                           _not(_eq(nvar("p"), _one()))))
    lt_p = napp(nconst("prime_gt_one"), nvar("p"), nvar("hp"))
    val = nlam(
        "p", Nat, nlam(
            "hp", napp(nconst("Prime"), nvar("p")),
            nlam("h1", _eq(nvar("p"), _one()),
                 napp(nconst("not_succ_le_self"), _one(),
                      _subst(nlam("x", Nat, _le(_succ(_one()), nvar("x"))),
                             nvar("p"), _one(), nvar("h1"), lt_p)))))
    b.add_theorem("prime_ne_one", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # le_one_of_pos : forall n, Not (n = 0) -> 1 <= n
    ty = npi("n", Nat, nimp(_not(_eq(nvar("n"), Zero)),
                           _le(_one(), nvar("n"))))
    case_zero = nlam(
        "h0", _eq(nvar("n"), Zero),
        _false_elim(_le(_one(), nvar("n")), napp(nvar("hne"), nvar("h0"))))
    case_succ = nlam(
        "hs", _exists(nlam("j", Nat, _eq(nvar("n"), _succ(nvar("j"))))),
        _exists_elim(
            nlam("j", Nat, _eq(nvar("n"), _succ(nvar("j")))),
            _le(_one(), nvar("n")),
            _subst(
                nlam("x", Nat, _le(_one(), nvar("x"))),
                _succ(nvar("__w")), nvar("n"),
                _sym(nvar("n"), _succ(nvar("__w")), nvar("__hw")),
                napp(nconst("le_succ_of_le"), Zero, nvar("__w"),
                     napp(nconst("zero_le"), nvar("__w")))),
            nvar("hs")))
    val = nlam(
        "n", Nat, nlam(
            "hne", _not(_eq(nvar("n"), Zero)),
            _or_elim(
                _eq(nvar("n"), Zero),
                _exists(nlam("j", Nat, _eq(nvar("n"), _succ(nvar("j"))))),
                _le(_one(), nvar("n")),
                case_zero, case_succ, _nat_cases(nvar("n")))))
    b.add_theorem("le_one_of_pos", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # fact_pos : forall n, Not (fact n = 0)
    ty = npi("n", Nat, _not(_eq(napp(nconst("fact"), nvar("n")), Zero)))
    motive = nlam("k", Nat,
                  _not(_eq(napp(nconst("fact"), nvar("k")), Zero)))
    case_zero = napp(nconst("succ_ne_zero"), Zero)
    case_succ = nlam(
        "k", Nat, nlam(
            "ih", _not(_eq(napp(nconst("fact"), nvar("k")), Zero)),
            napp(napp(napp(nconst("mul_ne_zero"),
                           napp(nconst("fact"), nvar("k"))),
                      _succ(nvar("k"))),
                 nvar("ih"), napp(nconst("succ_ne_zero"), nvar("k")))))
    val = nlam(
        "n", Nat,
        _nat_rec(motive, case_zero, case_succ, nvar("n")))
    b.add_theorem("fact_pos", to_de_brujin(ty, []), to_de_brujin(val, []))

    # fact_gt_one : forall n, 1 < succ (fact n)   (i.e. 1 < fact n + 1)
    ty = npi("n", Nat, _lt(_one(), _succ(napp(nconst("fact"), nvar("n")))))
    val = nlam(
        "n", Nat,
        napp(nconst("le_succ_of_le"), _one(),
             napp(nconst("fact"), nvar("n")),
             napp(nconst("le_one_of_pos"),
                  napp(nconst("fact"), nvar("n")),
                  napp(nconst("fact_pos"), nvar("n")))))
    b.add_theorem("fact_gt_one", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

# -- bounded search, decidable divisibility and strong induction --------------
def _declare_search(env: Environment, b: TermBuilder) -> None:
    # bounded_search :
    #   forall P, (forall k, P k \/ Not (P k)) ->
    #     forall bound,
    #       (Exists k, k <= bound /\ P k) \/ (forall k, k <= bound -> Not (P k))
    ty = npi(
        "P", npi("k", Nat, NProp),
        nimp(npi("k", Nat,
                 _or(napp(nvar("P"), nvar("k")),
                    _not(napp(nvar("P"), nvar("k"))))),
             npi("bound", Nat,
                 _or(_exists(nlam("k", Nat,
                                  _and(_le(nvar("k"), nvar("bound")),
                                       napp(nvar("P"), nvar("k"))))),
                     npi("k", Nat,
                         nimp(_le(nvar("k"), nvar("bound")),
                              _not(napp(nvar("P"), nvar("k")))))))))
    pred0 = nlam("k", Nat, _and(_le(nvar("k"), Zero),
                               napp(nvar("P"), nvar("k"))))
    pred_b = nlam("k", Nat, _and(_le(nvar("k"), nvar("bound")),
                                napp(nvar("P"), nvar("k"))))
    pred_s = nlam("k", Nat,
                  _and(_le(nvar("k"), _succ(nvar("bound"))),
                       napp(nvar("P"), nvar("k"))))
    goal0 = _or(_exists(pred0),
                npi("k", Nat,
                    nimp(_le(nvar("k"), Zero),
                         _not(napp(nvar("P"), nvar("k"))))))
    goals = _or(_exists(pred_s),
                npi("k", Nat,
                    nimp(_le(nvar("k"), _succ(nvar("bound"))),
                         _not(napp(nvar("P"), nvar("k"))))))
    motive = nlam(
        "bound", Nat,
        _or(_exists(nlam("k", Nat,
                         _and(_le(nvar("k"), nvar("bound")),
                              napp(nvar("P"), nvar("k"))))),
            npi("k", Nat,
                nimp(_le(nvar("k"), nvar("bound")),
                     _not(napp(nvar("P"), nvar("k")))))))
    neg0_goal = npi("k", Nat,
                    nimp(_le(nvar("k"), Zero),
                         _not(napp(nvar("P"), nvar("k")))))
    negs_goal = npi("k", Nat,
                    nimp(_le(nvar("k"), _succ(nvar("bound"))),
                         _not(napp(nvar("P"), nvar("k")))))
    pos0 = _or_inl(
        _exists(pred0), neg0_goal,
        _exists_intro(
            pred0, Zero,
            _and_intro(_le(Zero, Zero), napp(nvar("P"), Zero),
                       napp(nconst("le_refl"), Zero), nvar("h"))))
    neg0 = _or_inr(
        _exists(pred0), neg0_goal,
        nlam("k", Nat, nlam(
            "hk", _le(nvar("k"), Zero),
            _subst(nlam("x", Nat, _not(napp(nvar("P"), nvar("x")))),
                   Zero, nvar("k"),
                   _sym(nvar("k"), Zero,
                        napp(nconst("le_zero"), nvar("k"), nvar("hk"))),
                   nvar("hn")))))
    case_zero = _or_elim(
        napp(nvar("P"), Zero), _not(napp(nvar("P"), Zero)), goal0,
        nlam("h", napp(nvar("P"), Zero), pos0),
        nlam("hn", _not(napp(nvar("P"), Zero)), neg0),
        napp(nvar("dec"), Zero))
    pos_s = nlam(
        "he", _exists(pred_b),
        _exists_elim(
            pred_b, goals,
            _or_inl(
                _exists(pred_s), negs_goal,
                _exists_intro(
                    pred_s, nvar("__w"),
                    _and_intro(
                        _le(nvar("__w"), _succ(nvar("bound"))),
                        napp(nvar("P"), nvar("__w")),
                        napp(nconst("le_step"), nvar("__w"), nvar("bound"),
                             _and_left(_le(nvar("__w"), nvar("bound")),
                                       napp(nvar("P"), nvar("__w")),
                                       nvar("__hw"))),
                        _and_right(_le(nvar("__w"), nvar("bound")),
                                   napp(nvar("P"), nvar("__w")),
                                   nvar("__hw"))))),
            nvar("he")))
    pos_n = _or_inl(
        _exists(pred_s), negs_goal,
        _exists_intro(
            pred_s, _succ(nvar("bound")),
            _and_intro(
                _le(_succ(nvar("bound")), _succ(nvar("bound"))),
                napp(nvar("P"), _succ(nvar("bound"))),
                napp(nconst("le_refl"), _succ(nvar("bound"))),
                nvar("h"))))
    neg_n = _or_inr(
        _exists(pred_s), negs_goal,
        nlam(
            "k", Nat, nlam(
                "hk", _le(nvar("k"), _succ(nvar("bound"))),
                _or_elim(
                    _le(nvar("k"), nvar("bound")),
                    _eq(nvar("k"), _succ(nvar("bound"))),
                    _not(napp(nvar("P"), nvar("k"))),
                    nlam("hkb", _le(nvar("k"), nvar("bound")),
                         napp(napp(nvar("hf"), nvar("k")), nvar("hkb"))),
                    nlam("hkeq", _eq(nvar("k"), _succ(nvar("bound"))),
                         _subst(
                             nlam("x", Nat,
                                  _not(napp(nvar("P"), nvar("x")))),
                             _succ(nvar("bound")), nvar("k"),
                             _sym(nvar("k"), _succ(nvar("bound")),
                                  nvar("hkeq")),
                             nvar("hn"))),
                    napp(napp(nconst("le_succ_cases"), nvar("k")),
                         nvar("bound"), nvar("hk"))))))
    case_succ = nlam(
        "bound", Nat, nlam(
            "ih", napp(motive, nvar("bound")),
            _or_elim(
                _exists(pred_b),
                npi("k", Nat,
                    nimp(_le(nvar("k"), nvar("bound")),
                         _not(napp(nvar("P"), nvar("k"))))),
                goals, pos_s,
                nlam("hf",
                     npi("k", Nat,
                         nimp(_le(nvar("k"), nvar("bound")),
                              _not(napp(nvar("P"), nvar("k"))))),
                     _or_elim(
                         napp(nvar("P"), _succ(nvar("bound"))),
                         _not(napp(nvar("P"), _succ(nvar("bound")))),
                         goals,
                         nlam("h", napp(nvar("P"), _succ(nvar("bound"))),
                              pos_n),
                         nlam("hn",
                              _not(napp(nvar("P"), _succ(nvar("bound")))),
                              neg_n),
                         napp(nvar("dec"), _succ(nvar("bound"))))),
                nvar("ih"))))
    aux = nlam(
        "bound", Nat,
        _nat_rec(motive, case_zero, case_succ, nvar("bound")))
    val = nlam(
        "P", npi("k", Nat, NProp), nlam(
            "dec", npi("k", Nat,
                       _or(napp(nvar("P"), nvar("k")),
                           _not(napp(nvar("P"), nvar("k"))))),
            nlam("bound", Nat, napp(aux, nvar("bound")))))
    b.add_theorem("bounded_search", to_de_brujin(ty, []),
                  to_de_brujin(val, []))


def _declare_dvd_dec(env: Environment, b: TermBuilder) -> None:
    # dvd_dec : forall a b, Or (a | b) (Not (a | b))
    ty = npi("a", Nat, npi("b", Nat,
         _or(_dvd(nvar("a"), nvar("b")),
             _not(_dvd(nvar("a"), nvar("b"))))))
    motive = nlam(
        "a", Nat,
        _or(_dvd(nvar("a"), nvar("b")),
            _not(_dvd(nvar("a"), nvar("b")))))
    # a = 0 : 0 | b iff b = 0
    hb0 = nlam(
        "hb0", _eq(nvar("b"), Zero),
        _or_inl(
            _dvd(Zero, nvar("b")), _not(_dvd(Zero, nvar("b"))),
            _exists_intro(
                nlam("k", Nat, _eq(nvar("b"), _mul(Zero, nvar("k")))),
                Zero, nvar("hb0"))))
    hbn = nlam(
        "hbn", _not(_eq(nvar("b"), Zero)),
        _or_inr(
            _dvd(Zero, nvar("b")), _not(_dvd(Zero, nvar("b"))),
            nlam("hd", _dvd(Zero, nvar("b")),
                 napp(nvar("hbn"),
                      napp(nconst("zero_dvd"), nvar("b"), nvar("hd"))))))
    case_zero = _or_elim(
        _eq(nvar("b"), Zero), _not(_eq(nvar("b"), Zero)),
        _or(_dvd(Zero, nvar("b")), _not(_dvd(Zero, nvar("b")))),
        hb0, hbn, napp(napp(nconst("eq_dec"), nvar("b")), Zero))
    # a = succ a' : search k <= b for b = succ a' * k
    pred_s = nlam("k", Nat,
                  _eq(nvar("b"), _mul(_succ(nvar("a")), nvar("k"))))
    dec_s = nlam(
        "k", Nat,
        napp(napp(nconst("eq_dec"), nvar("b")),
             _mul(_succ(nvar("a")), nvar("k"))))
    search = napp(napp(napp(nconst("bounded_search"), pred_s), dec_s),
                  nvar("b"))
    bounded_pred_s = nlam("k", Nat, _and(_le(nvar("k"), nvar("b")),
                                        napp(pred_s, nvar("k"))))
    pos = nlam(
        "he", _exists(bounded_pred_s),
        _exists_elim(
            bounded_pred_s,
            _or(_dvd(_succ(nvar("a")), nvar("b")),
                _not(_dvd(_succ(nvar("a")), nvar("b")))),
            _or_inl(
                _dvd(_succ(nvar("a")), nvar("b")),
                _not(_dvd(_succ(nvar("a")), nvar("b"))),
                _exists_intro(
                    nlam("k", Nat,
                         _eq(nvar("b"),
                             _mul(_succ(nvar("a")), nvar("k")))),
                    nvar("__w"),
                    _and_right(_le(nvar("__w"), nvar("b")),
                               _eq(nvar("b"),
                                   _mul(_succ(nvar("a")), nvar("__w"))),
                               nvar("__hw")))),
            nvar("he")))
    le_w_mul = _subst(
        nlam("x", Nat, _le(nvar("__w"), nvar("x"))),
        _add(_mul(nvar("a"), nvar("__w")), nvar("__w")),
        _mul(_succ(nvar("a")), nvar("__w")),
        _sym(_mul(_succ(nvar("a")), nvar("__w")),
             _add(_mul(nvar("a"), nvar("__w")), nvar("__w")),
             napp(nconst("succ_mul"), nvar("a"), nvar("__w"))),
        napp(nconst("le_add_left"), _mul(nvar("a"), nvar("__w")),
             nvar("__w")))
    le_w_b = _subst(
        nlam("x", Nat, _le(nvar("__w"), nvar("x"))),
        _mul(_succ(nvar("a")), nvar("__w")), nvar("b"),
        _sym(nvar("b"), _mul(_succ(nvar("a")), nvar("__w")),
             nvar("__hw")),
        le_w_mul)
    neg = nlam(
        "hf", npi("k", Nat,
                  nimp(_le(nvar("k"), nvar("b")),
                       _not(_eq(nvar("b"),
                                _mul(_succ(nvar("a")), nvar("k")))))),
        _or_inr(
            _dvd(_succ(nvar("a")), nvar("b")),
            _not(_dvd(_succ(nvar("a")), nvar("b"))),
            nlam(
                "hd", _dvd(_succ(nvar("a")), nvar("b")),
                _exists_elim(
                    nlam("k", Nat,
                         _eq(nvar("b"),
                             _mul(_succ(nvar("a")), nvar("k")))),
                    FalseC,
                    napp(napp(nvar("hf"), nvar("__w")), le_w_b,
                         nvar("__hw")),
                    nvar("hd")))))
    case_succ = nlam(
        "a", Nat, nlam(
            "ih", napp(motive, nvar("a")),
            _or_elim(
                _exists(bounded_pred_s),
                npi("k", Nat,
                    nimp(_le(nvar("k"), nvar("b")),
                         _not(_eq(nvar("b"),
                                  _mul(_succ(nvar("a")), nvar("k")))))),
                _or(_dvd(_succ(nvar("a")), nvar("b")),
                    _not(_dvd(_succ(nvar("a")), nvar("b")))),
                pos, neg, search)))
    val = nlam("a", Nat, nlam(
        "b", Nat, _nat_rec(motive, case_zero, case_succ, nvar("a"))))
    b.add_theorem("dvd_dec", to_de_brujin(ty, []), to_de_brujin(val, []))


def _declare_strong_ind(env: Environment, b: TermBuilder) -> None:
    # strong_ind : forall P, (forall n, (forall m, m < n -> P m) -> P n)
    #                        -> forall n, P n
    ty = npi(
        "P", npi("k", Nat, NProp),
        nimp(npi("n", Nat,
                 nimp(npi("m", Nat,
                          nimp(_lt(nvar("m"), nvar("n")),
                               napp(nvar("P"), nvar("m")))),
                      napp(nvar("P"), nvar("n")))),
             npi("n", Nat, napp(nvar("P"), nvar("n")))))
    motive = nlam(
        "n", Nat,
        npi("m", Nat,
            nimp(_le(nvar("m"), nvar("n")),
                 napp(nvar("P"), nvar("m")))))
    p0 = napp(
        nvar("H"), Zero,
        nlam("j", Nat, nlam(
            "hj", _lt(nvar("j"), Zero),
            _false_elim(
                napp(nvar("P"), nvar("j")),
                napp(nconst("succ_ne_zero"), nvar("j"),
                     napp(nconst("le_zero"), _succ(nvar("j")),
                          nvar("hj")))))))
    case_zero = nlam(
        "m", Nat, nlam(
            "hm", _le(nvar("m"), Zero),
            _subst(nvar("P"), Zero, nvar("m"),
                   _sym(nvar("m"), Zero,
                        napp(nconst("le_zero"), nvar("m"), nvar("hm"))),
                   p0)))
    p_succ = napp(
        nvar("H"), _succ(nvar("k")),
        nlam("j", Nat, nlam(
            "hj", _lt(nvar("j"), _succ(nvar("k"))),
            napp(napp(nvar("ih"), nvar("j")),
                 napp(nconst("le_succ_succ"), nvar("j"), nvar("k"),
                      nvar("hj"))))))
    case_succ = nlam(
        "k", Nat, nlam(
            "ih", napp(motive, nvar("k")),
            nlam(
                "m", Nat, nlam(
                    "hm", _le(nvar("m"), _succ(nvar("k"))),
                    _or_elim(
                        _le(nvar("m"), nvar("k")),
                        _eq(nvar("m"), _succ(nvar("k"))),
                        napp(nvar("P"), nvar("m")),
                        nlam("hle", _le(nvar("m"), nvar("k")),
                             napp(napp(nvar("ih"), nvar("m")), nvar("hle"))),
                        nlam("heq", _eq(nvar("m"), _succ(nvar("k"))),
                             _subst(nvar("P"), _succ(nvar("k")), nvar("m"),
                                    _sym(nvar("m"), _succ(nvar("k")),
                                         nvar("heq")),
                                    p_succ)),
                        napp(napp(nconst("le_succ_cases"), nvar("m")),
                             nvar("k"), nvar("hm")))))))
    aux = nlam(
        "n", Nat, _nat_rec(motive, case_zero, case_succ, nvar("n")))
    val = nlam(
        "P", npi("k", Nat, NProp), nlam(
            "H", npi("n", Nat,
                     nimp(npi("m", Nat,
                              nimp(_lt(nvar("m"), nvar("n")),
                                   napp(nvar("P"), nvar("m")))),
                          napp(nvar("P"), nvar("n")))),
            nlam("n", Nat,
                 napp(napp(aux, nvar("n")), nvar("n"),
                      napp(nconst("le_refl"), nvar("n"))))))
    b.add_theorem("strong_ind", to_de_brujin(ty, []),
                  to_de_brujin(val, []))


def _declare_strong_rec(env: Environment, b: TermBuilder) -> None:
    # Sumbool A B : Type, a decision that carries which side holds.
    left_ctor = ntelescope(
        [("A", NProp, BinderInfo.IMPLICIT),
         ("B", NProp, BinderInfo.IMPLICIT),
         ("h", nvar("A"), BinderInfo.DEFAULT)],
        napp(nconst("Sumbool"), nvar("A"), nvar("B")))
    right_ctor = ntelescope(
        [("A", NProp, BinderInfo.IMPLICIT),
         ("B", NProp, BinderInfo.IMPLICIT),
         ("h", nvar("B"), BinderInfo.DEFAULT)],
        napp(nconst("Sumbool"), nvar("A"), nvar("B")))
    declare_inductive(
        env, "Sumbool", (),
        [("A", to_de_brujin(NProp, [])), ("B", to_de_brujin(NProp, []))],
        [],
        [("Sumbool.left", to_de_brujin(left_ctor, [])),
         ("Sumbool.right", to_de_brujin(right_ctor, []))],
        level_one())

    def _sum_left(a, c, h):
        return napp(nconst("Sumbool.left"), a, _not(a), h)

    def _sum_right(a, c, h):
        return napp(nconst("Sumbool.right"), a, _not(a), h)

    def _transport(fam, a, c, h, ha, level):
        # Eq.rec at the motive universe `level`: h : a = c, ha : fam a
        motive = nlam("__x", Nat,
                      nlam("__h", _eq(a, nvar("__x")),
                           napp(fam, nvar("__x"))))
        return napp(nconst("Eq.rec", U1, level), Nat, a, motive, ha, c, h)

    def _transport_back(fam, a, c, h, ha, level):
        # from h : a = c and ha : fam c, get fam a -- without eq_symm, so
        # that the transport still computes when h is Eq.refl
        motive = nlam(
            "__x", Nat,
            nlam("__h", _eq(a, nvar("__x")),
                 nimp(napp(fam, nvar("__x")), napp(fam, a))))
        ident = nlam("__z", napp(fam, a), nvar("__z"))
        transported = napp(nconst("Eq.rec", U1, level), Nat, a, motive,
                           ident, c, h)
        return napp(transported, ha)

    # le_sum : forall a b, Sumbool (a <= b) (Not (a <= b))   (a definition,
    # so it computes on numerals)
    ty = npi("a", Nat, npi("b", Nat,
         napp(nconst("Sumbool"), _le(nvar("a"), nvar("b")),
              _not(_le(nvar("a"), nvar("b"))))))
    motive_a = nlam(
        "a", Nat,
        npi("b", Nat,
            napp(nconst("Sumbool"), _le(nvar("a"), nvar("b")),
                 _not(_le(nvar("a"), nvar("b"))))))
    case_a_zero = nlam(
        "b", Nat,
        napp(nconst("Sumbool.left"), _le(Zero, nvar("b")),
             _not(_le(Zero, nvar("b"))),
             napp(nconst("zero_le"), nvar("b"))))
    sum_succ = napp(nconst("Sumbool"),
                    _le(_succ(nvar("a")), _succ(nvar("k"))),
                    _not(_le(_succ(nvar("a")), _succ(nvar("k")))))
    motive_b = nlam(
        "k", Nat,
        napp(nconst("Sumbool"), _le(_succ(nvar("a")), nvar("k")),
             _not(_le(_succ(nvar("a")), nvar("k")))))
    case_b_zero = napp(
        nconst("Sumbool.right"),
        _le(_succ(nvar("a")), Zero),
        _not(_le(_succ(nvar("a")), Zero)),
        nlam("h", _le(_succ(nvar("a")), Zero),
             napp(nconst("succ_ne_zero"), nvar("a"),
                  napp(nconst("le_zero"), _succ(nvar("a")), nvar("h")))))
    case_left = nlam(
        "hl", _le(nvar("a"), nvar("k")),
        napp(nconst("Sumbool.left"),
             _le(_succ(nvar("a")), _succ(nvar("k"))),
             _not(_le(_succ(nvar("a")), _succ(nvar("k")))),
             napp(napp(napp(nconst("le_succ_of_le"), nvar("a")),
                       nvar("k")), nvar("hl"))))
    case_right = nlam(
        "hr", _not(_le(nvar("a"), nvar("k"))),
        napp(nconst("Sumbool.right"),
             _le(_succ(nvar("a")), _succ(nvar("k"))),
             _not(_le(_succ(nvar("a")), _succ(nvar("k")))),
             nlam("hss", _le(_succ(nvar("a")), _succ(nvar("k"))),
                  napp(nvar("hr"),
                       napp(napp(napp(nconst("le_succ_succ"),
                                      nvar("a")), nvar("k")),
                            nvar("hss"))))))
    sum_b = napp(nconst("Sumbool.rec", level_one()),
                 _le(nvar("a"), nvar("k")),
                 _not(_le(nvar("a"), nvar("k"))),
                 nlam("_s",
                      napp(nconst("Sumbool"), _le(nvar("a"), nvar("k")),
                           _not(_le(nvar("a"), nvar("k")))),
                      sum_succ),
                 case_left, case_right, napp(nvar("ih"), nvar("k")))
    case_b_succ = nlam(
        "k", Nat, nlam("ih_b", napp(motive_b, nvar("k")), sum_b))
    case_a_succ = nlam(
        "a", Nat, nlam(
            "ih", napp(motive_a, nvar("a")),
            nlam("b", Nat,
                 _nat_rec(motive_b, case_b_zero, case_b_succ, nvar("b"),
                          level=level_one()))))
    le_sum_val = nlam(
        "a", Nat, nlam(
            "b", Nat,
            napp(_nat_rec(motive_a, case_a_zero, case_a_succ, nvar("a"),
                          level=level_one()), nvar("b"))))
    b.add_def("le_sum", to_de_brujin(ty, []), to_de_brujin(le_sum_val, []))

    # eq_sum : forall a b, Sumbool (a = b) (Not (a = b))   (a definition).
    # On the diagonal it computes to `left (Eq.refl a)`.
    ty = npi("a", Nat, npi("b", Nat,
         napp(nconst("Sumbool"), _eq(nvar("a"), nvar("b")),
              _not(_eq(nvar("a"), nvar("b"))))))
    motive_a = nlam(
        "a", Nat,
        npi("b", Nat,
            napp(nconst("Sumbool"), _eq(nvar("a"), nvar("b")),
                 _not(_eq(nvar("a"), nvar("b"))))))
    motive_b = nlam(
        "k", Nat,
        napp(nconst("Sumbool"), _eq(_succ(nvar("a")), nvar("k")),
             _not(_eq(_succ(nvar("a")), nvar("k")))))
    case_a_zero = nlam(
        "b", Nat,
        _nat_rec(
            nlam("k", Nat,
                 napp(nconst("Sumbool"), _eq(Zero, nvar("k")),
                      _not(_eq(Zero, nvar("k"))))),
            _sum_left(_eq(Zero, Zero), None, _rfl(Zero)),
            nlam("k", Nat, nlam(
                "ih",
                napp(nconst("Sumbool"), _eq(Zero, nvar("k")),
                     _not(_eq(Zero, nvar("k")))),
                _sum_right(_eq(Zero, _succ(nvar("k"))), None,
                           napp(nconst("zero_ne_succ"), nvar("k"))))),
            nvar("b"), level=level_one()))
    eq_succ_motive = nlam(
        "_s",
        napp(nconst("Sumbool"), _eq(nvar("a"), nvar("k")),
             _not(_eq(nvar("a"), nvar("k")))),
        napp(nconst("Sumbool"), _eq(_succ(nvar("a")), _succ(nvar("k"))),
             _not(_eq(_succ(nvar("a")), _succ(nvar("k"))))))
    eq_left = nlam(
        "h", _eq(nvar("a"), nvar("k")),
        _sum_left(_eq(_succ(nvar("a")), _succ(nvar("k"))), None,
                  _transport(
                      nlam("x", Nat, _eq(_succ(nvar("a")), _succ(nvar("x")))),
                      nvar("a"), nvar("k"), nvar("h"), _rfl(_succ(nvar("a"))),
                      level_zero())))
    eq_right = nlam(
        "hn", _not(_eq(nvar("a"), nvar("k"))),
        _sum_right(
            _eq(_succ(nvar("a")), _succ(nvar("k"))), None,
            nlam("h", _eq(_succ(nvar("a")), _succ(nvar("k"))),
                 napp(nvar("hn"),
                      napp(napp(napp(nconst("succ_inj"), nvar("a")),
                                nvar("k")), nvar("h"))))))
    eq_case_succ = napp(nconst("Sumbool.rec", level_one()),
                       _eq(nvar("a"), nvar("k")),
                       _not(_eq(nvar("a"), nvar("k"))),
                       eq_succ_motive, eq_left, eq_right,
                       napp(nvar("ih"), nvar("k")))
    case_a_succ = nlam(
        "a", Nat, nlam(
            "ih", napp(motive_a, nvar("a")),
            nlam("b", Nat,
                 _nat_rec(
                     motive_b,
                     _sum_right(_eq(_succ(nvar("a")), Zero), None,
                                napp(nconst("succ_ne_zero"), nvar("a"))),
                     nlam("k", Nat, nlam("ih_b", napp(motive_b, nvar("k")),
                                         eq_case_succ)),
                     nvar("b"), level=level_one()))))
    eq_sum_val = nlam(
        "a", Nat, nlam(
            "b", Nat,
            napp(_nat_rec(motive_a, case_a_zero, case_a_succ, nvar("a"),
                          level=level_one()), nvar("b"))))
    b.add_def("eq_sum", to_de_brujin(ty, []), to_de_brujin(eq_sum_val, []))

    # Nat.strong_rec :
    #   (motive : Nat -> Sort u) ->
    #   (step : (n) -> ((m) -> m < n -> motive m) -> motive n) ->
    #   (n) -> motive n
    U = level_param("u")
    motive_ty = npi("n", Nat, NSort(U))
    step_ty = npi(
        "n", Nat,
        nimp(npi("m", Nat,
                 nimp(_lt(nvar("m"), nvar("n")),
                      napp(nvar("motive"), nvar("m")))),
             napp(nvar("motive"), nvar("n"))))
    strong_rec_ty = npi(
        "motive", motive_ty,
        npi("step", step_ty,
            npi("n", Nat, napp(nvar("motive"), nvar("n")))))
    aux_ty = npi(
        "motive", motive_ty,
        npi("step", step_ty,
            npi("n", Nat,
                npi("m", Nat,
                    nimp(_le(nvar("m"), nvar("n")),
                         napp(nvar("motive"), nvar("m")))))))
    aux_motive = nlam(
        "n", Nat,
        npi("m", Nat,
            nimp(_le(nvar("m"), nvar("n")),
                 napp(nvar("motive"), nvar("m")))))
    p0 = napp(
        napp(nvar("step"), Zero),
        nlam("j", Nat, nlam(
            "hj", _lt(nvar("j"), Zero),
            napp(nconst("False.elim", U),
                 napp(nvar("motive"), nvar("j")),
                 napp(nconst("succ_ne_zero"), nvar("j"),
                      napp(nconst("le_zero"), _succ(nvar("j")),
                           nvar("hj")))))))
    m_zero = nvar("m")
    sum0 = napp(napp(nconst("eq_sum"), m_zero), Zero)
    motive0 = nlam("_s", napp(nconst("Sumbool"), _eq(m_zero, Zero),
                             _not(_eq(m_zero, Zero))),
                   napp(nvar("motive"), m_zero))
    zero_left = nlam(
        "heq", _eq(m_zero, Zero),
        _transport_back(nvar("motive"), m_zero, Zero, nvar("heq"), p0,
                        U))
    zero_right = nlam(
        "hne", _not(_eq(m_zero, Zero)),
        napp(nconst("False.elim", U),
             napp(nvar("motive"), m_zero),
             napp(nvar("hne"),
                  napp(nconst("le_zero"), m_zero, nvar("hm")))))
    case_zero = nlam(
        "m", Nat, nlam(
            "hm", _le(nvar("m"), Zero),
            napp(nconst("Sumbool.rec", U), _eq(m_zero, Zero),
                 _not(_eq(m_zero, Zero)), motive0, zero_left, zero_right,
                 sum0)))
    p_succ = napp(
        napp(nvar("step"), _succ(nvar("k"))),
        nlam("j", Nat, nlam(
            "hj", _lt(nvar("j"), _succ(nvar("k"))),
            napp(napp(nvar("ih"), nvar("j")),
                 napp(nconst("le_succ_succ"), nvar("j"), nvar("k"),
                      nvar("hj"))))))
    sum_eq = napp(napp(nconst("eq_sum"), nvar("m")), _succ(nvar("k")))
    motive_eq = nlam(
        "_s", napp(nconst("Sumbool"), _eq(nvar("m"), _succ(nvar("k"))),
                   _not(_eq(nvar("m"), _succ(nvar("k"))))),
        napp(nvar("motive"), nvar("m")))
    eq_left = nlam(
        "heq", _eq(nvar("m"), _succ(nvar("k"))),
        _transport_back(nvar("motive"), nvar("m"), _succ(nvar("k")),
                        nvar("heq"), p_succ, U))
    sum_le = napp(napp(nconst("le_sum"), nvar("m")), nvar("k"))
    motive_le = nlam(
        "_s", napp(nconst("Sumbool"), _le(nvar("m"), nvar("k")),
                   _not(_le(nvar("m"), nvar("k")))),
        napp(nvar("motive"), nvar("m")))
    le_left = nlam(
        "hmk", _le(nvar("m"), nvar("k")),
        napp(napp(nvar("ih"), nvar("m")), nvar("hmk")))
    le_right = nlam(
        "hnmk", _not(_le(nvar("m"), nvar("k"))),
        napp(nconst("False.elim", U),
             napp(nvar("motive"), nvar("m")),
             _or_elim(
                 _le(nvar("m"), nvar("k")),
                 _eq(nvar("m"), _succ(nvar("k"))), FalseC,
                 nlam("hl", _le(nvar("m"), nvar("k")),
                      napp(nvar("hnmk"), nvar("hl"))),
                 nlam("he", _eq(nvar("m"), _succ(nvar("k"))),
                      napp(nvar("hne"), nvar("he"))),
                 napp(napp(nconst("le_succ_cases"), nvar("m")),
                      nvar("k"), nvar("hm")))))
    eq_right = nlam(
        "hne", _not(_eq(nvar("m"), _succ(nvar("k")))),
        napp(nconst("Sumbool.rec", U),
             _le(nvar("m"), nvar("k")),
             _not(_le(nvar("m"), nvar("k"))),
             motive_le, le_left, le_right, sum_le))
    case_succ = nlam(
        "k", Nat, nlam(
            "ih", napp(aux_motive, nvar("k")),
            nlam("m", Nat, nlam(
                "hm", _le(nvar("m"), _succ(nvar("k"))),
                napp(nconst("Sumbool.rec", U),
                     _eq(nvar("m"), _succ(nvar("k"))),
                     _not(_eq(nvar("m"), _succ(nvar("k")))),
                     motive_eq, eq_left, eq_right, sum_eq)))))
    aux = nlam(
        "motive", motive_ty, nlam(
            "step", step_ty, nlam(
                "n", Nat,
                _nat_rec(aux_motive, case_zero, case_succ, nvar("n"),
                         level=level_imax(level_one(), U)))))
    aux_val = napp(napp(aux, nvar("motive")), nvar("step"))
    rec_val = napp(napp(aux_val, nvar("n")), nvar("n"),
                   napp(nconst("le_refl"), nvar("n")))
    b.add_def("Nat.strong_rec_aux", to_de_brujin(aux_ty, []),
              to_de_brujin(aux, []), levels=("u",))
    b.add_def("Nat.strong_rec", to_de_brujin(strong_rec_ty, []),
              to_de_brujin(nlam("motive", motive_ty,
                                nlam("step", step_ty,
                                     nlam("n", Nat, rec_val))), []),
              levels=("u",))


def _declare_decidable(env: Environment, b: TermBuilder) -> None:
    # le_dec : forall a b, Or (a <= b) (Not (a <= b))
    ty = npi("a", Nat, npi("b", Nat,
         _or(_le(nvar("a"), nvar("b")),
             _not(_le(nvar("a"), nvar("b"))))))
    neg = nlam(
        "hle", _le(nvar("a"), nvar("b")),
        napp(nconst("not_succ_le_self"), nvar("b"),
             napp(napp(napp(napp(nconst("le_trans"), _succ(nvar("b"))),
                           nvar("a")), nvar("b")),
                  nvar("hge"), nvar("hle"))))
    val = nlam(
        "a", Nat, nlam(
            "b", Nat,
            _or_elim(
                _le(nvar("a"), nvar("b")),
                _le(_succ(nvar("b")), nvar("a")),
                _or(_le(nvar("a"), nvar("b")),
                    _not(_le(nvar("a"), nvar("b")))),
                nlam("h", _le(nvar("a"), nvar("b")),
                     _or_inl(_le(nvar("a"), nvar("b")),
                             _not(_le(nvar("a"), nvar("b"))), nvar("h"))),
                nlam("hge", _le(_succ(nvar("b")), nvar("a")),
                     _or_inr(_le(nvar("a"), nvar("b")),
                             _not(_le(nvar("a"), nvar("b"))),
                             neg)),
                napp(napp(nconst("le_total"), nvar("a")), nvar("b")))))
    b.add_theorem("le_dec", to_de_brujin(ty, []), to_de_brujin(val, []))

    # lt_dec : forall a b, Or (Lt a b) (Not (Lt a b))
    ty = npi("a", Nat, npi("b", Nat,
         _or(_lt(nvar("a"), nvar("b")),
             _not(_lt(nvar("a"), nvar("b"))))))
    val = nlam("a", Nat, nlam(
        "b", Nat, napp(napp(nconst("le_dec"), _succ(nvar("a"))), nvar("b"))))
    b.add_theorem("lt_dec", to_de_brujin(ty, []), to_de_brujin(val, []))

    # dec_not : forall A, Or A (Not A) -> Or (Not A) (Not (Not A))
    ty = npi("A", NProp,
             nimp(_or(nvar("A"), _not(nvar("A"))),
                  _or(_not(nvar("A")), _not(_not(nvar("A"))))))
    val = nlam(
        "A", NProp, nlam(
            "h", _or(nvar("A"), _not(nvar("A"))),
            _or_elim(
                nvar("A"), _not(nvar("A")),
                _or(_not(nvar("A")), _not(_not(nvar("A")))),
                nlam("ha", nvar("A"),
                     _or_inr(_not(nvar("A")), _not(_not(nvar("A"))),
                             nlam("hna", _not(nvar("A")),
                                  napp(nvar("hna"), nvar("ha"))))),
                nlam("hna", _not(nvar("A")),
                     _or_inl(_not(nvar("A")), _not(_not(nvar("A"))),
                             nvar("hna"))),
                nvar("h"))))
    b.add_theorem("dec_not", to_de_brujin(ty, []), to_de_brujin(val, []))

    # dec_and : forall A B, Or A (Not A) -> Or B (Not B)
    #                    -> Or (A /\ B) (Not (A /\ B))
    ty = npi("A", NProp, npi("B", NProp,
         nimp(_or(nvar("A"), _not(nvar("A"))),
              nimp(_or(nvar("B"), _not(nvar("B"))),
                   _or(_and(nvar("A"), nvar("B")),
                       _not(_and(nvar("A"), nvar("B"))))))))
    inner = _or_elim(
        nvar("B"), _not(nvar("B")),
        _or(_and(nvar("A"), nvar("B")),
            _not(_and(nvar("A"), nvar("B")))),
        nlam("hb", nvar("B"),
             _or_inl(_and(nvar("A"), nvar("B")),
                     _not(_and(nvar("A"), nvar("B"))),
                     _and_intro(nvar("A"), nvar("B"), nvar("ha"),
                                nvar("hb")))),
        nlam("hnb", _not(nvar("B")),
             _or_inr(_and(nvar("A"), nvar("B")),
                     _not(_and(nvar("A"), nvar("B"))),
                     nlam("hab", _and(nvar("A"), nvar("B")),
                          napp(nvar("hnb"),
                               _and_right(nvar("A"), nvar("B"),
                                          nvar("hab")))))),
        nvar("db"))
    val = nlam(
        "A", NProp, nlam(
            "B", NProp, nlam(
                "da", _or(nvar("A"), _not(nvar("A"))), nlam(
                    "db", _or(nvar("B"), _not(nvar("B"))),
                    _or_elim(
                        nvar("A"), _not(nvar("A")),
                        _or(_and(nvar("A"), nvar("B")),
                            _not(_and(nvar("A"), nvar("B")))),
                        nlam("ha", nvar("A"), inner),
                        nlam("hna", _not(nvar("A")),
                             _or_inr(_and(nvar("A"), nvar("B")),
                                     _not(_and(nvar("A"), nvar("B"))),
                                     nlam("hab",
                                          _and(nvar("A"), nvar("B")),
                                          napp(nvar("hna"),
                                               _and_left(nvar("A"),
                                                         nvar("B"),
                                                         nvar("hab")))))),
                        nvar("da"))))))
    b.add_theorem("dec_and", to_de_brujin(ty, []), to_de_brujin(val, []))


def _declare_prime_divisor(env: Environment, b: TermBuilder) -> None:
    # exists_prime_dvd : forall n, 1 < n -> Exists p, Prime p /\ p | n
    def has_prime(n):
        return _exists(
            nlam("p", Nat, _and(napp(nconst("Prime"), nvar("p")),
                                _dvd(nvar("p"), n))))

    ty = npi("n", Nat,
             nimp(_lt(_one(), nvar("n")), has_prime(nvar("n"))))
    pred = nlam("n", Nat,
                nimp(_lt(_one(), nvar("n")), has_prime(nvar("n"))))
    n_ne_zero = nlam(
        "hn0", _eq(nvar("n"), Zero),
        napp(nconst("succ_ne_zero"), _one(),
             napp(nconst("le_zero"), _succ(_one()),
                  _subst(nlam("x", Nat, _le(_succ(_one()), nvar("x"))),
                         nvar("n"), Zero, nvar("hn0"), nvar("hn")))))
    pred_d = nlam("d", Nat,
                  _and(_lt(_one(), nvar("d")),
                       _and(_dvd(nvar("d"), nvar("n")),
                            _not(_eq(nvar("d"), nvar("n"))))))
    dec_dvd = napp(napp(nconst("dvd_dec"), nvar("d")), nvar("n"))
    dec_ne = napp(nconst("dec_not"), _eq(nvar("d"), nvar("n")),
                  napp(napp(nconst("eq_dec"), nvar("d")), nvar("n")))
    dec_and2 = napp(napp(napp(nconst("dec_and"),
                             _dvd(nvar("d"), nvar("n"))),
                        _not(_eq(nvar("d"), nvar("n")))),
                    dec_dvd, dec_ne)
    dec_lt = napp(nconst("lt_dec"), _one(), nvar("d"))
    dec_and1 = napp(napp(napp(nconst("dec_and"), _lt(_one(), nvar("d"))),
                         _and(_dvd(nvar("d"), nvar("n")),
                              _not(_eq(nvar("d"), nvar("n"))))),
                    dec_lt, dec_and2)
    dec_d = nlam("d", Nat, dec_and1)
    search = napp(napp(napp(nconst("bounded_search"), pred_d), dec_d),
                  nvar("n"))
    bounded = nlam("k", Nat, _and(_le(nvar("k"), nvar("n")),
                                  napp(pred_d, nvar("k"))))
    target = has_prime(nvar("n"))
    prime_target = nlam("p", Nat,
                        _and(napp(nconst("Prime"), nvar("p")),
                             _dvd(nvar("p"), nvar("n"))))
    # -- left branch: d is a proper divisor of n; recurse on d ---------------
    hw_le = _and_left(_le(nvar("__w"), nvar("n")),
                      napp(pred_d, nvar("__w")), nvar("__hw"))
    hw_pred = _and_right(_le(nvar("__w"), nvar("n")),
                         napp(pred_d, nvar("__w")), nvar("__hw"))
    hw_lt1 = _and_left(_lt(_one(), nvar("__w")),
                       _and(_dvd(nvar("__w"), nvar("n")),
                            _not(_eq(nvar("__w"), nvar("n")))),
                       hw_pred)
    hw_and2 = _and_right(_lt(_one(), nvar("__w")),
                         _and(_dvd(nvar("__w"), nvar("n")),
                              _not(_eq(nvar("__w"), nvar("n")))),
                         hw_pred)
    hw_dvd = _and_left(_dvd(nvar("__w"), nvar("n")),
                       _not(_eq(nvar("__w"), nvar("n"))), hw_and2)
    hw_ne = _and_right(_dvd(nvar("__w"), nvar("n")),
                       _not(_eq(nvar("__w"), nvar("n"))), hw_and2)
    lt_w_n = napp(napp(napp(nconst("lt_of_le_ne"), nvar("__w")),
                       nvar("n")), hw_le, hw_ne)
    from_h = napp(napp(nvar("H"), nvar("__w")), lt_w_n, hw_lt1)
    hp = _and_left(napp(nconst("Prime"), nvar("__w2")),
                   _dvd(nvar("__w2"), nvar("__w")), nvar("__hw2"))
    dvd_p_w = _and_right(napp(nconst("Prime"), nvar("__w2")),
                         _dvd(nvar("__w2"), nvar("__w")), nvar("__hw2"))
    dvd_p_n = napp(napp(napp(nconst("dvd_trans"), nvar("__w2")),
                       nvar("__w")), nvar("n"),
                   dvd_p_w, hw_dvd)
    from_d = _exists_intro(
        prime_target, nvar("__w2"),
        _and_intro(napp(nconst("Prime"), nvar("__w2")),
                   _dvd(nvar("__w2"), nvar("n")), hp, dvd_p_n))
    left_inner = _exists_elim(
        nlam("p", Nat, _and(napp(nconst("Prime"), nvar("p")),
                            _dvd(nvar("p"), nvar("__w")))),
        target, from_d, from_h,
        w_name="__w2", h_name="__hw2")
    left = nlam(
        "he", _exists(bounded),
        _exists_elim(bounded, target, left_inner, nvar("he")))
    # -- right branch: n has no proper divisor, so n is prime ----------------
    le_e_n = napp(napp(napp(nconst("dvd_le"), nvar("e")), nvar("n")),
                  nvar("he"), n_ne_zero)
    ne_not = nlam(
        "hnen", _not(_eq(nvar("e"), nvar("n"))),
        _false_elim(
            _or(_eq(nvar("e"), _one()), _eq(nvar("e"), nvar("n"))),
            napp(napp(nvar("hf"), nvar("e")), le_e_n,
                 _and_intro(
                     _lt(_one(), nvar("e")),
                     _and(_dvd(nvar("e"), nvar("n")),
                          _not(_eq(nvar("e"), nvar("n")))),
                     napp(napp(napp(nconst("lt_of_le_ne"), _one()),
                               nvar("e")), nvar("h1e"),
                          nlam("h1e_eq", _eq(_one(), nvar("e")),
                               napp(nvar("hne1"),
                                    _sym(_one(), nvar("e"),
                                         nvar("h1e_eq"))))),
                     _and_intro(_dvd(nvar("e"), nvar("n")),
                                _not(_eq(nvar("e"), nvar("n"))),
                                nvar("he"), nvar("hnen"))))))
    eq_n = nlam(
        "hen", _eq(nvar("e"), nvar("n")),
        _or_inr(_eq(nvar("e"), _one()), _eq(nvar("e"), nvar("n")),
                nvar("hen")))
    eq_one = nlam(
        "he1", _eq(nvar("e"), _one()),
        _or_inl(_eq(nvar("e"), _one()), _eq(nvar("e"), nvar("n")),
                nvar("he1")))
    case1 = nlam(
        "h1e", _le(_one(), nvar("e")),
        _or_elim(
            _eq(nvar("e"), _one()), _not(_eq(nvar("e"), _one())),
            _or(_eq(nvar("e"), _one()), _eq(nvar("e"), nvar("n"))),
            eq_one,
            nlam("hne1", _not(_eq(nvar("e"), _one())),
                 _or_elim(
                     _eq(nvar("e"), nvar("n")),
                     _not(_eq(nvar("e"), nvar("n"))),
                     _or(_eq(nvar("e"), _one()),
                         _eq(nvar("e"), nvar("n"))),
                     eq_n, ne_not,
                     napp(napp(nconst("eq_dec"), nvar("e")), nvar("n")))),
            napp(napp(nconst("eq_dec"), nvar("e")), _one())))
    e_eq_zero = napp(nconst("le_zero"), nvar("e"),
                     napp(nconst("le_succ_succ"), nvar("e"), Zero,
                          nvar("hse")))
    dvd_zero_n = _subst(nlam("x", Nat, _dvd(nvar("x"), nvar("n"))),
                        nvar("e"), Zero, e_eq_zero, nvar("he"))
    case2 = nlam(
        "hse", _le(_succ(nvar("e")), _one()),
        _false_elim(
            _or(_eq(nvar("e"), _one()), _eq(nvar("e"), nvar("n"))),
            napp(n_ne_zero,
                 napp(nconst("zero_dvd"), nvar("n"), dvd_zero_n))))
    div_cases = nlam(
        "e", Nat, nlam(
            "he", _dvd(nvar("e"), nvar("n")),
            _or_elim(
                _le(_one(), nvar("e")),
                _le(_succ(nvar("e")), _one()),
                _or(_eq(nvar("e"), _one()), _eq(nvar("e"), nvar("n"))),
                case1, case2,
                napp(napp(nconst("le_total"), _one()), nvar("e")))))
    prime_n = _and_intro(
        _lt(_one(), nvar("n")),
        npi("e", Nat,
            nimp(_dvd(nvar("e"), nvar("n")),
                 _or(_eq(nvar("e"), _one()),
                     _eq(nvar("e"), nvar("n"))))),
        nvar("hn"), div_cases)
    right = nlam(
        "hf", npi("d", Nat,
                  nimp(_le(nvar("d"), nvar("n")),
                       _not(napp(pred_d, nvar("d"))))),
        _exists_intro(
            prime_target, nvar("n"),
            _and_intro(napp(nconst("Prime"), nvar("n")),
                       _dvd(nvar("n"), nvar("n")),
                       prime_n, napp(nconst("dvd_refl"), nvar("n")))))
    step = nlam(
        "n", Nat, nlam(
            "H", npi("m", Nat,
                     nimp(_lt(nvar("m"), nvar("n")),
                          napp(pred, nvar("m")))),
            nlam(
                "hn", _lt(_one(), nvar("n")),
                _or_elim(
                    _exists(bounded),
                    npi("d", Nat,
                        nimp(_le(nvar("d"), nvar("n")),
                             _not(napp(pred_d, nvar("d"))))),
                    target, left, right, search))))
    val = nlam(
        "n", Nat,
        napp(napp(napp(nconst("strong_ind"), pred), step), nvar("n")))
    b.add_theorem("exists_prime_dvd", to_de_brujin(ty, []),
                  to_de_brujin(val, []))


def _declare_fact_lemmas(env: Environment, b: TermBuilder) -> None:
    def _fact(x):
        return napp(nconst("fact"), x)

    # prime_dvd_fact : forall p n, Prime p -> p <= n -> p | fact n
    ty = npi("p", Nat, npi("n", Nat,
         nimp(napp(nconst("Prime"), nvar("p")),
              nimp(_le(nvar("p"), nvar("n")),
                   _dvd(nvar("p"), _fact(nvar("n")))))))
    motive = nlam("n", Nat,
                  nimp(_le(nvar("p"), nvar("n")),
                       _dvd(nvar("p"), _fact(nvar("n")))))
    p_ne_zero = napp(nconst("prime_ne_zero"), nvar("p"), nvar("hp"))
    case_zero = nlam(
        "h", _le(nvar("p"), Zero),
        _false_elim(
            _dvd(nvar("p"), _fact(Zero)),
            napp(p_ne_zero,
                 napp(nconst("le_zero"), nvar("p"), nvar("h")))))
    fact_m = _fact(nvar("m"))
    branch_le = nlam(
        "hle", _le(nvar("p"), nvar("m")),
        napp(napp(napp(napp(nconst("dvd_mul_right"), nvar("p")),
                       fact_m), _succ(nvar("m"))),
             napp(nvar("ih"), nvar("hle"))))
    fact_sm = _fact(_succ(nvar("m")))
    dvd_sm = _exists_intro(
        nlam("k", Nat, _eq(fact_sm, _mul(_succ(nvar("m")), nvar("k")))),
        fact_m,
        napp(nconst("mul_comm"), fact_m, _succ(nvar("m"))))
    branch_eq = nlam(
        "heq", _eq(nvar("p"), _succ(nvar("m"))),
        _subst(nlam("x", Nat, _dvd(nvar("x"), fact_sm)),
               _succ(nvar("m")), nvar("p"),
               _sym(nvar("p"), _succ(nvar("m")), nvar("heq")),
               dvd_sm))
    case_succ = nlam(
        "m", Nat, nlam(
            "ih", napp(motive, nvar("m")),
            nlam(
                "h", _le(nvar("p"), _succ(nvar("m"))),
                _or_elim(
                    _le(nvar("p"), nvar("m")),
                    _eq(nvar("p"), _succ(nvar("m"))),
                    _dvd(nvar("p"), _fact(_succ(nvar("m")))),
                    branch_le, branch_eq,
                    napp(napp(nconst("le_succ_cases"), nvar("p")),
                         nvar("m"), nvar("h"))))))
    val = nlam("p", Nat, nlam(
        "n", Nat, nlam(
            "hp", napp(nconst("Prime"), nvar("p")),
            _nat_rec(motive, case_zero, case_succ, nvar("n")))))
    b.add_theorem("prime_dvd_fact", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # mul_succ_ne_mul :
    #   forall p, 1 < p -> forall l k, p * l = succ (p * k) -> False
    ty = npi("p", Nat,
             nimp(_lt(_one(), nvar("p")),
                  npi("l", Nat, npi("k", Nat,
                       nimp(_eq(_mul(nvar("p"), nvar("l")),
                                _succ(_mul(nvar("p"), nvar("k")))),
                            FalseC)))))
    motive = nlam(
        "l", Nat,
        npi("k", Nat,
            nimp(_eq(_mul(nvar("p"), nvar("l")),
                     _succ(_mul(nvar("p"), nvar("k")))),
                 FalseC)))
    case_zero = nlam(
        "k", Nat, nlam(
            "h", _eq(_mul(nvar("p"), Zero),
                     _succ(_mul(nvar("p"), nvar("k")))),
            napp(nconst("succ_ne_zero"), _mul(nvar("p"), nvar("k")),
                 _sym(Zero, _succ(_mul(nvar("p"), nvar("k"))),
                      nvar("h")))))
    # k = 0 branch of the successor step
    mul_k = _mul(nvar("p"), nvar("k"))
    mul_k0 = _mul(nvar("p"), Zero)
    h_k0 = _trans(
        _add(_mul(nvar("p"), nvar("l")), nvar("p")),
        _succ(mul_k), _succ(mul_k0), nvar("h"),
        _cong(nlam("x", Nat, _succ(nvar("x"))),
              mul_k, mul_k0,
              _cong(nlam("x", Nat, _mul(nvar("p"), nvar("x"))),
                    nvar("k"), Zero, nvar("k0"))))
    le_p_mul = napp(nconst("le_add_left"), _mul(nvar("p"), nvar("l")),
                    nvar("p"))
    le_p_one = _subst(nlam("x", Nat, _le(nvar("p"), nvar("x"))),
                      _add(_mul(nvar("p"), nvar("l")), nvar("p")),
                      _succ(mul_k0), h_k0, le_p_mul)
    le_two_p = nvar("hlt")
    le_two_one = napp(napp(napp(napp(nconst("le_trans"), _succ(_one())),
                               nvar("p")), _one()),
                      le_two_p, le_p_one)
    case_k_zero = nlam(
        "k0", _eq(nvar("k"), Zero),
        napp(nconst("not_succ_le_self"), _one(), le_two_one))
    # k = succ k2 branch
    h_k_succ = _trans(
        _add(_mul(nvar("p"), nvar("l")), nvar("p")),
        _succ(mul_k), _succ(_mul(nvar("p"), _succ(nvar("k2")))),
        nvar("h"),
        _cong(nlam("x", Nat, _succ(nvar("x"))),
              mul_k, _mul(nvar("p"), _succ(nvar("k2"))),
              _cong(nlam("x", Nat, _mul(nvar("p"), nvar("x"))),
                    nvar("k"), _succ(nvar("k2")), nvar("k_eq"))))
    eq_cancel = napp(napp(napp(napp(nconst("add_right_cancel"),
                                   _mul(nvar("p"), nvar("l"))),
                              _succ(_mul(nvar("p"), nvar("k2")))),
                         nvar("p")),
                     h_k_succ)
    k_succ_body = napp(napp(nvar("ih"), nvar("k2")), eq_cancel)
    case_succ = nlam(
        "l", Nat, nlam(
            "ih", napp(motive, nvar("l")),
            nlam(
                "k", Nat, nlam(
                    "h", _eq(_mul(nvar("p"), _succ(nvar("l"))),
                             _succ(_mul(nvar("p"), nvar("k")))),
                    _or_elim(
                        _eq(nvar("k"), Zero),
                        _exists(nlam("j", Nat,
                                     _eq(nvar("k"),
                                         _succ(nvar("j"))))),
                        FalseC, case_k_zero,
                        nlam("hks",
                             _exists(nlam("j", Nat,
                                          _eq(nvar("k"),
                                              _succ(nvar("j"))))),
                             _exists_elim(
                                 nlam("j", Nat,
                                      _eq(nvar("k"), _succ(nvar("j")))),
                                 FalseC, k_succ_body, nvar("hks"),
                                 w_name="k2", h_name="k_eq")),
                        _nat_cases(nvar("k")))))))
    val = nlam(
        "p", Nat, nlam(
            "hlt", _lt(_one(), nvar("p")), nlam(
                "l", Nat, nlam(
                    "k", Nat, nlam(
                        "h", _eq(_mul(nvar("p"), nvar("l")),
                                 _succ(_mul(nvar("p"), nvar("k")))),
                        napp(napp(napp(
                            _nat_rec(motive, case_zero, case_succ,
                                     nvar("l")),
                            nvar("k")), nvar("h"))))))))
    b.add_theorem("mul_succ_ne_mul", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # not_prime_dvd_succ :
    #   forall p a, 1 < p -> p | a -> p | succ a -> False
    ty = npi("p", Nat, npi("a", Nat,
         nimp(_lt(_one(), nvar("p")),
              nimp(_dvd(nvar("p"), nvar("a")),
                   nimp(_dvd(nvar("p"), _succ(nvar("a"))),
                        FalseC)))))
    pred_a = nlam("k", Nat, _eq(nvar("a"), _mul(nvar("p"), nvar("k"))))
    pred_sa = nlam("k", Nat,
                   _eq(_succ(nvar("a")), _mul(nvar("p"), nvar("k"))))
    h_eq = _trans(
        _mul(nvar("p"), nvar("__w2")), _succ(nvar("a")),
        _succ(_mul(nvar("p"), nvar("__w"))),
        _sym(_succ(nvar("a")), _mul(nvar("p"), nvar("__w2")),
             nvar("__hw2")),
        _cong(nlam("x", Nat, _succ(nvar("x"))),
              nvar("a"), _mul(nvar("p"), nvar("__w")), nvar("__hw")))
    inner = napp(napp(napp(napp(napp(nconst("mul_succ_ne_mul"),
                                   nvar("p")), nvar("hlt")),
                          nvar("__w2")), nvar("__w")), h_eq)
    val = nlam(
        "p", Nat, nlam(
            "a", Nat, nlam(
                "hlt", _lt(_one(), nvar("p")), nlam(
                    "h1", _dvd(nvar("p"), nvar("a")), nlam(
                        "h2", _dvd(nvar("p"), _succ(nvar("a"))),
                        _exists_elim(
                            pred_a, FalseC,
                            _exists_elim(pred_sa, FalseC, inner, nvar("h2"),
                                         e_name="e2", w_name="__w2",
                                         h_name="__hw2"),
                            nvar("h1"), e_name="e1", w_name="__w",
                            h_name="__hw"))))))
    b.add_theorem("not_prime_dvd_succ", to_de_brujin(ty, []),
                  to_de_brujin(val, []))


def _declare_euclid(env: Environment, b: TermBuilder) -> None:
    def _fact(x):
        return napp(nconst("fact"), x)

    # exists_prime_gt : forall n, Exists p, n < p /\ Prime p
    ty = npi("n", Nat,
             _exists(nlam("p", Nat,
                          _and(_lt(nvar("n"), nvar("p")),
                               napp(nconst("Prime"), nvar("p"))))))
    m = _succ(_fact(nvar("n")))
    hm = napp(nconst("fact_gt_one"), nvar("n"))
    hpd = napp(napp(nconst("exists_prime_dvd"), m), hm)
    pred_p = nlam("p", Nat,
                  _and(napp(nconst("Prime"), nvar("p")), _dvd(nvar("p"), m)))
    target = _exists(nlam("p", Nat,
                          _and(_lt(nvar("n"), nvar("p")),
                               napp(nconst("Prime"), nvar("p")))))
    main_pred = nlam("p", Nat,
                     _and(_lt(nvar("n"), nvar("p")),
                          napp(nconst("Prime"), nvar("p"))))
    prime_p = _and_left(napp(nconst("Prime"), nvar("p")),
                        _dvd(nvar("p"), m), nvar("hp"))
    dvd_m = _and_right(napp(nconst("Prime"), nvar("p")),
                       _dvd(nvar("p"), m), nvar("hp"))

    def contra(p_le_n):
        dvd_fact = napp(
            napp(napp(napp(nconst("prime_dvd_fact"), nvar("p")),
                      nvar("n")), prime_p), p_le_n)
        return napp(
            napp(napp(napp(napp(nconst("not_prime_dvd_succ"),
                               nvar("p")), _fact(nvar("n"))),
                      napp(nconst("prime_gt_one"), nvar("p"), prime_p)),
                 dvd_fact), dvd_m)

    p_le_n_from_eq = nlam(
        "heq", _eq(nvar("n"), nvar("p")),
        _false_elim(
            target,
            contra(napp(napp(nconst("le_of_eq"), nvar("p")), nvar("n"),
                        _sym(nvar("n"), nvar("p"), nvar("heq"))))))
    p_lt_n = nlam(
        "hne", _not(_eq(nvar("n"), nvar("p"))),
        _exists_intro(
            main_pred, nvar("p"),
            _and_intro(_lt(nvar("n"), nvar("p")),
                       napp(nconst("Prime"), nvar("p")),
                       napp(napp(napp(nconst("lt_of_le_ne"), nvar("n")),
                                 nvar("p")), nvar("hle"), nvar("hne")),
                       prime_p)))
    branch_le = nlam(
        "hle", _le(nvar("n"), nvar("p")),
        _or_elim(
            _eq(nvar("n"), nvar("p")),
            _not(_eq(nvar("n"), nvar("p"))),
            target, p_le_n_from_eq, p_lt_n,
            napp(napp(nconst("eq_dec"), nvar("n")), nvar("p"))))
    branch_ge = nlam(
        "hge", _le(_succ(nvar("p")), nvar("n")),
        _false_elim(
            target,
            contra(napp(napp(napp(napp(nconst("le_trans"),
                                      nvar("p")), _succ(nvar("p"))),
                             nvar("n")),
                        napp(nconst("le_succ"), nvar("p")), nvar("hge")))))
    val = nlam(
        "n", Nat,
        _exists_elim(
            pred_p, target,
            _or_elim(
                _le(nvar("n"), nvar("p")),
                _le(_succ(nvar("p")), nvar("n")),
                target, branch_le, branch_ge,
                napp(napp(nconst("le_total"), nvar("n")), nvar("p"))),
            hpd, w_name="p", h_name="hp"))
    b.add_theorem("exists_prime_gt", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # no_finite_primes : forall n, Exists p, n < p /\ Prime p
    b.add_theorem(
        "no_finite_primes", to_de_brujin(ty, []),
        to_de_brujin(nlam("n", Nat,
                          napp(nconst("exists_prime_gt"), nvar("n"))), []))

    # two_distinct_primes : Exists p, Exists q,
    #                        Prime p /\ Prime q /\ p <> q
    ty2 = _exists(
        nlam("p", Nat,
             _exists(nlam("q", Nat,
                          _and(napp(nconst("Prime"), nvar("p")),
                               _and(napp(nconst("Prime"), nvar("q")),
                                    _not(_eq(nvar("p"),
                                             nvar("q")))))))))
    pred_p = nlam("p", Nat,
                  _and(_lt(Zero, nvar("p")),
                       napp(nconst("Prime"), nvar("p"))))
    pred_q = nlam("q", Nat,
                  _and(_lt(nvar("__w"), nvar("q")),
                       napp(nconst("Prime"), nvar("q"))))
    prime_p = _and_right(_lt(Zero, nvar("__w")),
                         napp(nconst("Prime"), nvar("__w")), nvar("__hw"))
    prime_q = _and_right(_lt(nvar("__w"), nvar("__w2")),
                         napp(nconst("Prime"), nvar("__w2")),
                         nvar("__hw2"))
    lt_q = _and_left(_lt(nvar("__w"), nvar("__w2")),
                     napp(nconst("Prime"), nvar("__w2")), nvar("__hw2"))
    p_ne_q = nlam(
        "heq", _eq(nvar("__w"), nvar("__w2")),
        napp(nconst("not_succ_le_self"), nvar("__w2"),
             _subst(nlam("x", Nat, _le(_succ(nvar("x")), nvar("__w2"))),
                    nvar("__w"), nvar("__w2"), nvar("heq"), lt_q)))
    q_exists = _exists_intro(
        nlam("q", Nat,
             _and(napp(nconst("Prime"), nvar("__w")),
                  _and(napp(nconst("Prime"), nvar("q")),
                       _not(_eq(nvar("__w"), nvar("q")))))),
        nvar("__w2"),
        _and_intro(napp(nconst("Prime"), nvar("__w")),
                   _and(napp(nconst("Prime"), nvar("__w2")),
                        _not(_eq(nvar("__w"), nvar("__w2")))),
                   prime_p,
                   _and_intro(napp(nconst("Prime"), nvar("__w2")),
                              _not(_eq(nvar("__w"), nvar("__w2"))),
                              prime_q, p_ne_q)))
    p_exists = _exists_intro(
        nlam("p", Nat,
             _exists(nlam("q", Nat,
                          _and(napp(nconst("Prime"), nvar("p")),
                               _and(napp(nconst("Prime"), nvar("q")),
                                    _not(_eq(nvar("p"),
                                             nvar("q")))))))),
        nvar("__w"), q_exists)
    inner_q = _exists_elim(pred_q, ty2, p_exists,
                           napp(nconst("exists_prime_gt"), nvar("__w")),
                           e_name="eq", w_name="__w2", h_name="__hw2")
    val2 = _exists_elim(pred_p, ty2, inner_q,
                        napp(nconst("exists_prime_gt"), Zero),
                        e_name="ep", w_name="__w", h_name="__hw")
    b.add_theorem("two_distinct_primes", to_de_brujin(ty2, []),
                  to_de_brujin(val2, []))


# -- subtraction and order lemmas needed for Euclid's lemma -------------------
def _declare_sub_lemmas(env: Environment, b: TermBuilder) -> None:
    def _pred(x):
        return napp(nconst("Nat.pred"), x)

    # sub_eq_of_add : forall a b c, a = b + c -> sub a b = c
    ty = npi("a", Nat, npi("b", Nat, npi("c", Nat,
         nimp(_eq(nvar("a"), _add(nvar("b"), nvar("c"))),
              _eq(_sub(nvar("a"), nvar("b")), nvar("c"))))))
    motive = nlam(
        "b", Nat,
        npi("a", Nat, npi("c", Nat,
            nimp(_eq(nvar("a"), _add(nvar("b"), nvar("c"))),
                 _eq(_sub(nvar("a"), nvar("b")), nvar("c"))))))
    case_zero = nlam(
        "a", Nat, nlam(
            "c", Nat, nlam(
                "h", _eq(nvar("a"), _add(Zero, nvar("c"))),
                _trans(_sub(nvar("a"), Zero), nvar("a"), nvar("c"),
                       napp(nconst("sub_zero"), nvar("a")), nvar("h")))))
    h_prime = _trans(
        nvar("a"), _succ(_add(nvar("bp"), nvar("c"))),
        _add(nvar("bp"), _succ(nvar("c"))), nvar("h"),
        _sym(_add(nvar("bp"), _succ(nvar("c"))),
             _succ(_add(nvar("bp"), nvar("c"))),
             napp(nconst("add_succ"), nvar("bp"), nvar("c"))))
    ih_applied = napp(napp(napp(nvar("ih"), nvar("a")), _succ(nvar("c"))),
                      h_prime)
    case_succ = nlam(
        "bp", Nat, nlam(
            "ih", napp(motive, nvar("bp")), nlam(
                "a", Nat, nlam(
                    "c", Nat, nlam(
                        "h", _eq(nvar("a"),
                                 _add(_succ(nvar("bp")), nvar("c"))),
                        _trans(
                            _sub(nvar("a"), _succ(nvar("bp"))),
                            _pred(_sub(nvar("a"), nvar("bp"))),
                            nvar("c"),
                            napp(nconst("sub_succ"), nvar("a"),
                                 nvar("bp")),
                            _trans(
                                _pred(_sub(nvar("a"), nvar("bp"))),
                                _pred(_succ(nvar("c"))), nvar("c"),
                                _cong(nlam("x", Nat, _pred(nvar("x"))),
                                      _sub(nvar("a"), nvar("bp")),
                                      _succ(nvar("c")), ih_applied),
                                napp(nconst("pred_succ"), nvar("c")))))))))
    val = nlam(
        "a", Nat, nlam(
            "b", Nat, nlam(
                "c", Nat, nlam(
                    "h", _eq(nvar("a"), _add(nvar("b"), nvar("c"))),
                    napp(napp(napp(
                        _nat_rec(motive, case_zero, case_succ, nvar("b")),
                        nvar("a")), nvar("c")), nvar("h"))))))
    b.add_theorem("sub_eq_of_add", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # mul_le_mono : forall a b c, b <= c -> a * b <= a * c
    ty = npi("a", Nat, npi("b", Nat, npi("c", Nat,
         nimp(_le(nvar("b"), nvar("c")),
              _le(_mul(nvar("a"), nvar("b")),
                  _mul(nvar("a"), nvar("c")))))))
    h_eq = _trans(
        _mul(nvar("a"), nvar("c")),
        _mul(nvar("a"), _add(nvar("b"), nvar("__w"))),
        _add(_mul(nvar("a"), nvar("b")), _mul(nvar("a"), nvar("__w"))),
        _cong(nlam("x", Nat, _mul(nvar("a"), nvar("x"))),
              nvar("c"), _add(nvar("b"), nvar("__w")), nvar("__hw")),
        napp(nconst("right_distrib"), nvar("a"), nvar("b"), nvar("__w")))
    val = nlam(
        "a", Nat, nlam(
            "b", Nat, nlam(
                "c", Nat, nlam(
                    "h", _le(nvar("b"), nvar("c")),
                    _exists_elim(
                        nlam("k", Nat,
                             _eq(nvar("c"), _add(nvar("b"), nvar("k")))),
                        _le(_mul(nvar("a"), nvar("b")),
                            _mul(nvar("a"), nvar("c"))),
                        _subst(
                            nlam("x", Nat,
                                 _le(_mul(nvar("a"), nvar("b")), nvar("x"))),
                            _add(_mul(nvar("a"), nvar("b")),
                                 _mul(nvar("a"), nvar("__w"))),
                            _mul(nvar("a"), nvar("c")),
                            _sym(_mul(nvar("a"), nvar("c")),
                                 _add(_mul(nvar("a"), nvar("b")),
                                      _mul(nvar("a"), nvar("__w"))),
                                 h_eq),
                            napp(nconst("le_add_right"),
                                 _mul(nvar("a"), nvar("b")),
                                 _mul(nvar("a"), nvar("__w")))),
                        napp(napp(nconst("exists_add_of_le"), nvar("b")),
                             nvar("c"), nvar("h")))))))
    b.add_theorem("mul_le_mono", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # add_le_cancel_left : forall a b c, a + b <= a + c -> b <= c
    ty = npi("a", Nat, npi("b", Nat, npi("c", Nat,
         nimp(_le(_add(nvar("a"), nvar("b")),
                  _add(nvar("a"), nvar("c"))),
              _le(nvar("b"), nvar("c"))))))
    h_assoc = _trans(
        _add(nvar("a"), nvar("c")), _add(_add(nvar("a"), nvar("b")),
                                       nvar("__w")),
        _add(nvar("a"), _add(nvar("b"), nvar("__w"))),
        nvar("__hw"),
        napp(nconst("add_assoc"), nvar("a"), nvar("b"), nvar("__w")))
    h_c_eq = napp(napp(napp(napp(nconst("add_left_cancel"), nvar("a")),
                           nvar("c")), _add(nvar("b"), nvar("__w"))),
                  h_assoc)
    val = nlam(
        "a", Nat, nlam(
            "b", Nat, nlam(
                "c", Nat, nlam(
                    "h", _le(_add(nvar("a"), nvar("b")),
                             _add(nvar("a"), nvar("c"))),
                    _exists_elim(
                        nlam("k", Nat,
                             _eq(_add(nvar("a"), nvar("c")),
                                 _add(_add(nvar("a"), nvar("b")),
                                      nvar("k")))),
                        _le(nvar("b"), nvar("c")),
                        napp(nconst("le_of_exists_add"), nvar("b"),
                             nvar("c"),
                             _exists_intro(
                                 nlam("t", Nat,
                                      _eq(nvar("c"), _add(nvar("b"),
                                                          nvar("t")))),
                                 nvar("__w"), h_c_eq)),
                        napp(napp(nconst("exists_add_of_le"),
                                  _add(nvar("a"), nvar("b"))),
                             _add(nvar("a"), nvar("c")), nvar("h")))))))
    b.add_theorem("add_le_cancel_left", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # mul_le_cancel_left : forall a b c,
    #   Not (a = 0) -> a * b <= a * c -> b <= c
    ty = npi("a", Nat, npi("b", Nat, npi("c", Nat,
         nimp(_not(_eq(nvar("a"), Zero)),
              nimp(_le(_mul(nvar("a"), nvar("b")),
                       _mul(nvar("a"), nvar("c"))),
                   _le(nvar("b"), nvar("c")))))))
    h_ge_le = napp(
        napp(napp(napp(nconst("le_trans"),
                       _mul(nvar("a"), _succ(nvar("c")))),
                  _mul(nvar("a"), nvar("b"))), _mul(nvar("a"), nvar("c"))),
        napp(napp(napp(nconst("mul_le_mono"), nvar("a")),
                  _succ(nvar("c"))), nvar("b"), nvar("hge")),
        nvar("h"))
    le_add = _subst(
        nlam("x", Nat, _le(nvar("x"), _mul(nvar("a"), nvar("c")))),
        _mul(nvar("a"), _succ(nvar("c"))),
        _add(_mul(nvar("a"), nvar("c")), nvar("a")),
        napp(nconst("mul_succ"), nvar("a"), nvar("c")),
        h_ge_le)
    le_two = _subst(
        nlam("x", Nat, _le(_add(_mul(nvar("a"), nvar("c")), nvar("a")),
                           nvar("x"))),
        _mul(nvar("a"), nvar("c")),
        _add(_mul(nvar("a"), nvar("c")), Zero),
        _sym(_add(_mul(nvar("a"), nvar("c")), Zero),
             _mul(nvar("a"), nvar("c")),
             napp(nconst("add_zero"), _mul(nvar("a"), nvar("c")))),
        le_add)
    le_three = napp(napp(napp(napp(nconst("add_le_cancel_left"),
                                  _mul(nvar("a"), nvar("c")))),
                         nvar("a")), Zero, le_two)
    a_zero = napp(nconst("le_zero"), nvar("a"), le_three)
    branch_ge = nlam(
        "hge", _le(_succ(nvar("c")), nvar("b")),
        _false_elim(_le(nvar("b"), nvar("c")),
                    napp(nvar("hane"), a_zero)))
    val = nlam(
        "a", Nat, nlam(
            "b", Nat, nlam(
                "c", Nat, nlam(
                    "hane", _not(_eq(nvar("a"), Zero)), nlam(
                        "h", _le(_mul(nvar("a"), nvar("b")),
                                 _mul(nvar("a"), nvar("c"))),
                        _or_elim(
                            _le(nvar("b"), nvar("c")),
                            _le(_succ(nvar("c")), nvar("b")),
                            _le(nvar("b"), nvar("c")),
                            nlam("hbc", _le(nvar("b"), nvar("c")),
                                 nvar("hbc")),
                            branch_ge,
                            napp(napp(nconst("le_total"), nvar("b")),
                                 nvar("c"))))))))
    b.add_theorem("mul_le_cancel_left", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # dvd_sub : forall a x y, Not (a = 0) -> a | x -> a | y -> y <= x
    #           -> a | sub x y
    ty = npi("a", Nat, npi("x", Nat, npi("y", Nat,
         nimp(_not(_eq(nvar("a"), Zero)),
              nimp(_dvd(nvar("a"), nvar("x")),
                   nimp(_dvd(nvar("a"), nvar("y")),
                        nimp(_le(nvar("y"), nvar("x")),
                             _dvd(nvar("a"), _sub(nvar("x"),
                                                  nvar("y"))))))))))
    pred_x = nlam("i", Nat, _eq(nvar("x"), _mul(nvar("a"), nvar("i"))))
    pred_y = nlam("j", Nat, _eq(nvar("y"), _mul(nvar("a"), nvar("j"))))
    h_exists = napp(napp(nconst("exists_add_of_le"), nvar("y")),
                    nvar("x"), nvar("hd_le"))
    hsub = napp(napp(napp(nconst("sub_eq_of_add"), nvar("x")), nvar("y")),
                nvar("dd"), nvar("hdd"))
    le1 = _subst(nlam("z", Nat, _le(nvar("z"), nvar("x"))),
                 nvar("y"), _mul(nvar("a"), nvar("__w2")),
                 nvar("__hw2"), nvar("hd_le"))
    le2 = _subst(nlam("z", Nat,
                      _le(_mul(nvar("a"), nvar("__w2")), nvar("z"))),
                 nvar("x"), _mul(nvar("a"), nvar("__w")),
                 nvar("__hw"), le1)
    le_j_i = napp(napp(napp(nconst("mul_le_cancel_left"), nvar("a")),
                      nvar("__w2")), nvar("__w"), nvar("hane"), le2)
    h_i = napp(napp(nconst("exists_add_of_le"), nvar("__w2")),
               nvar("__w"), le_j_i)
    sum_eq = _trans(
        _add(_mul(nvar("a"), nvar("__w2")), nvar("dd")),
        _add(nvar("y"), nvar("dd")),
        _add(_mul(nvar("a"), nvar("__w2")), _mul(nvar("a"), nvar("ee"))),
        _cong(nlam("z", Nat, _add(nvar("z"), nvar("dd"))),
              _mul(nvar("a"), nvar("__w2")), nvar("y"),
              _sym(nvar("y"), _mul(nvar("a"), nvar("__w2")),
                   nvar("__hw2"))),
        _trans(
            _add(nvar("y"), nvar("dd")),
            nvar("x"),
            _add(_mul(nvar("a"), nvar("__w2")),
                 _mul(nvar("a"), nvar("ee"))),
            _sym(nvar("x"), _add(nvar("y"), nvar("dd")), nvar("hdd")),
            _trans(
                nvar("x"), _mul(nvar("a"), nvar("__w")),
                _add(_mul(nvar("a"), nvar("__w2")),
                     _mul(nvar("a"), nvar("ee"))),
                nvar("__hw"),
                _trans(
                    _mul(nvar("a"), nvar("__w")),
                    _mul(nvar("a"),
                         _add(nvar("__w2"), nvar("ee"))),
                    _add(_mul(nvar("a"), nvar("__w2")),
                         _mul(nvar("a"), nvar("ee"))),
                    _cong(nlam("z", Nat, _mul(nvar("a"), nvar("z"))),
                          nvar("__w"),
                          _add(nvar("__w2"), nvar("ee")),
                          nvar("hie")),
                    napp(nconst("right_distrib"), nvar("a"),
                         nvar("__w2"), nvar("ee"))))))
    hd_eq = napp(napp(napp(napp(nconst("add_left_cancel"),
                              _mul(nvar("a"), nvar("__w2")))),
                     nvar("dd")), _mul(nvar("a"), nvar("ee")),
                sum_eq)
    dvd_e = napp(napp(napp(napp(nconst("dvd_mul_right"), nvar("a")),
                           nvar("a")), nvar("ee")),
                 napp(nconst("dvd_refl"), nvar("a")))
    result = _subst(nlam("z", Nat, _dvd(nvar("a"), nvar("z"))),
                    _mul(nvar("a"), nvar("ee")),
                    _sub(nvar("x"), nvar("y")),
                    _sym(_sub(nvar("x"), nvar("y")),
                         _mul(nvar("a"), nvar("ee")),
                         _trans(_sub(nvar("x"), nvar("y")), nvar("dd"),
                                _mul(nvar("a"), nvar("ee")),
                                hsub, hd_eq)),
                    dvd_e)
    inner_e = _exists_elim(
        nlam("e", Nat, _eq(nvar("__w"), _add(nvar("__w2"), nvar("e")))),
        _dvd(nvar("a"), _sub(nvar("x"), nvar("y"))),
        result, h_i, e_name="eee", w_name="ee", h_name="hie")
    inner_d = _exists_elim(
        nlam("k", Nat, _eq(nvar("x"), _add(nvar("y"), nvar("k")))),
        _dvd(nvar("a"), _sub(nvar("x"), nvar("y"))),
        inner_e, h_exists, e_name="edd", w_name="dd", h_name="hdd")
    val = nlam(
        "a", Nat, nlam(
            "x", Nat, nlam(
                "y", Nat, nlam(
                    "hane", _not(_eq(nvar("a"), Zero)), nlam(
                        "hx", _dvd(nvar("a"), nvar("x")), nlam(
                            "hy", _dvd(nvar("a"), nvar("y")), nlam(
                                "hd_le", _le(nvar("y"), nvar("x")),
                                _exists_elim(
                                    pred_x,
                                    _dvd(nvar("a"),
                                         _sub(nvar("x"), nvar("y"))),
                                    _exists_elim(
                                        pred_y,
                                        _dvd(nvar("a"),
                                             _sub(nvar("x"), nvar("y"))),
                                        inner_d, nvar("hy"),
                                        e_name="ey", w_name="__w2",
                                        h_name="__hw2"),
                                    nvar("hx"), e_name="ex",
                                    w_name="__w", h_name="__hw"))))))))
    b.add_theorem("dvd_sub", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

def _declare_least_search(env: Environment, b: TermBuilder) -> None:
    # least_search :
    #   forall P, (forall k, P k \/ Not (P k)) -> forall bound,
    #     (Exists k, k <= bound /\ P k /\ (forall j, j < k -> Not (P j)))
    #     \/ (forall k, k <= bound -> Not (P k))
    pred_at = lambda bound: nlam(  # noqa: E731
        "k", Nat,
        _and(_and(_le(nvar("k"), bound), napp(nvar("P"), nvar("k"))),
             npi("j", Nat,
                 nimp(_lt(nvar("j"), nvar("k")),
                      _not(napp(nvar("P"), nvar("j")))))))
    neg_at = lambda bound: npi(  # noqa: E731
        "k", Nat,
        nimp(_le(nvar("k"), bound), _not(napp(nvar("P"), nvar("k")))))
    ty = npi(
        "P", npi("k", Nat, NProp),
        nimp(npi("k", Nat,
                 _or(napp(nvar("P"), nvar("k")),
                    _not(napp(nvar("P"), nvar("k"))))),
             npi("bound", Nat,
                 _or(_exists(pred_at(nvar("bound"))), neg_at(nvar("bound"))))))
    motive = nlam("bound", Nat,
                  _or(_exists(pred_at(nvar("bound"))), neg_at(nvar("bound"))))
    # bound = 0
    goal0 = _or(_exists(pred_at(Zero)), neg_at(Zero))
    min0 = nlam(
        "j", Nat, nlam(
            "hj", _lt(nvar("j"), Zero),
            _false_elim(
                _not(napp(nvar("P"), nvar("j"))),
                napp(nconst("succ_ne_zero"), nvar("j"),
                     napp(nconst("le_zero"), _succ(nvar("j")),
                          nvar("hj"))))))
    pos0 = _or_inl(
        _exists(pred_at(Zero)), neg_at(Zero),
        _exists_intro(
            pred_at(Zero), Zero,
            _and_intro(
                _and(_le(Zero, Zero), napp(nvar("P"), Zero)),
                npi("j", Nat,
                    nimp(_lt(nvar("j"), Zero),
                         _not(napp(nvar("P"), nvar("j"))))),
                _and_intro(_le(Zero, Zero), napp(nvar("P"), Zero),
                           napp(nconst("le_refl"), Zero), nvar("h")),
                min0)))
    neg0 = _or_inr(
        _exists(pred_at(Zero)), neg_at(Zero),
        nlam("k", Nat, nlam(
            "hk", _le(nvar("k"), Zero),
            _subst(nlam("x", Nat, _not(napp(nvar("P"), nvar("x")))),
                   Zero, nvar("k"),
                   _sym(nvar("k"), Zero,
                        napp(nconst("le_zero"), nvar("k"), nvar("hk"))),
                   nvar("hn")))))
    case_zero = _or_elim(
        napp(nvar("P"), Zero), _not(napp(nvar("P"), Zero)), goal0,
        nlam("h", napp(nvar("P"), Zero), pos0),
        nlam("hn", _not(napp(nvar("P"), Zero)), neg0),
        napp(nvar("dec"), Zero))
    # bound = succ b
    goals = _or(_exists(pred_at(_succ(nvar("bound")))), neg_at(_succ(nvar("bound"))))
    hw_pair = _and_left(
        _and(_le(nvar("__w"), nvar("bound")), napp(nvar("P"), nvar("__w"))),
        npi("j", Nat,
            nimp(_lt(nvar("j"), nvar("__w")),
                 _not(napp(nvar("P"), nvar("j"))))),
        nvar("__hw"))
    hw_le = _and_left(_le(nvar("__w"), nvar("bound")),
        napp(nvar("P"), nvar("__w")), hw_pair)
    hw_p = _and_right(_le(nvar("__w"), nvar("bound")),
                      napp(nvar("P"), nvar("__w")), hw_pair)
    hw_min = _and_right(
        _and(_le(nvar("__w"), nvar("bound")), napp(nvar("P"), nvar("__w"))),
        npi("j", Nat,
            nimp(_lt(nvar("j"), nvar("__w")),
                 _not(napp(nvar("P"), nvar("j"))))),
        nvar("__hw"))
    pair_s = _and_intro(
        _le(nvar("__w"), _succ(nvar("bound"))), napp(nvar("P"), nvar("__w")),
        napp(nconst("le_step"), nvar("__w"), nvar("bound"), hw_le), hw_p)
    pred_s_w = _and_intro(
        _and(_le(nvar("__w"), _succ(nvar("bound"))),
             napp(nvar("P"), nvar("__w"))),
        npi("j", Nat,
            nimp(_lt(nvar("j"), nvar("__w")),
                 _not(napp(nvar("P"), nvar("j"))))),
        pair_s, hw_min)
    ex_s = _exists_intro(pred_at(_succ(nvar("bound"))), nvar("__w"),
                         pred_s_w)
    pos_he = nlam(
        "he", _exists(pred_at(nvar("bound"))),
        _exists_elim(
            pred_at(nvar("bound")), goals,
            _or_inl(_exists(pred_at(_succ(nvar("bound")))),
                    neg_at(_succ(nvar("bound"))), ex_s),
            nvar("he")))

    min_s = nlam(
        "j", Nat, nlam(
            "hj", _lt(nvar("j"), _succ(nvar("bound"))),
            napp(napp(nvar("hf"), nvar("j")),
                 napp(nconst("le_succ_succ"), nvar("j"), nvar("bound"),
                      nvar("hj")))))
    pos_s = _or_inl(
        _exists(pred_at(_succ(nvar("bound")))), neg_at(_succ(nvar("bound"))),
        _exists_intro(
            pred_at(_succ(nvar("bound"))), _succ(nvar("bound")),
            _and_intro(
                _and(_le(_succ(nvar("bound")), _succ(nvar("bound"))),
                     napp(nvar("P"), _succ(nvar("bound")))),
                npi("j", Nat,
                    nimp(_lt(nvar("j"), _succ(nvar("bound"))),
                         _not(napp(nvar("P"), nvar("j"))))),
                _and_intro(
                    _le(_succ(nvar("bound")), _succ(nvar("bound"))),
                    napp(nvar("P"), _succ(nvar("bound"))),
                    napp(nconst("le_refl"), _succ(nvar("bound"))),
                    nvar("h")),
                min_s)))
    neg_s = _or_inr(
        _exists(pred_at(_succ(nvar("bound")))), neg_at(_succ(nvar("bound"))),
        nlam(
            "k", Nat, nlam(
                "hk", _le(nvar("k"), _succ(nvar("bound"))),
                _or_elim(
                    _le(nvar("k"), nvar("bound")),
                    _eq(nvar("k"), _succ(nvar("bound"))),
                    _not(napp(nvar("P"), nvar("k"))),
                    nlam("hkb", _le(nvar("k"), nvar("bound")),
                         napp(napp(nvar("hf"), nvar("k")), nvar("hkb"))),
                    nlam("hkeq", _eq(nvar("k"), _succ(nvar("bound"))),
                         _subst(
                             nlam("x", Nat,
                                  _not(napp(nvar("P"), nvar("x")))),
                             _succ(nvar("bound")), nvar("k"),
                             _sym(nvar("k"), _succ(nvar("bound")),
                                  nvar("hkeq")),
                             nvar("hn"))),
                    napp(napp(nconst("le_succ_cases"), nvar("k")),
                         nvar("bound"), nvar("hk"))))))
    case_succ = nlam(
        "bound", Nat, nlam(
            "ih", napp(motive, nvar("bound")),
            _or_elim(
                _exists(pred_at(nvar("bound"))), neg_at(nvar("bound")), goals,
                pos_he,
                nlam("hf", neg_at(nvar("bound")),
                     _or_elim(
                         napp(nvar("P"), _succ(nvar("bound"))),
                         _not(napp(nvar("P"), _succ(nvar("bound")))),
                         goals,
                         nlam("h", napp(nvar("P"), _succ(nvar("bound"))),
                              pos_s),
                         nlam("hn",
                              _not(napp(nvar("P"), _succ(nvar("bound")))),
                              neg_s),
                         napp(nvar("dec"), _succ(nvar("bound"))))),
                nvar("ih"))))
    aux = nlam(
        "bound", Nat,
        _nat_rec(motive, case_zero, case_succ, nvar("bound")))
    val = nlam(
        "P", npi("k", Nat, NProp), nlam(
            "dec", npi("k", Nat,
                       _or(napp(nvar("P"), nvar("k")),
                           _not(napp(nvar("P"), nvar("k"))))),
            nlam("bound", Nat, napp(aux, nvar("bound")))))
    b.add_theorem("least_search", to_de_brujin(ty, []),
                  to_de_brujin(val, []))


def _declare_euclid_lemma(env: Environment, b: TermBuilder) -> None:
    # lt_add_of_pos : forall m d, 0 < m -> d < m + d
    ty = npi("m", Nat, npi("d", Nat,
         nimp(_lt(Zero, nvar("m")),
              _lt(nvar("d"), _add(nvar("m"), nvar("d"))))))
    pred = nlam("k", Nat, _eq(nvar("m"), _add(_one(), nvar("k"))))
    hk_s = nvar("hk")  # m = 1 + k, definitionally m = succ k
    h_md = _cong(nlam("z", Nat, _add(nvar("z"), nvar("d"))),
                 nvar("m"), _succ(nvar("__w")), hk_s)
    step = napp(nconst("le_succ_of_le"), nvar("d"),
                _add(nvar("__w"), nvar("d")),
                napp(nconst("le_add_left"), nvar("__w"), nvar("d")))
    res = _subst(nlam("z", Nat, _le(_succ(nvar("d")), nvar("z"))),
                 _succ(_add(nvar("__w"), nvar("d"))),
                 _add(nvar("m"), nvar("d")),
                 _sym(_add(nvar("m"), nvar("d")),
                      _succ(_add(nvar("__w"), nvar("d"))), h_md),
                 step)
    val = nlam(
        "m", Nat, nlam(
            "d", Nat, nlam(
                "hpos", _lt(Zero, nvar("m")),
                _exists_elim(
                    pred,
                    _lt(nvar("d"), _add(nvar("m"), nvar("d"))),
                    res,
                    napp(napp(nconst("exists_add_of_le"), _one()),
                         nvar("m"), nvar("hpos")), h_name="hk"))))
    b.add_theorem("lt_add_of_pos", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # euclid_lemma : forall p a b, Prime p -> p | a * b -> p | a \/ p | b
    ty = npi("p", Nat, npi("a", Nat, npi("b", Nat,
         nimp(napp(nconst("Prime"), nvar("p")),
              nimp(_dvd(nvar("p"), _mul(nvar("a"), nvar("b"))),
                   _or(_dvd(nvar("p"), nvar("a")),
                       _dvd(nvar("p"), nvar("b"))))))))
    p_ne_zero = napp(nconst("prime_ne_zero"), nvar("p"), nvar("hp"))
    target = _or(_dvd(nvar("p"), nvar("a")), _dvd(nvar("p"), nvar("b")))
    # -- a = 0 ---------------------------------------------------------------
    branch_zero = nlam(
        "ha", _eq(nvar("a"), Zero),
        _or_inl(
            _dvd(nvar("p"), nvar("a")), _dvd(nvar("p"), nvar("b")),
            _subst(nlam("z", Nat, _dvd(nvar("p"), nvar("z"))),
                   Zero, nvar("a"),
                   _sym(nvar("a"), Zero, nvar("ha")),
                   napp(nconst("dvd_zero"), nvar("p")))))
    # -- a <> 0 --------------------------------------------------------------
    Pk = nlam("k", Nat,
              _and(_lt(Zero, nvar("k")),
                   _dvd(nvar("p"), _mul(nvar("a"), nvar("k")))))
    dec_lt = napp(nconst("lt_dec"), Zero, nvar("k"))
    dec_dvd = napp(napp(nconst("dvd_dec"), nvar("p")),
                   _mul(nvar("a"), nvar("k")))
    dec_k = nlam(
        "k", Nat,
        napp(napp(napp(napp(nconst("dec_and"), _lt(Zero, nvar("k"))),
                       _dvd(nvar("p"), _mul(nvar("a"), nvar("k")))),
                  dec_lt), dec_dvd))
    search = napp(napp(napp(nconst("least_search"), Pk), dec_k),
                  nvar("p"))
    p_dvd_pa = napp(napp(napp(napp(nconst("dvd_mul_right"), nvar("p")),
                             nvar("p")), nvar("a")),
                    napp(nconst("dvd_refl"), nvar("p")))
    lt_0_p = napp(napp(napp(napp(nconst("le_trans"), _one())),
                       _succ(_one())), nvar("p"),
                  napp(nconst("le_succ"), _one()),
                  napp(nconst("prime_gt_one"), nvar("p"), nvar("hp")))
    p_dvd_ap = _and_intro(
        _lt(Zero, nvar("p")), _dvd(nvar("p"), _mul(nvar("a"), nvar("p"))),
        lt_0_p,
        _subst(nlam("z", Nat, _dvd(nvar("p"), nvar("z"))),
               _mul(nvar("p"), nvar("a")),
               _mul(nvar("a"), nvar("p")),
               _sym(_mul(nvar("a"), nvar("p")),
                    _mul(nvar("p"), nvar("a")),
                    napp(nconst("mul_comm"), nvar("a"), nvar("p"))),
               p_dvd_pa))
    hml = _and_left(
        _and(_le(nvar("__w"), nvar("p")), napp(Pk, nvar("__w"))),
        npi("j", Nat,
            nimp(_lt(nvar("j"), nvar("__w")),
                 _not(napp(Pk, nvar("j"))))),
        nvar("__hw"))
    hm_pm = _and_right(
        _and(_le(nvar("__w"), nvar("p")), napp(Pk, nvar("__w"))),
        npi("j", Nat,
            nimp(_lt(nvar("j"), nvar("__w")),
                 _not(napp(Pk, nvar("j"))))),
        nvar("__hw"))
    m_le_p = _and_left(_le(nvar("__w"), nvar("p")), napp(Pk, nvar("__w")),
                       hml)
    m_lt_dvd = _and_right(_le(nvar("__w"), nvar("p")), napp(Pk, nvar("__w")),
                         hml)
    m_pos = _and_left(_lt(Zero, nvar("__w")),
                      _dvd(nvar("p"), _mul(nvar("a"), nvar("__w"))),
                      m_lt_dvd)
    p_dvd_am = _and_right(
        _lt(Zero, nvar("__w")),
        _dvd(nvar("p"), _mul(nvar("a"), nvar("__w"))), m_lt_dvd)
    m_min = _and_right(
        _and(_le(nvar("__w"), nvar("p")), napp(Pk, nvar("__w"))),
        npi("j", Nat,
            nimp(_lt(nvar("j"), nvar("__w")),
                 _not(napp(Pk, nvar("j"))))),
        nvar("__hw"))
    m_ne_zero = nlam(
        "hm0", _eq(nvar("__w"), Zero),
        napp(nconst("succ_ne_zero"), Zero,
             napp(nconst("le_zero"), _one(),
                  _subst(nlam("z", Nat, _le(_succ(Zero), nvar("z"))),
                         nvar("__w"), Zero, nvar("hm0"), m_pos))))
    # m divides every multiple of a that p divides, by strong induction
    Q = nlam("j", Nat,
             nimp(_dvd(nvar("p"), _mul(nvar("a"), nvar("j"))),
                  _dvd(nvar("__w"), nvar("j"))))
    IH_ty = npi("j2", Nat, nimp(_lt(nvar("j2"), nvar("j")),
                               napp(Q, nvar("j2"))))
    j0 = nlam(
        "j0", _eq(nvar("j"), Zero),
        _subst(nlam("z", Nat, _dvd(nvar("__w"), nvar("z"))),
               Zero, nvar("j"),
               _sym(nvar("j"), Zero, nvar("j0")),
               napp(nconst("dvd_zero"), nvar("__w"))))
    # j = m + dd case
    hdd = nvar("hdd")  # j = m + dd
    le_m_j = napp(nconst("le_of_exists_add"), nvar("__w"), nvar("j"),
                  _exists_intro(
                      nlam("k", Nat,
                           _eq(nvar("j"), _add(nvar("__w"), nvar("k")))),
                      nvar("dd"), hdd))
    h_mul_j = _trans(
        _mul(nvar("a"), nvar("j")),
        _mul(nvar("a"), _add(nvar("__w"), nvar("dd"))),
        _add(_mul(nvar("a"), nvar("__w")), _mul(nvar("a"), nvar("dd"))),
        _cong(nlam("z", Nat, _mul(nvar("a"), nvar("z"))),
              nvar("j"), _add(nvar("__w"), nvar("dd")), hdd),
        napp(nconst("right_distrib"), nvar("a"), nvar("__w"), nvar("dd")))
    le_am_aj = napp(napp(napp(nconst("mul_le_mono"), nvar("a")),
                        nvar("__w")), nvar("j"), le_m_j)
    hdvd_sub = napp(
        napp(napp(napp(napp(nconst("dvd_sub"), nvar("p")),
                       _mul(nvar("a"), nvar("j"))),
                  _mul(nvar("a"), nvar("__w"))),
             p_ne_zero), nvar("hj_dvd"), p_dvd_am, le_am_aj)
    hsub = napp(
        napp(napp(nconst("sub_eq_of_add"), _mul(nvar("a"), nvar("j"))),
             _mul(nvar("a"), nvar("__w"))),
        _mul(nvar("a"), nvar("dd")), h_mul_j)
    hdvd_dd = _subst(nlam("z", Nat, _dvd(nvar("p"), nvar("z"))),
                     _sub(_mul(nvar("a"), nvar("j")),
                          _mul(nvar("a"), nvar("__w"))),
                     _mul(nvar("a"), nvar("dd")), hsub, hdvd_sub)
    lt_dd = _subst(nlam("z", Nat, _lt(nvar("dd"), nvar("z"))),
                   _add(nvar("__w"), nvar("dd")), nvar("j"),
                   _sym(nvar("j"), _add(nvar("__w"), nvar("dd")), hdd),
                   napp(napp(nconst("lt_add_of_pos"), nvar("__w")),
                        nvar("dd"), m_pos))
    dvd_m_dd = napp(napp(napp(nvar("IH"), nvar("dd")), lt_dd), hdvd_dd)
    dvd_m_j = _subst(
        nlam("z", Nat, _dvd(nvar("__w"), nvar("z"))),
        _add(nvar("__w"), nvar("dd")), nvar("j"),
        _sym(nvar("j"), _add(nvar("__w"), nvar("dd")), hdd),
        napp(napp(napp(nconst("dvd_add"), nvar("__w")), nvar("__w")),
             nvar("dd"), napp(nconst("dvd_refl"), nvar("__w")),
             dvd_m_dd))
    # j < m case: minimality
    lt_0_j = napp(nconst("le_one_of_pos"), nvar("j"), nvar("jne"))
    not_pj = napp(
        napp(napp(m_min, nvar("j")), nvar("hjm")),
        _and_intro(_lt(Zero, nvar("j")),
                   _dvd(nvar("p"), _mul(nvar("a"), nvar("j"))),
                   lt_0_j, nvar("hj_dvd")))
    case_lt = _false_elim(_dvd(nvar("__w"), nvar("j")), not_pj)
    case_ge = _exists_elim(
        nlam("k", Nat, _eq(nvar("j"), _add(nvar("__w"), nvar("k")))),
        _dvd(nvar("__w"), nvar("j")),
        dvd_m_j, napp(napp(nconst("exists_add_of_le"), nvar("__w")),
                      nvar("j"), nvar("hmj")),
        e_name="edd", w_name="dd", h_name="hdd")
    body_j = _or_elim(
        _le(nvar("__w"), nvar("j")),
        _le(_succ(nvar("j")), nvar("__w")),
        _dvd(nvar("__w"), nvar("j")),
        nlam("hmj", _le(nvar("__w"), nvar("j")), case_ge),
        nlam("hjm", _le(_succ(nvar("j")), nvar("__w")), case_lt),
        napp(napp(nconst("le_total"), nvar("__w")), nvar("j")))
    H_Q = nlam(
        "j", Nat, nlam(
            "IH", IH_ty, nlam(
                "hj_dvd",
                _dvd(nvar("p"), _mul(nvar("a"), nvar("j"))),
                _or_elim(
                    _eq(nvar("j"), Zero), _not(_eq(nvar("j"), Zero)),
                    _dvd(nvar("__w"), nvar("j")),
                    j0,
                    nlam("jne", _not(_eq(nvar("j"), Zero)), body_j),
                    napp(napp(nconst("eq_dec"), nvar("j")), Zero)))))
    m_dvd_j = napp(napp(nconst("strong_ind"), Q), H_Q)
    m_dvd_p = napp(napp(m_dvd_j, nvar("p")),
                   _and_right(_lt(Zero, nvar("p")),
                              _dvd(nvar("p"), _mul(nvar("a"), nvar("p"))),
                              p_dvd_ap))
    m_dvd_b = napp(napp(m_dvd_j, nvar("b")), nvar("hab"))
    h_mul_am_a = _trans(_mul(nvar("a"), nvar("__w")), _mul(nvar("a"), _one()),
                       nvar("a"),
                       _cong(nlam("z", Nat, _mul(nvar("a"), nvar("z"))),
                             nvar("__w"), _one(), nvar("hm1")),
                       napp(nconst("mul_one"), nvar("a")))
    p_dvd_a = _subst(nlam("z", Nat, _dvd(nvar("p"), nvar("z"))),
                     _mul(nvar("a"), nvar("__w")), nvar("a"),
                     h_mul_am_a, p_dvd_am)
    p_dvd_b = _subst(nlam("z", Nat, _dvd(nvar("z"), nvar("b"))),
                     nvar("__w"), nvar("p"), nvar("hmp"), m_dvd_b)
    cases = napp(napp(napp(nconst("prime_dvd_cases"), nvar("p")),
                      nvar("__w")), nvar("hp"), m_dvd_p)
    pred_m = nlam(
        "k", Nat,
        _and(_and(_le(nvar("k"), nvar("p")), napp(Pk, nvar("k"))),
             npi("j", Nat,
                 nimp(_lt(nvar("j"), nvar("k")),
                      _not(napp(Pk, nvar("j")))))))
    neg_m = npi("k", Nat,
                nimp(_le(nvar("k"), nvar("p")),
                     _not(napp(Pk, nvar("k")))))
    branch_pos = nlam(
        "he", _exists(pred_m),
        _exists_elim(
            pred_m, target,
            _or_elim(
                _eq(nvar("__w"), _one()), _eq(nvar("__w"), nvar("p")),
                target,
                nlam("hm1", _eq(nvar("__w"), _one()),
                     _or_inl(_dvd(nvar("p"), nvar("a")),
                             _dvd(nvar("p"), nvar("b")), p_dvd_a)),
                nlam("hmp", _eq(nvar("__w"), nvar("p")),
                     _or_inr(_dvd(nvar("p"), nvar("a")),
                             _dvd(nvar("p"), nvar("b")), p_dvd_b)),
                cases),
            nvar("he")))
    branch_neg = nlam(
        "hf", npi("k", Nat,
                  nimp(_le(nvar("k"), nvar("p")),
                       _not(napp(Pk, nvar("k"))))),
        _false_elim(target,
                    napp(napp(nvar("hf"), nvar("p")),
                         napp(nconst("le_refl"), nvar("p")),
                         p_dvd_ap)))
    val = nlam(
        "p", Nat, nlam(
            "a", Nat, nlam(
                "b", Nat, nlam(
                    "hp", napp(nconst("Prime"), nvar("p")), nlam(
                        "hab", _dvd(nvar("p"),
                                    _mul(nvar("a"), nvar("b"))),
                        _or_elim(
                            _eq(nvar("a"), Zero),
                            _not(_eq(nvar("a"), Zero)),
                            target, branch_zero,
                            nlam("hane",
                                 _not(_eq(nvar("a"), Zero)),
                                 _or_elim(
                                     _exists(pred_m), neg_m, target,
                                     branch_pos, branch_neg,
                                     search)),
                            napp(napp(nconst("eq_dec"), nvar("a")),
                                 Zero)))))))
    b.add_theorem("euclid_lemma", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # prime_dvd_square : forall p a, Prime p -> p | a * a -> p | a
    ty = npi("p", Nat, npi("a", Nat,
         nimp(napp(nconst("Prime"), nvar("p")),
              nimp(_dvd(nvar("p"), _mul(nvar("a"), nvar("a"))),
                   _dvd(nvar("p"), nvar("a"))))))
    h = napp(napp(napp(napp(nconst("euclid_lemma"), nvar("p")),
                       nvar("a")), nvar("a")), nvar("hp"),
             nvar("h"))
    val = nlam(
        "p", Nat, nlam(
            "a", Nat, nlam(
                "hp", napp(nconst("Prime"), nvar("p")), nlam(
                    "h", _dvd(nvar("p"), _mul(nvar("a"), nvar("a"))),
                    _or_elim(
                        _dvd(nvar("p"), nvar("a")),
                        _dvd(nvar("p"), nvar("a")),
                        _dvd(nvar("p"), nvar("a")),
                        nlam("h1", _dvd(nvar("p"), nvar("a")), nvar("h1")),
                        nlam("h2", _dvd(nvar("p"), nvar("a")), nvar("h2")),
                        h)))))
    b.add_theorem("prime_dvd_square", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # prime_dvd_mul_primes : forall p q r,
    #   Prime p -> Prime q -> Prime r -> p | q * r -> p = q \/ p = r
    ty = ntelescope(
        [("p", Nat, BinderInfo.DEFAULT), ("q", Nat, BinderInfo.DEFAULT),
         ("r", Nat, BinderInfo.DEFAULT)],
        nimp(napp(nconst("Prime"), nvar("p")),
             nimp(napp(nconst("Prime"), nvar("q")),
                  nimp(napp(nconst("Prime"), nvar("r")),
                       nimp(_dvd(nvar("p"), _mul(nvar("q"), nvar("r"))),
                            _or(_eq(nvar("p"), nvar("q")),
                                _eq(nvar("p"), nvar("r"))))))))
    h = napp(napp(napp(napp(nconst("euclid_lemma"), nvar("p")),
                       nvar("q")), nvar("r")), nvar("hp"), nvar("h"))
    case_q = nlam(
        "hpq", _dvd(nvar("p"), nvar("q")),
        _or_inl(
            _eq(nvar("p"), nvar("q")), _eq(nvar("p"), nvar("r")),
            _or_elim(
                _eq(nvar("p"), _one()), _eq(nvar("p"), nvar("q")),
                _eq(nvar("p"), nvar("q")),
                nlam("hp1", _eq(nvar("p"), _one()),
                     _false_elim(_eq(nvar("p"), nvar("q")),
                                 napp(napp(nconst("prime_ne_one"),
                                           nvar("p")), nvar("hp"),
                                      nvar("hp1")))),
                nlam("hpq_eq", _eq(nvar("p"), nvar("q")), nvar("hpq_eq")),
                napp(napp(napp(nconst("prime_dvd_cases"), nvar("q")),
                          nvar("p")), nvar("hq"), nvar("hpq")))))
    case_r = nlam(
        "hpr", _dvd(nvar("p"), nvar("r")),
        _or_inr(
            _eq(nvar("p"), nvar("q")), _eq(nvar("p"), nvar("r")),
            _or_elim(
                _eq(nvar("p"), _one()), _eq(nvar("p"), nvar("r")),
                _eq(nvar("p"), nvar("r")),
                nlam("hp1", _eq(nvar("p"), _one()),
                     _false_elim(_eq(nvar("p"), nvar("r")),
                                 napp(napp(nconst("prime_ne_one"),
                                           nvar("p")), nvar("hp"),
                                      nvar("hp1")))),
                nlam("hpr_eq", _eq(nvar("p"), nvar("r")), nvar("hpr_eq")),
                napp(napp(napp(nconst("prime_dvd_cases"), nvar("r")),
                          nvar("p")), nvar("hr"), nvar("hpr")))))
    val = nlam(
        "p", Nat, nlam(
            "q", Nat, nlam(
                "r", Nat, nlam(
                    "hp", napp(nconst("Prime"), nvar("p")), nlam(
                        "hq", napp(nconst("Prime"), nvar("q")), nlam(
                            "hr", napp(nconst("Prime"), nvar("r")), nlam(
                                "h", _dvd(nvar("p"),
                                          _mul(nvar("q"), nvar("r"))),
                                _or_elim(
                                    _dvd(nvar("p"), nvar("q")),
                                    _dvd(nvar("p"), nvar("r")),
                                    _or(_eq(nvar("p"), nvar("q")),
                                        _eq(nvar("p"), nvar("r"))),
                                    case_q, case_r, h))))))))
    b.add_theorem("prime_dvd_mul_primes", to_de_brujin(ty, []),
                  to_de_brujin(val, []))


# -- lists of prime factors ---------------------------------------------------
def _declare_factor_list(env: Environment, b: TermBuilder) -> None:
    def _num(n):
        r = Zero
        for _ in range(n):
            r = _succ(r)
        return r

    def _list_nat():
        return napp(nconst("List", U1), Nat)

    def _nil():
        return napp(nconst("List.nil", U1), Nat)

    def _cons(h, t):
        return napp(nconst("List.cons", U1), Nat, h, t)

    def _product(l):
        return napp(nconst("product"), l)

    def _all_prime(l):
        return napp(nconst("all_prime"), l)

    def _n_eq_list(x, y):
        return napp(nconst("Eq", U1), _list_nat(), x, y)

    def _rfl_list(x):
        return napp(nconst("Eq.refl", U1), _list_nat(), x)

    def _exists_list(pred):
        return napp(nconst("Exists", U1), _list_nat(), pred)

    def _exists_list_intro(pred, w, h):
        return napp(nconst("Exists.intro", U1), _list_nat(), pred, w, h)

    def _exists_list_elim(pred, motive, minor, h,
                          e_name="__e", w_name="__w", h_name="__hw"):
        return napp(
            nconst("Exists.rec", U1), _list_nat(), pred,
            nlam(e_name, _exists_list(pred), motive),
            nlam(w_name, _list_nat(),
                 nlam(h_name, napp(pred, nvar(w_name)), minor)),
            h)

    def _prime(x):
        return napp(nconst("Prime"), x)

    # mul_right_cancel : forall a b c, Not (c = 0) -> a * c = b * c -> a = b
    ty = npi("a", Nat, npi("b", Nat, npi("c", Nat,
         nimp(_not(_eq(nvar("c"), Zero)),
              nimp(_eq(_mul(nvar("a"), nvar("c")),
                       _mul(nvar("b"), nvar("c"))),
                   _eq(nvar("a"), nvar("b")))))))
    h1 = _trans(_mul(nvar("c"), nvar("a")),
                _mul(nvar("a"), nvar("c")),
                _mul(nvar("c"), nvar("b")),
                _sym(_mul(nvar("a"), nvar("c")),
                     _mul(nvar("c"), nvar("a")),
                     napp(nconst("mul_comm"), nvar("a"), nvar("c"))),
                _trans(_mul(nvar("a"), nvar("c")),
                       _mul(nvar("b"), nvar("c")),
                       _mul(nvar("c"), nvar("b")),
                       nvar("h"),
                       napp(nconst("mul_comm"), nvar("b"), nvar("c"))))
    le1 = napp(napp(napp(napp(nconst("mul_le_cancel_left"), nvar("c")),
                        nvar("a")), nvar("b")), nvar("hc"),
               napp(napp(nconst("le_of_eq"), _mul(nvar("c"), nvar("a"))),
                    _mul(nvar("c"), nvar("b")), h1))
    le2 = napp(napp(napp(napp(nconst("mul_le_cancel_left"), nvar("c")),
                        nvar("b")), nvar("a")), nvar("hc"),
               napp(napp(nconst("le_of_eq"), _mul(nvar("c"), nvar("b"))),
                    _mul(nvar("c"), nvar("a")),
                    _sym(_mul(nvar("c"), nvar("a")),
                         _mul(nvar("c"), nvar("b")), h1)))
    val = nlam("a", Nat, nlam(
        "b", Nat, nlam(
            "c", Nat, nlam(
                "hc", _not(_eq(nvar("c"), Zero)), nlam(
                    "h", _eq(_mul(nvar("a"), nvar("c")),
                             _mul(nvar("b"), nvar("c"))),
                    napp(napp(napp(nconst("le_antisymm"), nvar("a")),
                              nvar("b")), le1, le2))))))
    b.add_theorem("mul_right_cancel", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # product : List Nat -> Nat
    product_val = nlam(
        "l", _list_nat(),
        napp(nconst("List.rec", U1, level_one()), Nat,
             nlam("l", _list_nat(), Nat),
             _one(),
             nlam("h", Nat,
                  nlam("t", _list_nat(),
                       nlam("ih", Nat, _mul(nvar("h"), nvar("ih"))))),
             nvar("l")))
    b.add_def("product", to_de_brujin(npi("l", _list_nat(), Nat), []),
              to_de_brujin(product_val, []))

    # all_prime : List Nat -> Prop
    all_prime_val = nlam(
        "l", _list_nat(),
        napp(nconst("List.rec", U1, level_one()), Nat,
             nlam("l", _list_nat(), NProp),
             TrueC,
             nlam("h", Nat,
                  nlam("t", _list_nat(),
                       nlam("ih", NProp, _and(_prime(nvar("h")),
                                              nvar("ih"))))),
             nvar("l")))
    b.add_def("all_prime", to_de_brujin(npi("l", _list_nat(), NProp), []),
              to_de_brujin(all_prime_val, []))

    # exists_factors_list :
    #   forall n, 1 < n -> Exists l, product l = n /\ all_prime l
    spec_l = nlam("l", _list_nat(),
                  _and(_eq(_product(nvar("l")), nvar("n")),
                       _all_prime(nvar("l"))))
    ty = npi("n", Nat,
             nimp(_lt(_one(), nvar("n")), _exists_list(spec_l)))
    pred = nlam("n", Nat,
                nimp(_lt(_one(), nvar("n")), _exists_list(spec_l)))
    hn_ne_zero = nlam(
        "hn0", _eq(nvar("n"), Zero),
        napp(nconst("succ_ne_zero"), _one(),
             napp(nconst("le_zero"), _succ(_one()),
                  _subst(nlam("x", Nat, _le(_succ(_one()), nvar("x"))),
                         nvar("n"), Zero, nvar("hn0"), nvar("hn")))))
    pred_p = nlam("p", Nat,
                  _and(_prime(nvar("p")), _dvd(nvar("p"), nvar("n"))))
    prime_p = _and_left(_prime(nvar("p")), _dvd(nvar("p"), nvar("n")),
                        nvar("hp"))
    dvd_p_n = _and_right(_prime(nvar("p")), _dvd(nvar("p"), nvar("n")),
                         nvar("hp"))
    pred_k = nlam("k", Nat, _eq(nvar("n"), _mul(nvar("p"), nvar("k"))))
    k_ne_zero = nlam(
        "hk0", _eq(nvar("k"), Zero),
        napp(hn_ne_zero,
             _trans(nvar("n"), _mul(nvar("p"), nvar("k")), Zero,
                    nvar("hk"),
                    _cong(nlam("z", Nat, _mul(nvar("p"), nvar("z"))),
                          nvar("k"), Zero, nvar("hk0")))))
    k_dvd_n = _exists_intro(
        nlam("j", Nat, _eq(nvar("n"), _mul(nvar("k"), nvar("j")))),
        nvar("p"),
        _trans(nvar("n"), _mul(nvar("p"), nvar("k")),
               _mul(nvar("k"), nvar("p")), nvar("hk"),
               napp(nconst("mul_comm"), nvar("p"), nvar("k"))))
    k_le_n = napp(napp(napp(nconst("dvd_le"), nvar("k")), nvar("n")),
                  k_dvd_n, hn_ne_zero)
    h_pn = _trans(nvar("n"), _mul(nvar("p"), nvar("k")),
                  _mul(nvar("p"), nvar("n")), nvar("hk"),
                  _cong(nlam("z", Nat, _mul(nvar("p"), nvar("z"))),
                        nvar("k"), nvar("n"), nvar("hkn")))
    h_1n = _sym(_mul(_one(), nvar("n")), nvar("n"),
                napp(nconst("one_mul"), nvar("n")))
    h_eq = _trans(_mul(nvar("p"), nvar("n")), nvar("n"),
                  _mul(_one(), nvar("n")),
                  _sym(nvar("n"), _mul(nvar("p"), nvar("n")), h_pn), h_1n)
    k_ne_n = nlam(
        "hkn", _eq(nvar("k"), nvar("n")),
        napp(nconst("prime_ne_one"), nvar("p"), prime_p,
             napp(napp(napp(napp(nconst("mul_right_cancel"), nvar("p")),
                            _one()), nvar("n")), hn_ne_zero, h_eq)))
    k_lt_n = napp(napp(napp(nconst("lt_of_le_ne"), nvar("k")), nvar("n")),
                  k_le_n, k_ne_n)
    # k = 1 branch
    hk1 = _trans(nvar("n"), _mul(nvar("p"), nvar("k")),
                 _mul(nvar("p"), _one()), nvar("hk"),
                 _cong(nlam("z", Nat, _mul(nvar("p"), nvar("z"))),
                       nvar("k"), _one(), nvar("k_eq_one")))
    prod_one = _sym(nvar("n"), _mul(nvar("p"), _one()), hk1)
    all_one = _and_intro(_prime(nvar("p")), TrueC, prime_p,
                         nconst("True.intro"))
    wit_one = _exists_list_intro(
        spec_l, _cons(nvar("p"), _nil()),
        _and_intro(_eq(_product(_cons(nvar("p"), _nil())), nvar("n")),
                   _all_prime(_cons(nvar("p"), _nil())),
                   prod_one, all_one))
    # k <> 1 branch
    k_gt_one = napp(napp(napp(nconst("lt_of_le_ne"), _one()), nvar("k")),
                    napp(nconst("le_one_of_pos"), nvar("k"), k_ne_zero),
                    nlam("h1k", _eq(_one(), nvar("k")),
                         napp(nvar("k_ne_one"),
                              _sym(_one(), nvar("k"), nvar("h1k")))))
    from_H = napp(napp(napp(nvar("H"), nvar("k")), k_lt_n), k_gt_one)
    pred_l1 = nlam("l1", _list_nat(),
                   _and(_eq(_product(nvar("l1")), nvar("k")),
                        _all_prime(nvar("l1"))))
    prod_l1_k = _and_left(_eq(_product(nvar("l1")), nvar("k")),
                          _all_prime(nvar("l1")), nvar("hl1"))
    all_l1 = _and_right(_eq(_product(nvar("l1")), nvar("k")),
                        _all_prime(nvar("l1")), nvar("hl1"))
    prod_ne = _trans(_mul(nvar("p"), _product(nvar("l1"))),
                     _mul(nvar("p"), nvar("k")), nvar("n"),
                     _cong(nlam("z", Nat, _mul(nvar("p"), nvar("z"))),
                           _product(nvar("l1")), nvar("k"),
                           prod_l1_k),
                     _sym(nvar("n"), _mul(nvar("p"), nvar("k")), nvar("hk")))
    all_ne = _and_intro(_prime(nvar("p")), _all_prime(nvar("l1")),
                        prime_p, all_l1)
    wit_ne = _exists_list_intro(
        spec_l, _cons(nvar("p"), nvar("l1")),
        _and_intro(_eq(_product(_cons(nvar("p"), nvar("l1"))), nvar("n")),
                   _all_prime(_cons(nvar("p"), nvar("l1"))),
                   prod_ne, all_ne))
    k_body = _or_elim(
        _eq(nvar("k"), _one()), _not(_eq(nvar("k"), _one())),
        _exists_list(spec_l),
        nlam("k_eq_one", _eq(nvar("k"), _one()), wit_one),
        nlam("k_ne_one", _not(_eq(nvar("k"), _one())),
             _exists_list_elim(
                 pred_l1, _exists_list(spec_l),
                 wit_ne, from_H, w_name="l1", h_name="hl1")),
        napp(napp(nconst("eq_dec"), nvar("k")), _one()))
    k_elim = _exists_elim(
        pred_k, _exists_list(spec_l), k_body, dvd_p_n,
        w_name="k", h_name="hk")
    step = nlam(
        "n", Nat, nlam(
            "H", npi("m", Nat,
                     nimp(_lt(nvar("m"), nvar("n")),
                          napp(pred, nvar("m")))),
            nlam(
                "hn", _lt(_one(), nvar("n")),
                _exists_elim(
                    pred_p, _exists_list(spec_l), k_elim,
                    napp(napp(nconst("exists_prime_dvd"), nvar("n")),
                         nvar("hn")),
                    w_name="p", h_name="hp"))))
    val = nlam(
        "n", Nat,
        napp(napp(napp(nconst("strong_ind"), pred), step), nvar("n")))
    b.add_theorem("exists_factors_list", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # Subtype : a Type-valued Sigma  (A : Sort u) (P : A -> Prop) : Sort u
    U = level_param("u")
    subtype_intro = ntelescope(
        [("A", NSort(U), BinderInfo.IMPLICIT),
         ("P", npi("x", nvar("A"), NProp), BinderInfo.IMPLICIT),
         ("w", nvar("A"), BinderInfo.DEFAULT),
         ("h", napp(nvar("P"), nvar("w")), BinderInfo.DEFAULT)],
        napp(nconst("Subtype", U), nvar("A"), nvar("P")))
    declare_inductive(
        env, "Subtype", ("u",),
        [("A", to_de_brujin(NSort(U), [])),
         ("P", to_de_brujin(npi("x", nvar("A"), NProp), ["A"]))],
        [],
        [("Subtype.intro", to_de_brujin(subtype_intro, []))],
        U)

    # Subtype.witness : {A : Sort u} -> {P : A -> Prop} -> Subtype A P -> A
    witness_motive = nlam(
        "s", napp(nconst("Subtype", U), nvar("A"), nvar("P")), nvar("A"))
    witness_case = nlam(
        "w", nvar("A"),
        nlam("h", napp(nvar("P"), nvar("w")), nvar("w")))
    witness_body = napp(nconst("Subtype.rec", U, U), nvar("A"),
                        nvar("P"), witness_motive, witness_case, nvar("s"))
    witness_ty = npi(
        "A", NSort(U),
        npi("P", npi("x", nvar("A"), NProp),
            npi("s", napp(nconst("Subtype", U), nvar("A"), nvar("P")),
                nvar("A"))))
    witness_val = nlam(
        "A", NSort(U), nlam(
            "P", npi("x", nvar("A"), NProp),
            nlam("s", napp(nconst("Subtype", U), nvar("A"), nvar("P")),
                 witness_body)))
    b.add_def("Subtype.witness", to_de_brujin(witness_ty, []),
              to_de_brujin(witness_val, []), levels=("u",))

    # PrimeFactorList n := Subtype (List Nat)
    #   (fun l => product l = n /\ all_prime l)
    pfl_val = nlam(
        "n", Nat,
        napp(nconst("Subtype", U1), _list_nat(),
             nlam("l", _list_nat(),
                  _and(_eq(_product(nvar("l")), nvar("n")),
                       _all_prime(nvar("l"))))))
    b.add_def("PrimeFactorList",
              to_de_brujin(npi("n", Nat, NSort(U1)), []),
              to_de_brujin(pfl_val, []))

    # -- concrete primes, as local proof terms (not new declarations) -----
    hpd_two = napp(napp(nconst("exists_prime_dvd"), _num(2)),
                   napp(nconst("le_refl"), _num(2)))
    pred_two = nlam("p", Nat, _and(_prime(nvar("p")),
                                   _dvd(nvar("p"), _num(2))))
    prime_p2 = _and_left(_prime(nvar("__w")), _dvd(nvar("__w"), _num(2)),
                         nvar("__hw"))
    dvd_p_2 = _and_right(_prime(nvar("__w")), _dvd(nvar("__w"), _num(2)),
                         nvar("__hw"))
    p_le_2 = napp(napp(napp(nconst("dvd_le"), nvar("__w")), _num(2)),
                  dvd_p_2, napp(nconst("succ_ne_zero"), _num(1)))
    le_2_p = napp(nconst("prime_gt_one"), nvar("__w"), prime_p2)
    p_eq_2 = napp(napp(nconst("le_antisymm"), nvar("__w")), _num(2),
                  p_le_2, le_2_p)
    two_prime = _exists_elim(
        pred_two, _prime(_num(2)),
        _subst(nlam("z", Nat, _prime(nvar("z"))),
               nvar("__w"), _num(2), p_eq_2, prime_p2),
        hpd_two)

    hpd_three = napp(napp(nconst("exists_prime_dvd"), _num(3)),
                     napp(nconst("le_step"), _num(2), _num(2),
                          napp(nconst("le_refl"), _num(2))))
    pred_three = nlam("p", Nat, _and(_prime(nvar("p")),
                                     _dvd(nvar("p"), _num(3))))
    prime_p3 = _and_left(_prime(nvar("__w")), _dvd(nvar("__w"), _num(3)),
                         nvar("__hw"))
    dvd_p_3 = _and_right(_prime(nvar("__w")), _dvd(nvar("__w"), _num(3)),
                         nvar("__hw"))
    p_le_3 = napp(napp(napp(nconst("dvd_le"), nvar("__w")), _num(3)),
                  dvd_p_3, napp(nconst("succ_ne_zero"), _num(2)))
    le_2_p3 = napp(nconst("prime_gt_one"), nvar("__w"), prime_p3)
    p_eq_2_3 = napp(napp(nconst("le_antisymm"), nvar("__w")), _num(2),
                    nvar("hle"), le_2_p3)
    two_dvd_three = _subst(nlam("z", Nat, _dvd(nvar("z"), _num(3))),
                          nvar("__w"), _num(2), p_eq_2_3, dvd_p_3)
    le_2_3 = napp(nconst("le_step"), _num(2), _num(2),
                  napp(nconst("le_refl"), _num(2)))
    two_dvd_one = napp(
        napp(napp(napp(napp(nconst("dvd_sub"), _num(2)), _num(3)),
                  _num(2)),
             napp(nconst("prime_ne_zero"), _num(2), two_prime)),
        two_dvd_three,
        napp(nconst("dvd_refl"), _num(2)),
        le_2_3)
    two_eq_one = napp(nconst("dvd_one"), _num(2), two_dvd_one)
    not_two_three = nlam(
        "hle", _le(nvar("__w"), _num(2)),
        _false_elim(
            _prime(_num(3)),
            napp(nconst("prime_ne_one"), _num(2), two_prime, two_eq_one)))
    three_prime = _exists_elim(
        pred_three, _prime(_num(3)),
        _or_elim(_le(nvar("__w"), _num(2)), _eq(nvar("__w"), _num(3)),
                 _prime(_num(3)),
                 not_two_three,
                 nlam("hp3", _eq(nvar("__w"), _num(3)),
                      _subst(nlam("z", Nat, _prime(nvar("z"))),
                             nvar("__w"), _num(3), nvar("hp3"),
                             prime_p3)),
                 napp(napp(nconst("le_succ_cases"), nvar("__w")), _num(2),
                      p_le_3)),
        hpd_three)

    # factors_twelve : PrimeFactorList 12,  the witness 12 = 2 * 2 * 3
    l123 = _cons(_num(2), _cons(_num(2), _cons(_num(3), _nil())))
    pred_12 = nlam("l", _list_nat(),
                   _and(_eq(_product(nvar("l")), _num(12)),
                        _all_prime(nvar("l"))))
    all_123 = _and_intro(
        _prime(_num(2)),
        _and(_prime(_num(2)), _and(_prime(_num(3)), TrueC)),
        two_prime,
        _and_intro(_prime(_num(2)), _and(_prime(_num(3)), TrueC),
                   two_prime,
                   _and_intro(_prime(_num(3)), TrueC,
                              three_prime,
                              nconst("True.intro"))))
    wit_12 = napp(nconst("Subtype.intro", U1), _list_nat(), pred_12,
                  l123,
                  _and_intro(_eq(_product(l123), _num(12)),
                             _all_prime(l123),
                             _rfl(_product(l123)), all_123))
    b.add_def("factors_twelve",
              to_de_brujin(napp(nconst("PrimeFactorList"), _num(12)), []),
              to_de_brujin(wit_12, []))

    # factors_twelve_list : the witness really evaluates to [2, 2, 3]
    witness_12 = napp(nconst("Subtype.witness", U1), _list_nat(),
                      pred_12, nconst("factors_twelve"))
    b.add_theorem("factors_twelve_list",
                  to_de_brujin(_n_eq_list(witness_12, l123), []),
                  to_de_brujin(_rfl_list(l123), []))

# -- computable decision procedures and factorisation -------------------------
def _declare_factor_computable(env: Environment, b: TermBuilder) -> None:
    BitC = nconst("Bit")
    bit_zero = nconst("Bit.zero")
    bit_one = nconst("Bit.one")
    declare_inductive(
        env, "Bit", (), [], [],
        [("Bit.zero", to_de_brujin(nconst("Bit"), [])),
         ("Bit.one", to_de_brujin(nconst("Bit"), []))],
        level_one())

    def _list_nat():
        return napp(nconst("List", U1), Nat)

    def _nil():
        return napp(nconst("List.nil", U1), Nat)

    def _cons(h, t):
        return napp(nconst("List.cons", U1), Nat, h, t)

    def _bit_if(cond, ty, if_one, if_zero, level=level_one()):
        # Bit.rec takes the zero case first, then the one case
        return napp(nconst("Bit.rec", level), nlam("_b", BitC, ty),
                    if_zero, if_one, cond)

    # eq_bit : Nat -> Nat -> Bool
    eq_zero = nlam(
        "y", Nat,
        _nat_rec(nlam("_k", Nat, BitC), bit_one,
                 nlam("k", Nat, nlam("ih", BitC, bit_zero)),
                 nvar("y"), level=level_one()))
    eq_succ = nlam(
        "x", Nat, nlam(
            "ihx", npi("y", Nat, BitC),
            nlam("y", Nat,
                 _nat_rec(nlam("_k", Nat, BitC), bit_zero,
                          nlam("k", Nat,
                               nlam("ih", BitC, napp(nvar("ihx"), nvar("k")))),
                          nvar("y"), level=level_one()))))
    eq_bit_val = nlam(
        "x", Nat, nlam(
            "y", Nat,
            napp(_nat_rec(nlam("_x", Nat, npi("y", Nat, BitC)),
                          eq_zero, eq_succ, nvar("x"), level=level_one()),
                 nvar("y"))))
    b.add_def("eq_bit", to_de_brujin(npi("x", Nat, npi("y", Nat, BitC)), []),
              to_de_brujin(eq_bit_val, []))

    # le_bit : Nat -> Nat -> Bool
    le_zero = nlam("y", Nat, bit_one)
    le_succ = nlam(
        "x", Nat, nlam(
            "ihx", npi("y", Nat, BitC),
            nlam("y", Nat,
                 _nat_rec(nlam("_k", Nat, BitC), bit_zero,
                          nlam("k", Nat,
                               nlam("ih", BitC, napp(nvar("ihx"), nvar("k")))),
                          nvar("y"), level=level_one()))))
    le_bit_val = nlam(
        "x", Nat, nlam(
            "y", Nat,
            napp(_nat_rec(nlam("_x", Nat, npi("y", Nat, BitC)),
                          le_zero, le_succ, nvar("x"), level=level_one()),
                 nvar("y"))))
    b.add_def("le_bit", to_de_brujin(npi("x", Nat, npi("y", Nat, BitC)), []),
              to_de_brujin(le_bit_val, []))

    # and_bit / or_bit
    and_bit_val = nlam(
        "x", BitC, nlam(
            "y", BitC,
            _bit_if(nvar("x"), BitC, nvar("y"), bit_zero)))
    b.add_def("and_bit",
              to_de_brujin(npi("x", BitC, npi("y", BitC, BitC)), []),
              to_de_brujin(and_bit_val, []))
    or_bit_val = nlam(
        "x", BitC, nlam(
            "y", BitC,
            _bit_if(nvar("x"), BitC, bit_one, nvar("y"))))
    b.add_def("or_bit",
              to_de_brujin(npi("x", BitC, npi("y", BitC, BitC)), []),
              to_de_brujin(or_bit_val, []))

    # lt_bit a b := le_bit (succ a) b
    lt_bit_val = nlam(
        "a", Nat, nlam(
            "b", Nat, napp(napp(nconst("le_bit"), _succ(nvar("a"))),
                           nvar("b"))))
    b.add_def("lt_bit", to_de_brujin(npi("a", Nat, npi("b", Nat, BitC)), []),
              to_de_brujin(lt_bit_val, []))

    # search_mul m d bound : is there k <= bound with m = d * k?
    search_mul_val = nlam(
        "m", Nat, nlam(
            "d", Nat, nlam(
                "bound", Nat,
                _nat_rec(
                    nlam("_k", Nat, BitC),
                    napp(napp(nconst("eq_bit"), nvar("m")), Zero),
                    nlam("k", Nat, nlam(
                        "ih", BitC,
                        napp(napp(nconst("or_bit"),
                                  napp(napp(nconst("eq_bit"), nvar("m")),
                                       _mul(nvar("d"), _succ(nvar("k"))))),
                             nvar("ih")))),
                    nvar("bound"), level=level_one()))))
    b.add_def("search_mul",
              to_de_brujin(npi("m", Nat, npi("d", Nat, npi("bound", Nat,
                                                          BitC))), []),
              to_de_brujin(search_mul_val, []))

    # dvd_bit m d : does d divide m?
    dvd_bit_val = nlam(
        "m", Nat, nlam(
            "d", Nat, napp(napp(napp(nconst("search_mul"), nvar("m")),
                                nvar("d")), nvar("m"))))
    b.add_def("dvd_bit",
              to_de_brujin(npi("m", Nat, npi("d", Nat, BitC)), []),
              to_de_brujin(dvd_bit_val, []))

    # least_from m fuel d : least divisor of m in [d, d + fuel), scanning up
    # (returns at the first hit, so the recursive call is not evaluated)
    least_step = nlam(
        "f", Nat, nlam(
            "ih", npi("d", Nat, Nat),
            nlam(
                "d", Nat,
                _bit_if(
                    napp(napp(nconst("and_bit"),
                              napp(napp(nconst("lt_bit"), _one()),
                                   nvar("d"))),
                         napp(napp(nconst("dvd_bit"), nvar("m")),
                              nvar("d"))),
                    Nat, nvar("d"), napp(nvar("ih"), _succ(nvar("d")))))))
    least_from_val = nlam(
        "m", Nat, nlam(
            "fuel", Nat, nlam(
                "d", Nat,
                napp(_nat_rec(nlam("_f", Nat, npi("d", Nat, Nat)),
                              nlam("d", Nat, Zero), least_step,
                              nvar("fuel"), level=level_one()),
                     nvar("d")))))
    b.add_def("least_from",
              to_de_brujin(npi("m", Nat, npi("fuel", Nat, npi("d", Nat,
                                                              Nat))), []),
              to_de_brujin(least_from_val, []))

    least_div_val = nlam(
        "m", Nat, napp(napp(nconst("least_from"), nvar("m")), nvar("m"),
                       _succ(_one())))
    b.add_def("least_div", to_de_brujin(npi("m", Nat, Nat), []),
              to_de_brujin(least_div_val, []))

    # cofactor_aux m d bound : least k <= bound with m = d * k
    cof_step = nlam(
        "k", Nat, nlam(
            "ih", Nat,
            _bit_if(
                napp(napp(nconst("eq_bit"), nvar("m")),
                     _mul(nvar("d"), _succ(nvar("k")))), Nat,
                _succ(nvar("k")), nvar("ih"))))
    cofactor_aux_val = nlam(
        "m", Nat, nlam(
            "d", Nat, nlam(
                "bound", Nat,
                _nat_rec(nlam("_k", Nat, Nat), Zero, cof_step,
                         nvar("bound"), level=level_one()))))
    b.add_def("cofactor_aux",
              to_de_brujin(npi("m", Nat, npi("d", Nat, npi("bound", Nat,
                                                          Nat))), []),
              to_de_brujin(cofactor_aux_val, []))

    cofactor_val = nlam(
        "m", Nat, nlam(
            "d", Nat,
            napp(napp(nconst("cofactor_aux"), nvar("m")), nvar("d"),
                 nvar("m"))))
    b.add_def("cofactor",
              to_de_brujin(npi("m", Nat, npi("d", Nat, Nat)), []),
              to_de_brujin(cofactor_val, []))

    # factor_fuel fuel m : trial-division factorial, with explicit fuel
    # the two let-bindings are substituted by hand below
    dv = napp(nconst("least_div"), nvar("m"))
    cf = napp(napp(nconst("cofactor"), nvar("m")), dv)
    # force the divisor and the cofactor to numerals before the recursive
    # call: without sharing in the reducer, an unevaluated argument would be
    # recomputed at every occurrence
    force_list_succ = nlam(
        "k", Nat,
        nlam("_ih", _list_nat(),
             _cons(_succ(nvar("dv")), napp(nvar("ih"), _succ(nvar("k"))))))
    factor_step = nlam(
        "f", Nat, nlam(
            "ih", npi("m", Nat, _list_nat()),
            nlam(
                "m", Nat,
                _bit_if(
                    napp(napp(nconst("le_bit"), nvar("m")), _one()),
                    _list_nat(),
                    _nil(),
                    _nat_rec(
                        nlam("_d", Nat, _list_nat()), _nil(),
                        nlam("dv", Nat, nlam(
                            "_ihd", _list_nat(),
                            _nat_rec(
                                nlam("_k", Nat, _list_nat()), _nil(),
                                force_list_succ,
                                napp(napp(nconst("cofactor"), nvar("m")),
                                     _succ(nvar("dv"))),
                                level=level_one()))),
                        napp(nconst("least_div"), nvar("m")),
                        level=level_one())))))
    factor_fuel_val = nlam(
        "fuel", Nat, nlam(
            "m", Nat,
            napp(_nat_rec(nlam("_f", Nat, npi("m", Nat, _list_nat())),
                          nlam("m", Nat, _nil()), factor_step,
                          nvar("fuel"), level=level_one()),
                 nvar("m"))))
    b.add_def("factor_fuel",
              to_de_brujin(npi("fuel", Nat, npi("m", Nat, _list_nat())), []),
              to_de_brujin(factor_fuel_val, []))

    factor_val = nlam(
        "n", Nat, napp(napp(nconst("factor_fuel"), nvar("n")), nvar("n")))
    b.add_def("factor", to_de_brujin(npi("n", Nat, _list_nat()), []),
              to_de_brujin(factor_val, []))
# -- prime factorisations -----------------------------------------------------
def _declare_factors(env: Environment, b: TermBuilder) -> None:
    def _factors(x):
        return napp(nconst("Factors"), x)

    # Factors n : Prop, the inductive "n is a product of primes"
    one_ctor = ntelescope([], _factors(_one()))
    mul_ctor = ntelescope(
        [("p", Nat, BinderInfo.DEFAULT),
         ("m", Nat, BinderInfo.DEFAULT),
         ("hp", napp(nconst("Prime"), nvar("p")), BinderInfo.DEFAULT),
         ("hf", _factors(nvar("m")), BinderInfo.DEFAULT)],
        _factors(_mul(nvar("p"), nvar("m"))))
    declare_inductive(
        env, "Factors", (), [],
        [("n", to_de_brujin(Nat, []))],
        [("Factors.one", to_de_brujin(one_ctor, [])),
         ("Factors.mul", to_de_brujin(mul_ctor, []))],
        level_zero())

    # factors_of_prime : forall p, Prime p -> Factors p
    ty = npi("p", Nat,
             nimp(napp(nconst("Prime"), nvar("p")),
                  _factors(nvar("p"))))
    val = nlam(
        "p", Nat, nlam(
            "hp", napp(nconst("Prime"), nvar("p")),
            napp(nconst("Factors.mul"), nvar("p"), _one(), nvar("hp"),
                 nconst("Factors.one"))))
    b.add_theorem("factors_of_prime", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # factors_ne_zero : forall n, Factors n -> Not (n = 0)
    ty = npi("n", Nat,
             nimp(_factors(nvar("n")),
                  _not(_eq(nvar("n"), Zero))))
    motive = nlam("n", Nat,
                  nlam("t", _factors(nvar("n")),
                       _not(_eq(nvar("n"), Zero))))
    case_one = napp(nconst("succ_ne_zero"), Zero)
    ih = _not(_eq(nvar("m"), Zero))
    case_mul = nlam(
        "p", Nat, nlam(
            "m", Nat, nlam(
                "hp", napp(nconst("Prime"), nvar("p")), nlam(
                    "hf", _factors(nvar("m")), nlam(
                        "ihf", ih,
                        napp(napp(napp(nconst("mul_ne_zero"),
                                       nvar("p")), nvar("m")),
                             napp(nconst("prime_ne_zero"), nvar("p"),
                                  nvar("hp")), nvar("ihf")))))))
    rec0 = napp(nconst("Factors.rec"), motive)
    rec1 = napp(rec0, case_one)
    rec2 = napp(rec1, case_mul)
    rec3 = napp(rec2, nvar("n"))
    val = nlam("n", Nat,
               nlam("h", _factors(nvar("n")), napp(rec3, nvar("h"))))
    b.add_theorem("factors_ne_zero", to_de_brujin(ty, []),
                  to_de_brujin(val, []))


    # exists_factors : forall n, 1 < n -> Factors n
    ty = npi("n", Nat, nimp(_lt(_one(), nvar("n")), _factors(nvar("n"))))
    pred = nlam("n", Nat,
                nimp(_lt(_one(), nvar("n")), _factors(nvar("n"))))
    hn_ne_zero = nlam(
        "hn0", _eq(nvar("n"), Zero),
        napp(nconst("succ_ne_zero"), _one(),
             napp(nconst("le_zero"), _succ(_one()),
                  _subst(nlam("x", Nat, _le(_succ(_one()), nvar("x"))),
                         nvar("n"), Zero, nvar("hn0"), nvar("hn")))))
    pred_p = nlam("p", Nat,
                  _and(napp(nconst("Prime"), nvar("p")),
                       _dvd(nvar("p"), nvar("n"))))
    prime_p = _and_left(napp(nconst("Prime"), nvar("p")),
                        _dvd(nvar("p"), nvar("n")), nvar("hp"))
    dvd_p_n = _and_right(napp(nconst("Prime"), nvar("p")),
                         _dvd(nvar("p"), nvar("n")), nvar("hp"))
    p_ne_zero = napp(nconst("prime_ne_zero"), nvar("p"), prime_p)
    # p = succ pp
    pred_pp = nlam("q", Nat, _eq(nvar("p"), _succ(nvar("q"))))
    pp_ne_zero = nlam(
        "hpp0", _eq(nvar("pp"), Zero),
        napp(nconst("prime_ne_one"), nvar("p"), prime_p,
             _trans(nvar("p"), _succ(nvar("pp")), _one(), nvar("hp_eq"),
                    _cong(nlam("z", Nat, _succ(nvar("z"))),
                          nvar("pp"), Zero, nvar("hpp0")))))
    # n = p * k
    pred_k = nlam("k", Nat, _eq(nvar("n"), _mul(nvar("p"), nvar("k"))))
    k_ne_zero = nlam(
        "hk0", _eq(nvar("k"), Zero),
        napp(hn_ne_zero,
             _trans(nvar("n"), _mul(nvar("p"), nvar("k")), Zero,
                    nvar("hk"),
                    _cong(nlam("z", Nat, _mul(nvar("p"), nvar("z"))),
                          nvar("k"), Zero, nvar("hk0")))))
    le_k_add = napp(nconst("le_add_left"), _mul(nvar("pp"), nvar("k")),
                    nvar("k"))
    le_k_mul_succ = _subst(
        nlam("z", Nat, _le(nvar("k"), nvar("z"))),
        _add(_mul(nvar("pp"), nvar("k")), nvar("k")),
        _mul(_succ(nvar("pp")), nvar("k")),
        _sym(_mul(_succ(nvar("pp")), nvar("k")),
             _add(_mul(nvar("pp"), nvar("k")), nvar("k")),
             napp(nconst("succ_mul"), nvar("pp"), nvar("k"))),
        le_k_add)
    h_succ_p = _cong(nlam("z", Nat, _mul(nvar("z"), nvar("k"))),
                     _succ(nvar("pp")), nvar("p"),
                     _sym(nvar("p"), _succ(nvar("pp")), nvar("hp_eq")))
    k_le_pk = _subst(nlam("z", Nat, _le(nvar("k"), nvar("z"))),
                     _mul(_succ(nvar("pp")), nvar("k")),
                     _mul(nvar("p"), nvar("k")), h_succ_p,
                     le_k_mul_succ)
    k_le_n = _subst(nlam("z", Nat, _le(nvar("k"), nvar("z"))),
                    _mul(nvar("p"), nvar("k")), nvar("n"),
                    _sym(nvar("n"), _mul(nvar("p"), nvar("k")),
                         nvar("hk")),
                    k_le_pk)
    h1 = _trans(nvar("n"), _mul(nvar("p"), nvar("k")),
                _mul(nvar("p"), nvar("n")), nvar("hk"),
                _cong(nlam("z", Nat, _mul(nvar("p"), nvar("z"))),
                      nvar("k"), nvar("n"), nvar("hkn")))
    h_pn = _cong(nlam("z", Nat, _mul(nvar("z"), nvar("n"))),
                 nvar("p"), _succ(nvar("pp")), nvar("hp_eq"))
    h2 = _trans(
        _add(_mul(nvar("pp"), nvar("n")), nvar("n")),
        _mul(_succ(nvar("pp")), nvar("n")), nvar("n"),
        _sym(_mul(_succ(nvar("pp")), nvar("n")),
             _add(_mul(nvar("pp"), nvar("n")), nvar("n")),
             napp(nconst("succ_mul"), nvar("pp"), nvar("n"))),
        _trans(_mul(_succ(nvar("pp")), nvar("n")),
               _mul(nvar("p"), nvar("n")), nvar("n"),
               _sym(_mul(nvar("p"), nvar("n")),
                    _mul(_succ(nvar("pp")), nvar("n")), h_pn),
               _sym(nvar("n"), _mul(nvar("p"), nvar("n")), h1)))
    h3 = _trans(_add(nvar("n"), _mul(nvar("pp"), nvar("n"))),
                _add(_mul(nvar("pp"), nvar("n")), nvar("n")),
                _add(nvar("n"), Zero),
                napp(nconst("add_comm"), nvar("n"),
                     _mul(nvar("pp"), nvar("n"))),
                _trans(_add(_mul(nvar("pp"), nvar("n")), nvar("n")),
                       nvar("n"), _add(nvar("n"), Zero),
                       h2, _sym(_add(nvar("n"), Zero), nvar("n"),
                               napp(nconst("add_zero"), nvar("n")))))
    h4 = napp(napp(napp(napp(nconst("add_left_cancel"), nvar("n")),
                       _mul(nvar("pp"), nvar("n"))), Zero), h3)
    k_ne_n = nlam(
        "hkn", _eq(nvar("k"), nvar("n")),
        _or_elim(
            _eq(nvar("pp"), Zero), _eq(nvar("n"), Zero), FalseC,
            nlam("hpp0", _eq(nvar("pp"), Zero),
                 napp(nconst("prime_ne_one"), nvar("p"), prime_p,
                      _trans(nvar("p"), _succ(nvar("pp")), _one(),
                             nvar("hp_eq"),
                             _cong(nlam("z", Nat, _succ(nvar("z"))),
                                   nvar("pp"), Zero, nvar("hpp0"))))),
            nlam("hn0", _eq(nvar("n"), Zero), napp(hn_ne_zero, nvar("hn0"))),
            napp(napp(nconst("mul_eq_zero"), nvar("pp")), nvar("n"), h4)))
    k_lt_n = napp(napp(napp(nconst("lt_of_le_ne"), nvar("k")), nvar("n")),
                  k_le_n, k_ne_n)
    factors_one = _subst(
        nlam("z", Nat, _factors(nvar("z"))),
        _one(), nvar("k"),
        _sym(nvar("k"), _one(), nvar("k_eq_one")),
        nconst("Factors.one"))
    lt_1_k = napp(napp(napp(nconst("lt_of_le_ne"), _one()), nvar("k")),
                  napp(nconst("le_one_of_pos"), nvar("k"), k_ne_zero),
                  nlam("h1k", _eq(_one(), nvar("k")),
                       napp(nvar("k_ne_one"),
                            _sym(_one(), nvar("k"), nvar("h1k")))))
    factors_k_h = napp(napp(napp(nvar("H"), nvar("k")), k_lt_n), lt_1_k)
    factors_k = _or_elim(
        _eq(nvar("k"), _one()), _not(_eq(nvar("k"), _one())),
        _factors(nvar("k")),
        nlam("k_eq_one", _eq(nvar("k"), _one()), factors_one),
        nlam("k_ne_one", _not(_eq(nvar("k"), _one())), factors_k_h),
        napp(napp(nconst("eq_dec"), nvar("k")), _one()))
    factors_pk = napp(nconst("Factors.mul"), nvar("p"), nvar("k"),
                      prime_p, factors_k)
    factors_n = _subst(nlam("z", Nat, _factors(nvar("z"))),
                       _mul(nvar("p"), nvar("k")), nvar("n"),
                       _sym(nvar("n"), _mul(nvar("p"), nvar("k")),
                            nvar("hk")),
                       factors_pk)
    pp_body = _exists_elim(pred_pp, _factors(nvar("n")), factors_n,
                           nvar("hpp"), w_name="pp", h_name="hp_eq")
    p_zero = nlam(
        "hp0", _eq(nvar("p"), Zero),
        _false_elim(_factors(nvar("n")), napp(p_ne_zero, nvar("hp0"))))
    k_body = _or_elim(
        _eq(nvar("p"), Zero), _exists(pred_pp), _factors(nvar("n")),
        p_zero, nlam("hpp", _exists(pred_pp), pp_body),
        _nat_cases(nvar("p")))
    n_body = _exists_elim(pred_k, _factors(nvar("n")), k_body, dvd_p_n,
                          w_name="k", h_name="hk")
    step = nlam(
        "n", Nat, nlam(
            "H", npi("m", Nat,
                     nimp(_lt(nvar("m"), nvar("n")),
                          napp(pred, nvar("m")))),
            nlam(
                "hn", _lt(_one(), nvar("n")),
                _exists_elim(
                    pred_p, _factors(nvar("n")), n_body,
                    napp(napp(nconst("exists_prime_dvd"), nvar("n")),
                         nvar("hn")),
                    w_name="p", h_name="hp"))))
    val = nlam(
        "n", Nat,
        napp(napp(napp(nconst("strong_ind"), pred), step), nvar("n")))
    b.add_theorem("exists_factors", to_de_brujin(ty, []),
                  to_de_brujin(val, []))


def _declare_small_primes(env: Environment, b: TermBuilder) -> None:
    def _num(n):
        r = Zero
        for _ in range(n):
            r = _succ(r)
        return r

    # prime_two : Prime 2
    hpd_two = napp(napp(nconst("exists_prime_dvd"), _num(2)),
                   napp(nconst("le_refl"), _num(2)))
    pred_two = nlam("p", Nat,
                    _and(napp(nconst("Prime"), nvar("p")),
                         _dvd(nvar("p"), _num(2))))
    prime_p2 = _and_left(napp(nconst("Prime"), nvar("__w")),
                         _dvd(nvar("__w"), _num(2)), nvar("__hw"))
    dvd_p_2 = _and_right(napp(nconst("Prime"), nvar("__w")),
                         _dvd(nvar("__w"), _num(2)), nvar("__hw"))
    p_le_2 = napp(napp(napp(nconst("dvd_le"), nvar("__w")), _num(2)),
                  dvd_p_2, napp(nconst("succ_ne_zero"), _num(1)))
    le_2_p = napp(nconst("prime_gt_one"), nvar("__w"), prime_p2)
    p_eq_2 = napp(napp(nconst("le_antisymm"), nvar("__w")), _num(2),
                  p_le_2, le_2_p)
    prime_two_val = _exists_elim(
        pred_two, napp(nconst("Prime"), _num(2)),
        _subst(nlam("z", Nat, napp(nconst("Prime"), nvar("z"))),
               nvar("__w"), _num(2), p_eq_2, prime_p2),
        hpd_two)
    b.add_theorem("prime_two",
                  to_de_brujin(napp(nconst("Prime"), _num(2)), []),
                  to_de_brujin(prime_two_val, []))

    # prime_three : Prime 3  (a prime divisor of 3 is 2 or 3; 2 | 3 is absurd)
    hpd_three = napp(napp(nconst("exists_prime_dvd"), _num(3)),
                     napp(nconst("le_step"), _num(2), _num(2),
                          napp(nconst("le_refl"), _num(2))))
    pred_three = nlam("p", Nat,
                      _and(napp(nconst("Prime"), nvar("p")),
                           _dvd(nvar("p"), _num(3))))
    prime_p3 = _and_left(napp(nconst("Prime"), nvar("__w")),
                         _dvd(nvar("__w"), _num(3)), nvar("__hw"))
    dvd_p_3 = _and_right(napp(nconst("Prime"), nvar("__w")),
                         _dvd(nvar("__w"), _num(3)), nvar("__hw"))
    p_le_3 = napp(napp(napp(nconst("dvd_le"), nvar("__w")), _num(3)),
                  dvd_p_3, napp(nconst("succ_ne_zero"), _num(2)))
    le_2_p3 = napp(nconst("prime_gt_one"), nvar("__w"), prime_p3)
    p_eq_2 = napp(napp(nconst("le_antisymm"), nvar("__w")), _num(2),
                  nvar("hle"), le_2_p3)
    two_dvd_three = _subst(nlam("z", Nat, _dvd(nvar("z"), _num(3))),
                          nvar("__w"), _num(2), p_eq_2, dvd_p_3)
    le_2_3 = napp(nconst("le_step"), _num(2), _num(2),
                  napp(nconst("le_refl"), _num(2)))
    two_dvd_one = napp(
        napp(napp(napp(napp(nconst("dvd_sub"), _num(2)), _num(3)),
                  _num(2)),
             napp(nconst("prime_ne_zero"), _num(2), nconst("prime_two"))),
        two_dvd_three,
        napp(nconst("dvd_refl"), _num(2)),
        le_2_3)
    two_eq_one = napp(nconst("dvd_one"), _num(2), two_dvd_one)
    branch_two = nlam(
        "hle", _le(nvar("__w"), _num(2)),
        _false_elim(
            napp(nconst("Prime"), _num(3)),
            napp(nconst("prime_ne_one"), _num(2), nconst("prime_two"),
                 two_eq_one)))
    branch_three = nlam(
        "hp3", _eq(nvar("__w"), _num(3)),
        _subst(nlam("z", Nat, napp(nconst("Prime"), nvar("z"))),
               nvar("__w"), _num(3), nvar("hp3"), prime_p3))
    prime_three_val = _exists_elim(
        pred_three, napp(nconst("Prime"), _num(3)),
        _or_elim(_le(nvar("__w"), _num(2)), _eq(nvar("__w"), _num(3)),
                 napp(nconst("Prime"), _num(3)),
                 branch_two, branch_three,
                 napp(napp(nconst("le_succ_cases"), nvar("__w")), _num(2),
                      p_le_3)),
        hpd_three)
    b.add_theorem("prime_three",
                  to_de_brujin(napp(nconst("Prime"), _num(3)), []),
                  to_de_brujin(prime_three_val, []))


# -- computable decision procedures and factorisation -------------------------
def _declare_factor_computable(env: Environment, b: TermBuilder) -> None:
    BitC = nconst("Bit")
    bit_zero = nconst("Bit.zero")
    bit_one = nconst("Bit.one")
    declare_inductive(
        env, "Bit", (), [], [],
        [("Bit.zero", to_de_brujin(nconst("Bit"), [])),
         ("Bit.one", to_de_brujin(nconst("Bit"), []))],
        level_one())

    def _list_nat():
        return napp(nconst("List", U1), Nat)

    def _nil():
        return napp(nconst("List.nil", U1), Nat)

    def _cons(h, t):
        return napp(nconst("List.cons", U1), Nat, h, t)

    def _bit_if(cond, ty, if_one, if_zero, level=level_one()):
        # Bit.rec takes the zero case first, then the one case
        return napp(nconst("Bit.rec", level), nlam("_b", BitC, ty),
                    if_zero, if_one, cond)

    # eq_bit : Nat -> Nat -> Bool
    eq_zero = nlam(
        "y", Nat,
        _nat_rec(nlam("_k", Nat, BitC), bit_one,
                 nlam("k", Nat, nlam("ih", BitC, bit_zero)),
                 nvar("y"), level=level_one()))
    eq_succ = nlam(
        "x", Nat, nlam(
            "ihx", npi("y", Nat, BitC),
            nlam("y", Nat,
                 _nat_rec(nlam("_k", Nat, BitC), bit_zero,
                          nlam("k", Nat,
                               nlam("ih", BitC, napp(nvar("ihx"), nvar("k")))),
                          nvar("y"), level=level_one()))))
    eq_bit_val = nlam(
        "x", Nat, nlam(
            "y", Nat,
            napp(_nat_rec(nlam("_x", Nat, npi("y", Nat, BitC)),
                          eq_zero, eq_succ, nvar("x"), level=level_one()),
                 nvar("y"))))
    b.add_def("eq_bit", to_de_brujin(npi("x", Nat, npi("y", Nat, BitC)), []),
              to_de_brujin(eq_bit_val, []))

    # le_bit : Nat -> Nat -> Bool
    le_zero = nlam("y", Nat, bit_one)
    le_succ = nlam(
        "x", Nat, nlam(
            "ihx", npi("y", Nat, BitC),
            nlam("y", Nat,
                 _nat_rec(nlam("_k", Nat, BitC), bit_zero,
                          nlam("k", Nat,
                               nlam("ih", BitC, napp(nvar("ihx"), nvar("k")))),
                          nvar("y"), level=level_one()))))
    le_bit_val = nlam(
        "x", Nat, nlam(
            "y", Nat,
            napp(_nat_rec(nlam("_x", Nat, npi("y", Nat, BitC)),
                          le_zero, le_succ, nvar("x"), level=level_one()),
                 nvar("y"))))
    b.add_def("le_bit", to_de_brujin(npi("x", Nat, npi("y", Nat, BitC)), []),
              to_de_brujin(le_bit_val, []))

    # and_bit / or_bit
    and_bit_val = nlam(
        "x", BitC, nlam(
            "y", BitC,
            _bit_if(nvar("x"), BitC, nvar("y"), bit_zero)))
    b.add_def("and_bit",
              to_de_brujin(npi("x", BitC, npi("y", BitC, BitC)), []),
              to_de_brujin(and_bit_val, []))
    or_bit_val = nlam(
        "x", BitC, nlam(
            "y", BitC,
            _bit_if(nvar("x"), BitC, bit_one, nvar("y"))))
    b.add_def("or_bit",
              to_de_brujin(npi("x", BitC, npi("y", BitC, BitC)), []),
              to_de_brujin(or_bit_val, []))

    # lt_bit a b := le_bit (succ a) b
    lt_bit_val = nlam(
        "a", Nat, nlam(
            "b", Nat, napp(napp(nconst("le_bit"), _succ(nvar("a"))),
                           nvar("b"))))
    b.add_def("lt_bit", to_de_brujin(npi("a", Nat, npi("b", Nat, BitC)), []),
              to_de_brujin(lt_bit_val, []))

    # search_mul m d bound : is there k <= bound with m = d * k?
    search_mul_val = nlam(
        "m", Nat, nlam(
            "d", Nat, nlam(
                "bound", Nat,
                _nat_rec(
                    nlam("_k", Nat, BitC),
                    napp(napp(nconst("eq_bit"), nvar("m")), Zero),
                    nlam("k", Nat, nlam(
                        "ih", BitC,
                        napp(napp(nconst("or_bit"),
                                  napp(napp(nconst("eq_bit"), nvar("m")),
                                       _mul(nvar("d"), _succ(nvar("k"))))),
                             nvar("ih")))),
                    nvar("bound"), level=level_one()))))
    b.add_def("search_mul",
              to_de_brujin(npi("m", Nat, npi("d", Nat, npi("bound", Nat,
                                                          BitC))), []),
              to_de_brujin(search_mul_val, []))

    # dvd_bit m d : does d divide m?
    dvd_bit_val = nlam(
        "m", Nat, nlam(
            "d", Nat, napp(napp(napp(nconst("search_mul"), nvar("m")),
                                nvar("d")), nvar("m"))))
    b.add_def("dvd_bit",
              to_de_brujin(npi("m", Nat, npi("d", Nat, BitC)), []),
              to_de_brujin(dvd_bit_val, []))

    # least_from m fuel d : least divisor of m in [d, d + fuel), scanning up
    # (returns at the first hit, so the recursive call is not evaluated)
    least_step = nlam(
        "f", Nat, nlam(
            "ih", npi("d", Nat, Nat),
            nlam(
                "d", Nat,
                _bit_if(
                    napp(napp(nconst("and_bit"),
                              napp(napp(nconst("lt_bit"), _one()),
                                   nvar("d"))),
                         napp(napp(nconst("dvd_bit"), nvar("m")),
                              nvar("d"))),
                    Nat, nvar("d"), napp(nvar("ih"), _succ(nvar("d")))))))
    least_from_val = nlam(
        "m", Nat, nlam(
            "fuel", Nat, nlam(
                "d", Nat,
                napp(_nat_rec(nlam("_f", Nat, npi("d", Nat, Nat)),
                              nlam("d", Nat, Zero), least_step,
                              nvar("fuel"), level=level_one()),
                     nvar("d")))))
    b.add_def("least_from",
              to_de_brujin(npi("m", Nat, npi("fuel", Nat, npi("d", Nat,
                                                              Nat))), []),
              to_de_brujin(least_from_val, []))

    least_div_val = nlam(
        "m", Nat, napp(napp(nconst("least_from"), nvar("m")), nvar("m"),
                       _succ(_one())))
    b.add_def("least_div", to_de_brujin(npi("m", Nat, Nat), []),
              to_de_brujin(least_div_val, []))

    # cofactor_aux m d bound : least k <= bound with m = d * k
    cof_step = nlam(
        "k", Nat, nlam(
            "ih", Nat,
            _bit_if(
                napp(napp(nconst("eq_bit"), nvar("m")),
                     _mul(nvar("d"), _succ(nvar("k")))), Nat,
                _succ(nvar("k")), nvar("ih"))))
    cofactor_aux_val = nlam(
        "m", Nat, nlam(
            "d", Nat, nlam(
                "bound", Nat,
                _nat_rec(nlam("_k", Nat, Nat), Zero, cof_step,
                         nvar("bound"), level=level_one()))))
    b.add_def("cofactor_aux",
              to_de_brujin(npi("m", Nat, npi("d", Nat, npi("bound", Nat,
                                                          Nat))), []),
              to_de_brujin(cofactor_aux_val, []))

    cofactor_val = nlam(
        "m", Nat, nlam(
            "d", Nat,
            napp(napp(nconst("cofactor_aux"), nvar("m")), nvar("d"),
                 nvar("m"))))
    b.add_def("cofactor",
              to_de_brujin(npi("m", Nat, npi("d", Nat, Nat)), []),
              to_de_brujin(cofactor_val, []))

    # factor_fuel fuel m : trial-division factorial, with explicit fuel
    # the two let-bindings are substituted by hand below
    dv = napp(nconst("least_div"), nvar("m"))
    cf = napp(napp(nconst("cofactor"), nvar("m")), dv)
    # force the divisor and the cofactor to numerals before the recursive
    # call: without sharing in the reducer, an unevaluated argument would be
    # recomputed at every occurrence
    force_list_succ = nlam(
        "k", Nat,
        nlam("_ih", _list_nat(),
             _cons(_succ(nvar("dv")), napp(nvar("ih"), _succ(nvar("k"))))))
    factor_step = nlam(
        "f", Nat, nlam(
            "ih", npi("m", Nat, _list_nat()),
            nlam(
                "m", Nat,
                _bit_if(
                    napp(napp(nconst("le_bit"), nvar("m")), _one()),
                    _list_nat(),
                    _nil(),
                    _nat_rec(
                        nlam("_d", Nat, _list_nat()), _nil(),
                        nlam("dv", Nat, nlam(
                            "_ihd", _list_nat(),
                            _nat_rec(
                                nlam("_k", Nat, _list_nat()), _nil(),
                                force_list_succ,
                                napp(napp(nconst("cofactor"), nvar("m")),
                                     _succ(nvar("dv"))),
                                level=level_one()))),
                        napp(nconst("least_div"), nvar("m")),
                        level=level_one())))))
    factor_fuel_val = nlam(
        "fuel", Nat, nlam(
            "m", Nat,
            napp(_nat_rec(nlam("_f", Nat, npi("m", Nat, _list_nat())),
                          nlam("m", Nat, _nil()), factor_step,
                          nvar("fuel"), level=level_one()),
                 nvar("m"))))
    b.add_def("factor_fuel",
              to_de_brujin(npi("fuel", Nat, npi("m", Nat, _list_nat())), []),
              to_de_brujin(factor_fuel_val, []))

    factor_val = nlam(
        "n", Nat, napp(napp(nconst("factor_fuel"), nvar("n")), nvar("n")))
    b.add_def("factor", to_de_brujin(npi("n", Nat, _list_nat()), []),
              to_de_brujin(factor_val, []))

def _declare_factor_specs(env: Environment, b: TermBuilder) -> None:
    BitC = nconst("Bit")
    bit_zero = nconst("Bit.zero")
    bit_one = nconst("Bit.one")

    def _neq_bit(x, y):
        return napp(nconst("Eq", U1), BitC, x, y)

    def _rfl_bit(x):
        return napp(nconst("Eq.refl", U1), BitC, x)

    def _eq_bit(x, y):
        return napp(napp(nconst("eq_bit"), x), y)

    # is_one : Bit -> Prop  (True on Bit.one, False on Bit.zero)
    is_one_val = nlam(
        "x", BitC,
        napp(nconst("Bit.rec", level_one()), nlam("_b", BitC, NProp),
             FalseC, TrueC, nvar("x")))
    b.add_def("is_one", to_de_brujin(npi("x", BitC, NProp), []),
              to_de_brujin(is_one_val, []))

    # bit_zero_ne_one : Not (Bit.zero = Bit.one)
    h_one = napp(nconst("eq_symm"), BitC, bit_zero, bit_one, nvar("h"))
    transported = napp(nconst("eq_subst"), BitC, bit_one, bit_zero,
                       nconst("is_one"), h_one, nconst("True.intro"))
    val = nlam("h", _neq_bit(bit_zero, bit_one), transported)
    b.add_theorem("bit_zero_ne_one",
                  to_de_brujin(_not(_neq_bit(bit_zero, bit_one)), []),
                  to_de_brujin(val, []))

    # bit_cases : forall x, Or (x = Bit.one) (x = Bit.zero)
    motive = nlam(
        "x", BitC,
        _or(_neq_bit(nvar("x"), bit_one),
            _neq_bit(nvar("x"), bit_zero)))
    ty = npi("x", BitC, _or(_neq_bit(nvar("x"), bit_one),
                            _neq_bit(nvar("x"), bit_zero)))
    val = nlam(
        "x", BitC,
        napp(nconst("Bit.rec", level_zero()), motive,
             _or_inr(_neq_bit(bit_zero, bit_one),
                     _neq_bit(bit_zero, bit_zero), _rfl_bit(bit_zero)),
             _or_inl(_neq_bit(bit_one, bit_one),
                     _neq_bit(bit_one, bit_zero), _rfl_bit(bit_one)),
             nvar("x")))
    b.add_theorem("bit_cases", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # eq_bit_true : forall a b, eq_bit a b = Bit.one -> a = b
    ty = npi("a", Nat, npi("b", Nat,
         nimp(_neq_bit(_eq_bit(nvar("a"), nvar("b")), bit_one),
              _eq(nvar("a"), nvar("b")))))
    motive_b0 = nlam(
        "k", Nat,
        nimp(_neq_bit(_eq_bit(Zero, nvar("k")), bit_one),
             _eq(Zero, nvar("k"))))
    zero_b_body = _nat_rec(
        motive_b0,
        nlam("h", _neq_bit(_eq_bit(Zero, Zero), bit_one), _rfl(Zero)),
        nlam("k", Nat, nlam(
            "ih", napp(motive_b0, nvar("k")),
            nlam("h", _neq_bit(_eq_bit(Zero, _succ(nvar("k"))), bit_one),
                 _false_elim(
                     _eq(Zero, _succ(nvar("k"))),
                     napp(nconst("bit_zero_ne_one"), nvar("h")))))),
        nvar("b"), level=level_zero())
    zero_b = nlam("b", Nat, zero_b_body)
    motive_a = nlam(
        "a", Nat,
        npi("b", Nat,
            nimp(_neq_bit(_eq_bit(nvar("a"), nvar("b")), bit_one),
                 _eq(nvar("a"), nvar("b")))))
    succ_b = nlam(
        "k", Nat,
        nlam("ihb",
             nimp(_neq_bit(_eq_bit(_succ(nvar("a")), nvar("k")), bit_one),
                  _eq(_succ(nvar("a")), nvar("k"))),
             nlam("h", _neq_bit(_eq_bit(_succ(nvar("a")), _succ(nvar("k"))),
                                bit_one),
                  _cong(nlam("x", Nat, _succ(nvar("x"))),
                        nvar("a"), nvar("k"),
                        napp(napp(nvar("ih"), nvar("k")), nvar("h"))))))
    succ_case = _nat_rec(
        nlam("k", Nat,
             nimp(_neq_bit(_eq_bit(_succ(nvar("a")), nvar("k")), bit_one),
                  _eq(_succ(nvar("a")), nvar("k")))),
        nlam("h", _neq_bit(_eq_bit(_succ(nvar("a")), Zero), bit_one),
             _false_elim(_eq(_succ(nvar("a")), Zero),
                         napp(nconst("bit_zero_ne_one"), nvar("h")))),
        succ_b, nvar("b"), level=level_zero())
    succ_a = nlam(
        "a", Nat,
        nlam("ih", napp(motive_a, nvar("a")),
             nlam("b", Nat, succ_case)))
    val = nlam(
        "a", Nat, nlam(
            "b", Nat,
            napp(_nat_rec(motive_a, zero_b, succ_a, nvar("a"),
                          level=level_zero()), nvar("b"))))
    b.add_theorem("eq_bit_true", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # le_bit_true : forall a b, le_bit a b = Bit.one -> a <= b
    _le_bit = lambda a, b_: napp(napp(nconst("le_bit"), a), b_)
    le_bit_motive_b0 = nlam(
        "k", Nat,
        nimp(_neq_bit(_le_bit(Zero, nvar("k")), bit_one),
             _le(Zero, nvar("k"))))
    le_bit_zero_body = _nat_rec(
        le_bit_motive_b0,
        nlam("h", _neq_bit(_le_bit(Zero, Zero), bit_one),
             napp(nconst("zero_le"), Zero)),
        nlam("k", Nat, nlam(
            "ih", napp(le_bit_motive_b0, nvar("k")),
            nlam("h", _neq_bit(_le_bit(Zero, _succ(nvar("k"))), bit_one),
                 napp(nconst("zero_le"), _succ(nvar("k")))))),
        nvar("b"), level=level_zero())
    le_bit_zero = nlam("b", Nat, le_bit_zero_body)
    le_bit_motive_a = nlam(
        "a", Nat,
        npi("b", Nat,
            nimp(_neq_bit(_le_bit(nvar("a"), nvar("b")), bit_one),
                 _le(nvar("a"), nvar("b")))))
    le_bit_succ_b = nlam(
        "k", Nat,
        nlam("ihb",
             nimp(_neq_bit(_le_bit(_succ(nvar("a")), nvar("k")), bit_one),
                  _le(_succ(nvar("a")), nvar("k"))),
             nlam("h", _neq_bit(_le_bit(_succ(nvar("a")),
                                          _succ(nvar("k"))), bit_one),
                  napp(nconst("le_succ_of_le"), nvar("a"), nvar("k"),
                       napp(nvar("ih"), nvar("k"), nvar("h"))))))
    le_bit_succ_case = _nat_rec(
        nlam("k", Nat,
             nimp(_neq_bit(_le_bit(_succ(nvar("a")), nvar("k")), bit_one),
                  _le(_succ(nvar("a")), nvar("k")))),
        nlam("h", _neq_bit(_le_bit(_succ(nvar("a")), Zero), bit_one),
             _false_elim(
                 _le(_succ(nvar("a")), Zero),
                 napp(nconst("bit_zero_ne_one"), nvar("h")))),
        le_bit_succ_b, nvar("b"), level=level_zero())
    le_bit_succ_a = nlam(
        "a", Nat,
        nlam("ih", napp(le_bit_motive_a, nvar("a")),
             nlam("b", Nat, le_bit_succ_case)))
    le_bit_true_ty = npi(
        "a", Nat, npi("b", Nat,
            nimp(_neq_bit(_le_bit(nvar("a"), nvar("b")), bit_one),
                 _le(nvar("a"), nvar("b")))))
    le_bit_true_val = nlam(
        "a", Nat, nlam(
            "b", Nat,
            napp(_nat_rec(le_bit_motive_a, le_bit_zero, le_bit_succ_a,
                          nvar("a"), level=level_zero()), nvar("b"))))
    b.add_theorem("le_bit_true", to_de_brujin(le_bit_true_ty, []),
                  to_de_brujin(le_bit_true_val, []))

    # le_bit_false : forall a b, le_bit a b = Bit.zero -> Not (a <= b)
    le_bit_false_motive_b0 = nlam(
        "k", Nat,
        nimp(_neq_bit(_le_bit(Zero, nvar("k")), bit_zero),
             _not(_le(Zero, nvar("k")))))
    le_bit_false_zero_body = _nat_rec(
        le_bit_false_motive_b0,
        nlam("h", _neq_bit(_le_bit(Zero, Zero), bit_zero),
             _false_elim(
                 _not(_le(Zero, Zero)),
                 napp(nconst("bit_zero_ne_one"),
                      napp(nconst("eq_symm"), BitC, bit_one, bit_zero,
                           nvar("h"))))),
        nlam("k", Nat, nlam(
            "ih", napp(le_bit_false_motive_b0, nvar("k")),
            nlam("h", _neq_bit(_le_bit(Zero, _succ(nvar("k"))), bit_zero),
                 _false_elim(
                     _not(_le(Zero, _succ(nvar("k")))),
                     napp(nconst("bit_zero_ne_one"),
                          napp(nconst("eq_symm"), BitC, bit_one, bit_zero,
                               nvar("h"))))))),
        nvar("b"), level=level_zero())
    le_bit_false_zero = nlam("b", Nat, le_bit_false_zero_body)
    le_bit_false_motive_a = nlam(
        "a", Nat,
        npi("b", Nat,
            nimp(_neq_bit(_le_bit(nvar("a"), nvar("b")), bit_zero),
                 _not(_le(nvar("a"), nvar("b"))))))
    le_bit_false_succ_b = nlam(
        "k", Nat,
        nlam("ihb",
             nimp(_neq_bit(_le_bit(_succ(nvar("a")), nvar("k")), bit_zero),
                  _not(_le(_succ(nvar("a")), nvar("k")))),
             nlam("h", _neq_bit(_le_bit(_succ(nvar("a")),
                                          _succ(nvar("k"))), bit_zero),
                  nlam("hle", _le(_succ(nvar("a")), _succ(nvar("k"))),
                       napp(napp(nvar("ih"), nvar("k"), nvar("h")),
                            napp(nconst("le_succ_succ"), nvar("a"),
                                 nvar("k"), nvar("hle")))))))
    le_bit_false_succ_case = _nat_rec(
        nlam("k", Nat,
             nimp(_neq_bit(_le_bit(_succ(nvar("a")), nvar("k")), bit_zero),
                  _not(_le(_succ(nvar("a")), nvar("k"))))),
        nlam("h", _neq_bit(_le_bit(_succ(nvar("a")), Zero), bit_zero),
             nlam("hle", _le(_succ(nvar("a")), Zero),
                  _false_elim(
                      FalseC,
                      napp(nconst("succ_ne_zero"), nvar("a"),
                           napp(nconst("le_zero"), _succ(nvar("a")),
                                nvar("hle")))))),
        le_bit_false_succ_b, nvar("b"), level=level_zero())
    le_bit_false_succ_a = nlam(
        "a", Nat,
        nlam("ih", napp(le_bit_false_motive_a, nvar("a")),
             nlam("b", Nat, le_bit_false_succ_case)))
    le_bit_false_ty = npi(
        "a", Nat, npi("b", Nat,
            nimp(_neq_bit(_le_bit(nvar("a"), nvar("b")), bit_zero),
                 _not(_le(nvar("a"), nvar("b"))))))
    le_bit_false_val = nlam(
        "a", Nat, nlam(
            "b", Nat,
            napp(_nat_rec(le_bit_false_motive_a, le_bit_false_zero,
                          le_bit_false_succ_a, nvar("a"),
                          level=level_zero()), nvar("b"))))
    b.add_theorem("le_bit_false", to_de_brujin(le_bit_false_ty, []),
                  to_de_brujin(le_bit_false_val, []))


def declare_primes(env: Environment) -> None:
    """Declare the number-theory vocabulary and prove Euclid's theorem."""
    b = TermBuilder(env)
    _declare_nat_extra(env, b)
    _declare_arith_extra(env, b)
    _declare_le_extra(env, b)
    _declare_numtheory_defs(env, b)
    _declare_dvd_basics(env, b)
    _declare_prime_basics(env, b)
    _declare_search(env, b)
    _declare_dvd_dec(env, b)
    _declare_strong_ind(env, b)
    _declare_strong_rec(env, b)
    _declare_decidable(env, b)
    _declare_prime_divisor(env, b)
    _declare_fact_lemmas(env, b)
    _declare_euclid(env, b)
    _declare_factor_computable(env, b)
    _declare_factor_specs(env, b)
    _declare_sub_lemmas(env, b)
    _declare_least_search(env, b)
    _declare_euclid_lemma(env, b)
    _declare_factors(env, b)
    _declare_small_primes(env, b)
    _declare_factor_list(env, b)
