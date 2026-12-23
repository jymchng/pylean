"""Standard library, part 2: natural number arithmetic.

Defines addition, multiplication and the order relation on ``Nat`` and
proves the standard arithmetic lemmas with explicit proof terms.  Every
proof is kernel-checked when admitted.
"""

from __future__ import annotations

from pylean.kernel import (
    Environment,
    Sort,
    level_zero,
    level_one,
    level_param,
    declare_inductive,
    BinderInfo,
)
from pylean.logic.builder import TermBuilder
from pylean.logic.named import (
    nvar, nconst, nlam, npi, nimp, napp, ntelescope, n_lambdas, to_de_brujin,
    NSort,
)

Nat = nconst("Nat")
Zero = nconst("Nat.zero")
Succ = nconst("Nat.succ")
U1 = level_one()
NProp = NSort(level_zero())


def _n_eq(a, b):
    return napp(nconst("Eq", U1), Nat, a, b)


def _succ(x):
    return napp(Succ, x)


def _add(x, y):
    return napp(nconst("Nat.add"), x, y)


def _mul(x, y):
    return napp(nconst("Nat.mul"), x, y)


def _pred(x):
    return napp(nconst("Nat.pred"), x)


def _sub(x, y):
    return napp(nconst("Nat.sub"), x, y)


def _rfl(term):
    return napp(nconst("Eq.refl", U1), Nat, term)


def _nat_rec(motive, case_zero, case_succ, target, level=None):
    # proof recursions eliminate into Prop; definitions may eliminate into
    # Type (pass level=level_one() explicitly)
    if level is None:
        level = level_zero()
    return napp(nconst("Nat.rec", level), motive, case_zero, case_succ,
                target)


def declare_nat(env: Environment) -> None:
    b = TermBuilder(env)

    # add : Nat -> Nat -> Nat  (structural recursion on the first argument)
    add_val = nlam("a", Nat,
                   nlam("b", Nat,
                        _nat_rec(nlam("_n", Nat, Nat),
                                 nvar("b"),
                                 nlam("n", Nat,
                                      nlam("ih", Nat, _succ(nvar("ih")))),
                                 nvar("a"), level=level_one())))
    add_ty = npi("a", Nat, npi("b", Nat, Nat))
    b.add_def("Nat.add", to_de_brujin(add_ty, []), to_de_brujin(add_val, []))

    # mul : Nat -> Nat -> Nat  (structural recursion on the second argument)
    mul_val = nlam("n", Nat,
                   nlam("m", Nat,
                        _nat_rec(nlam("_k", Nat, Nat),
                                 Zero,
                                 nlam("k", Nat,
                                      nlam("ih", Nat,
                                           _add(nvar("ih"), nvar("n")))),
                                 nvar("m"), level=level_one())))
    mul_ty = npi("n", Nat, npi("m", Nat, Nat))
    b.add_def("Nat.mul", to_de_brujin(mul_ty, []), to_de_brujin(mul_val, []))

    # pred : Nat -> Nat  (pred zero = zero, pred (succ n) = n)
    pred_val = nlam("n", Nat,
                    _nat_rec(nlam("_n", Nat, Nat),
                             Zero,
                             nlam("k", Nat, nlam("ih", Nat, nvar("k"))),
                             nvar("n"), level=level_one()))
    b.add_def("Nat.pred", to_de_brujin(npi("n", Nat, Nat), []),
              to_de_brujin(pred_val, []))

    # sub : Nat -> Nat -> Nat  (truncated subtraction, recursing on the
    # second argument: sub n zero = n, sub n (succ m) = pred (sub n m))
    sub_val = nlam("n", Nat,
                   nlam("m", Nat,
                        _nat_rec(nlam("_k", Nat, Nat),
                                 nvar("n"),
                                 nlam("k", Nat,
                                      nlam("ih", Nat,
                                           napp(nconst("Nat.pred"),
                                                nvar("ih")))),
                                 nvar("m"), level=level_one())))
    sub_ty = npi("n", Nat, npi("m", Nat, Nat))
    b.add_def("Nat.sub", to_de_brujin(sub_ty, []), to_de_brujin(sub_val, []))

    # le : Nat -> Nat -> Prop  (parameter n, index m)
    le_refl = ntelescope(
        [("n", Nat, BinderInfo.DEFAULT)],
        napp(nconst("Nat.le"), nvar("n"), nvar("n")))
    le_step = ntelescope(
        [("n", Nat, BinderInfo.DEFAULT),
         ("m", Nat, BinderInfo.DEFAULT),
         ("h", napp(nconst("Nat.le"), nvar("n"), nvar("m")),
          BinderInfo.DEFAULT)],
        napp(nconst("Nat.le"), nvar("n"), _succ(nvar("m"))))
    declare_inductive(
        env, "Nat.le", (),
        [("n", to_de_brujin(Nat, []))],
        [("m", to_de_brujin(Nat, []))],
        [("Nat.le.refl", to_de_brujin(le_refl, [])),
         ("Nat.le.step", to_de_brujin(le_step, []))],
        level_zero())

    _prove_add(env, b)
    _prove_mul(env, b)
    _prove_sub(env, b)
    _prove_le(env, b)


def _prove_add(env: Environment, b: TermBuilder) -> None:
    # -- add_zero : forall n, add n zero = n ---------------------------------
    ty = npi("n", Nat, _n_eq(_add(nvar("n"), Zero), nvar("n")))
    motive = nlam("m", Nat, _n_eq(_add(nvar("m"), Zero), nvar("m")))
    case_zero = _rfl(_add(Zero, Zero))
    ih_ty = _n_eq(_add(nvar("n"), Zero), nvar("n"))
    case_succ = nlam("n", Nat,
                     nlam("ih", ih_ty,
                          napp(nconst("cong"),
                               Nat, Nat, Succ,
                               _add(nvar("n"), Zero), nvar("n"),
                               nvar("ih"))))
    val = nlam("n", Nat, _nat_rec(motive, case_zero, case_succ, nvar("n")))
    b.add_theorem("add_zero", to_de_brujin(ty, []), to_de_brujin(val, []))

    # -- zero_add : forall n, add zero n = n  (rfl: add recurses on its first
    #    argument) ------------------------------------------------------------
    ty = npi("n", Nat, _n_eq(_add(Zero, nvar("n")), nvar("n")))
    val = nlam("n", Nat, _rfl(_add(Zero, nvar("n"))))
    b.add_theorem("zero_add", to_de_brujin(ty, []), to_de_brujin(val, []))

    # -- add_succ : forall n m, add n (succ m) = succ (add n m) ---------------
    ty = npi("n", Nat,
             npi("m", Nat,
                 _n_eq(_add(nvar("n"), _succ(nvar("m"))),
                       _succ(_add(nvar("n"), nvar("m"))))))
    motive = nlam("k", Nat,
                  _n_eq(_add(nvar("k"), _succ(nvar("m"))),
                        _succ(_add(nvar("k"), nvar("m")))))
    case_zero = _rfl(_add(Zero, _succ(nvar("m"))))
    ih_ty = _n_eq(_add(nvar("k"), _succ(nvar("m"))),
                  _succ(_add(nvar("k"), nvar("m"))))
    case_succ = nlam("k", Nat,
                     nlam("ih", ih_ty,
                          napp(nconst("cong"),
                               Nat, Nat, Succ,
                               _add(nvar("k"), _succ(nvar("m"))),
                               _succ(_add(nvar("k"), nvar("m"))),
                               nvar("ih"))))
    val = nlam("n", Nat,
               nlam("m", Nat,
                    _nat_rec(motive, case_zero, case_succ, nvar("n"))))
    b.add_theorem("add_succ", to_de_brujin(ty, []), to_de_brujin(val, []))

    # -- add_comm : forall n m, add n m = add m n ------------------------------
    ty = npi("n", Nat,
             npi("m", Nat,
                 _n_eq(_add(nvar("n"), nvar("m")),
                       _add(nvar("m"), nvar("n")))))
    motive = nlam("k", Nat,
                  _n_eq(_add(nvar("k"), nvar("m")),
                        _add(nvar("m"), nvar("k"))))
    case_zero = napp(nconst("eq_symm"), Nat,
                     _add(nvar("m"), Zero), nvar("m"),
                     napp(nconst("add_zero"), nvar("m")))
    ih_ty = _n_eq(_add(nvar("k"), nvar("m")), _add(nvar("m"), nvar("k")))
    step1 = napp(nconst("cong"), Nat, Nat, Succ,
                 _add(nvar("k"), nvar("m")),
                 _add(nvar("m"), nvar("k")),
                 nvar("ih"))
    step2 = napp(nconst("eq_symm"), Nat,
                 _add(nvar("m"), _succ(nvar("k"))),
                 _succ(_add(nvar("m"), nvar("k"))),
                 napp(nconst("add_succ"), nvar("m"), nvar("k")))
    case_succ = nlam("k", Nat,
                     nlam("ih", ih_ty,
                          napp(nconst("eq_trans"), Nat,
                               _succ(_add(nvar("k"), nvar("m"))),
                               _succ(_add(nvar("m"), nvar("k"))),
                               _add(nvar("m"), _succ(nvar("k"))),
                               step1, step2)))
    val = nlam("n", Nat,
               nlam("m", Nat,
                    _nat_rec(motive, case_zero, case_succ, nvar("n"))))
    b.add_theorem("add_comm", to_de_brujin(ty, []), to_de_brujin(val, []))

    # -- add_assoc : forall a b c, add (add a b) c = add a (add b c) ------------
    ty = npi("a", Nat,
             npi("b", Nat,
                 npi("c", Nat,
                     _n_eq(_add(_add(nvar("a"), nvar("b")), nvar("c")),
                           _add(nvar("a"), _add(nvar("b"), nvar("c")))))))
    motive = nlam("k", Nat,
                  _n_eq(_add(_add(nvar("k"), nvar("b")), nvar("c")),
                        _add(nvar("k"), _add(nvar("b"), nvar("c")))))
    case_zero = _rfl(_add(_add(Zero, nvar("b")), nvar("c")))
    ih_ty = _n_eq(_add(_add(nvar("k"), nvar("b")), nvar("c")),
                  _add(nvar("k"), _add(nvar("b"), nvar("c"))))
    case_succ = nlam("k", Nat,
                     nlam("ih", ih_ty,
                          napp(nconst("cong"),
                               Nat, Nat, Succ,
                               _add(_add(nvar("k"), nvar("b")), nvar("c")),
                               _add(nvar("k"), _add(nvar("b"), nvar("c"))),
                               nvar("ih"))))
    val = nlam("a", Nat,
               nlam("b", Nat,
                    nlam("c", Nat,
                         _nat_rec(motive, case_zero, case_succ, nvar("a")))))
    b.add_theorem("add_assoc", to_de_brujin(ty, []), to_de_brujin(val, []))

    # -- add_right_comm : forall a b c, add (add a b) c = add (add a c) b -------
    ty = npi("a", Nat,
             npi("b", Nat,
                 npi("c", Nat,
                     _n_eq(_add(_add(nvar("a"), nvar("b")), nvar("c")),
                           _add(_add(nvar("a"), nvar("c")), nvar("b"))))))
    step_assoc1 = napp(nconst("add_assoc"), nvar("a"), nvar("b"), nvar("c"))
    inner_comm = napp(nconst("cong"), Nat, Nat,
                      nlam("x", Nat, _add(nvar("a"), nvar("x"))),
                      _add(nvar("c"), nvar("b")),
                      _add(nvar("b"), nvar("c")),
                      napp(nconst("add_comm"), nvar("c"), nvar("b")))
    step_mid = napp(nconst("eq_trans"), Nat,
                    _add(_add(nvar("a"), nvar("c")), nvar("b")),
                    _add(nvar("a"), _add(nvar("c"), nvar("b"))),
                    _add(nvar("a"), _add(nvar("b"), nvar("c"))),
                    napp(nconst("add_assoc"), nvar("a"), nvar("c"), nvar("b")),
                    inner_comm)
    val = nlam("a", Nat,
               nlam("b", Nat,
                    nlam("c", Nat,
                         napp(nconst("eq_trans"), Nat,
                              _add(_add(nvar("a"), nvar("b")), nvar("c")),
                              _add(nvar("a"), _add(nvar("b"), nvar("c"))),
                              _add(_add(nvar("a"), nvar("c")), nvar("b")),
                              step_assoc1,
                              napp(nconst("eq_symm"), Nat,
                                   _add(_add(nvar("a"), nvar("c")), nvar("b")),
                                   _add(nvar("a"), _add(nvar("b"), nvar("c"))),
                                   step_mid)))))
    b.add_theorem("add_right_comm", to_de_brujin(ty, []), to_de_brujin(val, []))


def _prove_mul(env: Environment, b: TermBuilder) -> None:
    # -- mul_zero : forall n, mul n zero = zero  (rfl) --------------------------
    ty = npi("n", Nat, _n_eq(_mul(nvar("n"), Zero), Zero))
    val = nlam("n", Nat, _rfl(_mul(nvar("n"), Zero)))
    b.add_theorem("mul_zero", to_de_brujin(ty, []), to_de_brujin(val, []))

    # -- mul_one : forall n, mul n (succ zero) = n  (rfl: mul recurses on its
    #    second argument, so mul n (succ zero) reduces to add zero n = n) ------
    ty = npi("n", Nat, _n_eq(_mul(nvar("n"), _succ(Zero)), nvar("n")))
    val = nlam("n", Nat, _rfl(_mul(nvar("n"), _succ(Zero))))
    b.add_theorem("mul_one", to_de_brujin(ty, []), to_de_brujin(val, []))

    # -- mul_succ : forall n m, mul n (succ m) = add (mul n m) n  (rfl) ----------
    ty = npi("n", Nat,
             npi("m", Nat,
                 _n_eq(_mul(nvar("n"), _succ(nvar("m"))),
                       _add(_mul(nvar("n"), nvar("m")), nvar("n")))))
    val = nlam("n", Nat, nlam("m", Nat, _rfl(_mul(nvar("n"), _succ(nvar("m"))))))
    b.add_theorem("mul_succ", to_de_brujin(ty, []), to_de_brujin(val, []))

    # -- zero_mul : forall m, mul zero m = zero ----------------------------------
    ty = npi("m", Nat, _n_eq(_mul(Zero, nvar("m")), Zero))
    motive = nlam("k", Nat, _n_eq(_mul(Zero, nvar("k")), Zero))
    case_zero = _rfl(_mul(Zero, Zero))
    ih_ty = _n_eq(_mul(Zero, nvar("k")), Zero)
    step1 = napp(nconst("cong"), Nat, Nat,
                 nlam("x", Nat, _add(nvar("x"), Zero)),
                 _mul(Zero, nvar("k")), Zero, nvar("ih"))
    case_succ = nlam("k", Nat,
                     nlam("ih", ih_ty,
                          napp(nconst("eq_trans"), Nat,
                               _add(_mul(Zero, nvar("k")), Zero),
                               _add(Zero, Zero),
                               Zero,
                               step1,
                               _rfl(Zero))))
    val = nlam("m", Nat, _nat_rec(motive, case_zero, case_succ, nvar("m")))
    b.add_theorem("zero_mul", to_de_brujin(ty, []), to_de_brujin(val, []))

    # -- succ_mul : forall n m, mul (succ n) m = add (mul n m) m -----------------
    # (mul recurses on its second argument, so this needs induction on m)
    ty = npi("n", Nat,
             npi("m", Nat,
                 _n_eq(_mul(_succ(nvar("n")), nvar("m")),
                       _add(_mul(nvar("n"), nvar("m")), nvar("m")))))
    motive = nlam("k", Nat,
                  _n_eq(_mul(_succ(nvar("n")), nvar("k")),
                        _add(_mul(nvar("n"), nvar("k")), nvar("k"))))
    case_zero = _rfl(_mul(_succ(nvar("n")), Zero))
    ih_ty = _n_eq(_mul(_succ(nvar("n")), nvar("k")),
                  _add(_mul(nvar("n"), nvar("k")), nvar("k")))
    # goal after iota: add (mul (succ n) k) (succ n) = add (mul n (succ k)) (succ k)
    # step1: rewrite mul (succ n) k via ih
    x = _mul(nvar("n"), nvar("k"))
    step1 = napp(nconst("cong"), Nat, Nat,
                 nlam("w", Nat, _add(nvar("w"), _succ(nvar("n")))),
                 _mul(_succ(nvar("n")), nvar("k")),
                 _add(x, nvar("k")),
                 nvar("ih"))
    # a: add (add x k) (succ n) = add x (add k (succ n))
    sa = napp(nconst("add_assoc"), x, nvar("k"), _succ(nvar("n")))
    # b: add x (add k (succ n)) = add x (succ (add k n))
    sb = napp(nconst("cong"), Nat, Nat,
              nlam("y", Nat, _add(x, nvar("y"))),
              _add(nvar("k"), _succ(nvar("n"))),
              _succ(_add(nvar("k"), nvar("n"))),
              napp(nconst("add_succ"), nvar("k"), nvar("n")))
    # c: add x (succ (add k n)) = add x (succ (add n k))
    sc = napp(nconst("cong"), Nat, Nat,
              nlam("y", Nat, _add(x, _succ(nvar("y")))),
              _add(nvar("k"), nvar("n")),
              _add(nvar("n"), nvar("k")),
              napp(nconst("add_comm"), nvar("k"), nvar("n")))
    # d: add x (succ (add n k)) = add (add x n) (succ k)
    sd = napp(nconst("eq_symm"), Nat,
              _add(_add(x, nvar("n")), _succ(nvar("k"))),
              _add(x, _succ(_add(nvar("n"), nvar("k")))),
              napp(nconst("eq_trans"), Nat,
                   _add(_add(x, nvar("n")), _succ(nvar("k"))),
                   _add(x, _add(nvar("n"), _succ(nvar("k")))),
                   _add(x, _succ(_add(nvar("n"), nvar("k")))),
                   napp(nconst("add_assoc"), x, nvar("n"), _succ(nvar("k"))),
                   napp(nconst("cong"), Nat, Nat,
                        nlam("y", Nat, _add(x, nvar("y"))),
                        _add(nvar("n"), _succ(nvar("k"))),
                        _succ(_add(nvar("n"), nvar("k"))),
                        napp(nconst("add_succ"), nvar("n"), nvar("k")))))
    step2 = napp(nconst("eq_trans"), Nat,
                 _add(_add(x, nvar("k")), _succ(nvar("n"))),
                 _add(x, _succ(_add(nvar("k"), nvar("n")))),
                 _add(_add(x, nvar("n")), _succ(nvar("k"))),
                 napp(nconst("eq_trans"), Nat,
                      _add(_add(x, nvar("k")), _succ(nvar("n"))),
                      _add(x, _add(nvar("k"), _succ(nvar("n")))),
                      _add(x, _succ(_add(nvar("k"), nvar("n")))),
                      sa, sb),
                 napp(nconst("eq_trans"), Nat,
                      _add(x, _succ(_add(nvar("k"), nvar("n")))),
                      _add(x, _succ(_add(nvar("n"), nvar("k")))),
                      _add(_add(x, nvar("n")), _succ(nvar("k"))),
                      sc, sd))
    case_succ = (
        nlam("k", Nat,
             nlam("ih", ih_ty,
                  napp(nconst("eq_trans"), Nat,
                       _add(_mul(_succ(nvar("n")), nvar("k")), _succ(nvar("n"))),
                       _add(_add(x, nvar("k")), _succ(nvar("n"))),
                       _add(_add(x, nvar("n")), _succ(nvar("k"))),
                       step1, step2)))
    )
    val = nlam("n", Nat,
               nlam("m", Nat,
                    _nat_rec(motive, case_zero, case_succ, nvar("m"))))
    b.add_theorem("succ_mul", to_de_brujin(ty, []), to_de_brujin(val, []))

    # -- left_distrib : forall n m k, mul (add n m) k ----------------------------
    #                    = add (mul n k) (mul m k)
    ty = npi("n", Nat,
             npi("m", Nat,
                 npi("k", Nat,
                     _n_eq(_mul(_add(nvar("n"), nvar("m")), nvar("k")),
                           _add(_mul(nvar("n"), nvar("k")),
                                _mul(nvar("m"), nvar("k")))))))
    motive = nlam("j", Nat,
                  _n_eq(_mul(_add(nvar("j"), nvar("m")), nvar("k")),
                        _add(_mul(nvar("j"), nvar("k")),
                             _mul(nvar("m"), nvar("k")))))
    # zero case: LHS reduces to `mul m k`; rewrite `mul zero k -> zero`
    # with zero_mul and use add zero x = x (iota)
    rhs_rewrite = napp(nconst("cong"), Nat, Nat,
                       nlam("x", Nat, _add(nvar("x"), _mul(nvar("m"), nvar("k")))),
                       _mul(Zero, nvar("k")),
                       Zero,
                       napp(nconst("zero_mul"), nvar("k")))
    case_zero = napp(nconst("eq_symm"), Nat,
                     _add(_mul(Zero, nvar("k")), _mul(nvar("m"), nvar("k"))),
                     _add(Zero, _mul(nvar("m"), nvar("k"))),
                     rhs_rewrite)
    ih_ty = _n_eq(_mul(_add(nvar("j"), nvar("m")), nvar("k")),
                  _add(_mul(nvar("j"), nvar("k")), _mul(nvar("m"), nvar("k"))))
    # succ case (all reductions go through succ_mul, since mul recurses on
    # its second argument):
    h1 = napp(nconst("succ_mul"), _add(nvar("j"), nvar("m")), nvar("k"))
    h2 = napp(nconst("cong"), Nat, Nat,
              nlam("x", Nat, _add(nvar("x"), nvar("k"))),
              _mul(_add(nvar("j"), nvar("m")), nvar("k")),
              _add(_mul(nvar("j"), nvar("k")), _mul(nvar("m"), nvar("k"))),
              nvar("ih"))
    h3 = napp(nconst("add_right_comm"),
              _mul(nvar("j"), nvar("k")),
              _mul(nvar("m"), nvar("k")),
              nvar("k"))
    h4 = napp(nconst("cong"), Nat, Nat,
              nlam("x", Nat, _add(nvar("x"), _mul(nvar("m"), nvar("k")))),
              _mul(_succ(nvar("j")), nvar("k")),
              _add(_mul(nvar("j"), nvar("k")), nvar("k")),
              napp(nconst("succ_mul"), nvar("j"), nvar("k")))
    case_succ = (
        nlam("j", Nat,
             nlam("ih", ih_ty,
                  napp(nconst("eq_trans"), Nat,
                       _mul(_succ(_add(nvar("j"), nvar("m"))), nvar("k")),
                       _add(_mul(_add(nvar("j"), nvar("m")), nvar("k")),
                            nvar("k")),
                       _add(_mul(_succ(nvar("j")), nvar("k")),
                            _mul(nvar("m"), nvar("k"))),
                       h1,
                       napp(nconst("eq_trans"), Nat,
                            _add(_mul(_add(nvar("j"), nvar("m")), nvar("k")),
                                 nvar("k")),
                            _add(_add(_mul(nvar("j"), nvar("k")),
                                      _mul(nvar("m"), nvar("k"))),
                                 nvar("k")),
                            _add(_mul(_succ(nvar("j")), nvar("k")),
                                 _mul(nvar("m"), nvar("k"))),
                            h2,
                            napp(nconst("eq_trans"), Nat,
                                 _add(_add(_mul(nvar("j"), nvar("k")),
                                           _mul(nvar("m"), nvar("k"))),
                                      nvar("k")),
                                 _add(_add(_mul(nvar("j"), nvar("k")), nvar("k")),
                                      _mul(nvar("m"), nvar("k"))),
                                 _add(_mul(_succ(nvar("j")), nvar("k")),
                                      _mul(nvar("m"), nvar("k"))),
                                 h3,
                                 napp(nconst("eq_symm"), Nat,
                                 _add(_mul(_succ(nvar("j")), nvar("k")),
                                      _mul(nvar("m"), nvar("k"))),
                                 _add(_add(_mul(nvar("j"), nvar("k")), nvar("k")),
                                      _mul(nvar("m"), nvar("k"))),
                                 h4)))))))
    val = nlam("n", Nat,
               nlam("m", Nat,
                    nlam("k", Nat,
                         _nat_rec(motive, case_zero, case_succ, nvar("n")))))
    b.add_theorem("left_distrib", to_de_brujin(ty, []), to_de_brujin(val, []))

    # -- mul_comm : forall n m, mul n m = mul m n --------------------------------
    ty = npi("n", Nat,
             npi("m", Nat,
                 _n_eq(_mul(nvar("n"), nvar("m")),
                       _mul(nvar("m"), nvar("n")))))
    motive = nlam("k", Nat,
                  _n_eq(_mul(nvar("k"), nvar("m")),
                        _mul(nvar("m"), nvar("k"))))
    case_zero = napp(nconst("eq_trans"), Nat,
                     _mul(Zero, nvar("m")),
                     Zero,
                     _mul(nvar("m"), Zero),
                     napp(nconst("zero_mul"), nvar("m")),
                     napp(nconst("eq_symm"), Nat,
                          _mul(nvar("m"), Zero), Zero,
                          napp(nconst("mul_zero"), nvar("m"))))
    ih_ty = _n_eq(_mul(nvar("k"), nvar("m")), _mul(nvar("m"), nvar("k")))
    h1 = napp(nconst("succ_mul"), nvar("k"), nvar("m"))
    h2 = napp(nconst("cong"), Nat, Nat,
              nlam("x", Nat, _add(nvar("x"), nvar("m"))),
              _mul(nvar("k"), nvar("m")),
              _mul(nvar("m"), nvar("k")),
              nvar("ih"))
    case_succ = (
        nlam("k", Nat,
             nlam("ih", ih_ty,
                  napp(nconst("eq_trans"), Nat,
                       _mul(_succ(nvar("k")), nvar("m")),
                       _add(_mul(nvar("k"), nvar("m")), nvar("m")),
                       _mul(nvar("m"), _succ(nvar("k"))),
                       h1, h2)))
    )
    val = nlam("n", Nat,
               nlam("m", Nat,
                    _nat_rec(motive, case_zero, case_succ, nvar("n"))))
    b.add_theorem("mul_comm", to_de_brujin(ty, []), to_de_brujin(val, []))

    # -- right_distrib : forall a b c, mul a (add b c) = add (mul a b) (mul a c)
    # from left_distrib and commutativity:
    #   a*(b+c) = (b+c)*a = b*a + c*a = a*b + a*c
    ty = npi("a", Nat,
             npi("b", Nat,
                 npi("c", Nat,
                     _n_eq(_mul(nvar("a"), _add(nvar("b"), nvar("c"))),
                           _add(_mul(nvar("a"), nvar("b")),
                                _mul(nvar("a"), nvar("c")))))))
    h1 = napp(nconst("mul_comm"), nvar("a"), _add(nvar("b"), nvar("c")))
    h2 = napp(nconst("left_distrib"), nvar("b"), nvar("c"), nvar("a"))
    h3 = napp(nconst("cong"), Nat, Nat,
              nlam("x", Nat, _add(nvar("x"), _mul(nvar("c"), nvar("a")))),
              _mul(nvar("b"), nvar("a")),
              _mul(nvar("a"), nvar("b")),
              napp(nconst("mul_comm"), nvar("b"), nvar("a")))
    h4 = napp(nconst("cong"), Nat, Nat,
              nlam("y", Nat, _add(_mul(nvar("a"), nvar("b")), nvar("y"))),
              _mul(nvar("c"), nvar("a")),
              _mul(nvar("a"), nvar("c")),
              napp(nconst("mul_comm"), nvar("c"), nvar("a")))
    val = nlam("a", Nat,
               nlam("b", Nat,
                    nlam("c", Nat,
                         napp(nconst("eq_trans"), Nat,
                              _mul(nvar("a"), _add(nvar("b"), nvar("c"))),
                              _mul(_add(nvar("b"), nvar("c")), nvar("a")),
                              _add(_mul(nvar("a"), nvar("b")),
                                   _mul(nvar("a"), nvar("c"))),
                              h1,
                              napp(nconst("eq_trans"), Nat,
                                   _mul(_add(nvar("b"), nvar("c")), nvar("a")),
                                   _add(_mul(nvar("b"), nvar("a")),
                                        _mul(nvar("c"), nvar("a"))),
                                   _add(_mul(nvar("a"), nvar("b")),
                                        _mul(nvar("a"), nvar("c"))),
                                   h2,
                                   napp(nconst("eq_trans"), Nat,
                                        _add(_mul(nvar("b"), nvar("a")),
                                             _mul(nvar("c"), nvar("a"))),
                                        _add(_mul(nvar("a"), nvar("b")),
                                             _mul(nvar("c"), nvar("a"))),
                                        _add(_mul(nvar("a"), nvar("b")),
                                             _mul(nvar("a"), nvar("c"))),
                                        h3, h4))))))
    b.add_theorem("right_distrib", to_de_brujin(ty, []),
                  to_de_brujin(val, []))

    # -- mul_assoc : forall a b c, mul (mul a b) c = mul a (mul b c) -------------
    # induction on c (mul recurses on its second argument), with right_distrib
    # in the successor step.
    ty = npi("a", Nat,
             npi("b", Nat,
                 npi("c", Nat,
                     _n_eq(_mul(_mul(nvar("a"), nvar("b")), nvar("c")),
                           _mul(nvar("a"),
                                _mul(nvar("b"), nvar("c")))))))
    motive = nlam("k", Nat,
                  _n_eq(_mul(_mul(nvar("a"), nvar("b")), nvar("k")),
                        _mul(nvar("a"), _mul(nvar("b"), nvar("k")))))
    case_zero = _rfl(_mul(_mul(nvar("a"), nvar("b")), Zero))
    ih_ty = _n_eq(_mul(_mul(nvar("a"), nvar("b")), nvar("k")),
                  _mul(nvar("a"), _mul(nvar("b"), nvar("k"))))
    h1 = napp(nconst("mul_succ"), _mul(nvar("a"), nvar("b")), nvar("k"))
    s2 = napp(nconst("cong"), Nat, Nat,
              nlam("x", Nat, _add(nvar("x"), _mul(nvar("a"), nvar("b")))),
              _mul(_mul(nvar("a"), nvar("b")), nvar("k")),
              _mul(nvar("a"), _mul(nvar("b"), nvar("k"))),
              nvar("ih"))
    s3 = napp(nconst("eq_symm"), Nat,
              _mul(nvar("a"), _add(_mul(nvar("b"), nvar("k")), nvar("b"))),
              _add(_mul(nvar("a"), _mul(nvar("b"), nvar("k"))),
                   _mul(nvar("a"), nvar("b"))),
              napp(nconst("right_distrib"), nvar("a"),
                   _mul(nvar("b"), nvar("k")), nvar("b")))
    s4 = _rfl(_mul(nvar("a"), _add(_mul(nvar("b"), nvar("k")), nvar("b"))))
    case_succ = (
        nlam("k", Nat,
             nlam("ih", ih_ty,
                  napp(nconst("eq_trans"), Nat,
                       _mul(_mul(nvar("a"), nvar("b")), _succ(nvar("k"))),
                       _add(_mul(_mul(nvar("a"), nvar("b")), nvar("k")),
                            _mul(nvar("a"), nvar("b"))),
                       _mul(nvar("a"), _mul(nvar("b"), _succ(nvar("k")))),
                       h1,
                       napp(nconst("eq_trans"), Nat,
                            _add(_mul(_mul(nvar("a"), nvar("b")), nvar("k")),
                                 _mul(nvar("a"), nvar("b"))),
                            _add(_mul(nvar("a"), _mul(nvar("b"), nvar("k"))),
                                 _mul(nvar("a"), nvar("b"))),
                            _mul(nvar("a"), _mul(nvar("b"), _succ(nvar("k")))),
                            s2,
                            napp(nconst("eq_trans"), Nat,
                                 _add(_mul(nvar("a"), _mul(nvar("b"), nvar("k"))),
                                      _mul(nvar("a"), nvar("b"))),
                                 _mul(nvar("a"),
                                      _add(_mul(nvar("b"), nvar("k")),
                                           nvar("b"))),
                                 _mul(nvar("a"),
                                      _mul(nvar("b"), _succ(nvar("k")))),
                                 s3, s4))))))
    val = nlam("a", Nat,
               nlam("b", Nat,
                    nlam("c", Nat,
                         _nat_rec(motive, case_zero, case_succ, nvar("c")))))
    b.add_theorem("mul_assoc", to_de_brujin(ty, []), to_de_brujin(val, []))

    # -- one_mul : forall n, mul (succ zero) n = n ------------------------------
    # from mul_comm and mul_one
    ty = npi("n", Nat, _n_eq(_mul(_succ(Zero), nvar("n")), nvar("n")))
    val = nlam("n", Nat,
               napp(nconst("eq_trans"), Nat,
                    _mul(_succ(Zero), nvar("n")),
                    _mul(nvar("n"), _succ(Zero)),
                    nvar("n"),
                    napp(nconst("mul_comm"), _succ(Zero), nvar("n")),
                    napp(nconst("mul_one"), nvar("n"))))
    b.add_theorem("one_mul", to_de_brujin(ty, []), to_de_brujin(val, []))


def _prove_sub(env: Environment, b: TermBuilder) -> None:
    # Every lemma here is iota alone - the definitions recurse on a
    # constructor - so each proof is `rfl` and the kernel still checks it.

    # -- pred_zero : pred zero = zero -----------------------------------------
    ty = _n_eq(_pred(Zero), Zero)
    b.add_theorem("pred_zero", to_de_brujin(ty, []),
                  to_de_brujin(_rfl(_pred(Zero)), []))

    # -- pred_succ : forall n, pred (succ n) = n --------------------------------
    ty = npi("n", Nat, _n_eq(_pred(_succ(nvar("n"))), nvar("n")))
    b.add_theorem("pred_succ", to_de_brujin(ty, []),
                  to_de_brujin(nlam("n", Nat, _rfl(_pred(_succ(nvar("n"))))), []))

    # -- sub_zero : forall n, sub n zero = n ------------------------------------
    ty = npi("n", Nat, _n_eq(_sub(nvar("n"), Zero), nvar("n")))
    b.add_theorem("sub_zero", to_de_brujin(ty, []),
                  to_de_brujin(nlam("n", Nat, _rfl(_sub(nvar("n"), Zero))), []))

    # -- sub_succ : forall n m, sub n (succ m) = pred (sub n m) -----------------
    ty = npi("n", Nat,
             npi("m", Nat,
                 _n_eq(_sub(nvar("n"), _succ(nvar("m"))),
                       _pred(_sub(nvar("n"), nvar("m"))))))
    b.add_theorem("sub_succ", to_de_brujin(ty, []),
                  to_de_brujin(nlam("n", Nat,
                                    nlam("m", Nat,
                                         _rfl(_sub(nvar("n"),
                                                   _succ(nvar("m")))))), []))

    # -- succ_sub_one : forall n, sub (succ n) (succ zero) = n ------------------
    # sub_succ then sub_zero leave pred (succ n), which is n by pred_succ.
    ty = npi("n", Nat,
             _n_eq(_sub(_succ(nvar("n")), _succ(Zero)), nvar("n")))
    b.add_theorem("succ_sub_one", to_de_brujin(ty, []),
                  to_de_brujin(nlam("n", Nat,
                                    _rfl(_sub(_succ(nvar("n")),
                                              _succ(Zero)))), []))


def _prove_le(env: Environment, b: TermBuilder) -> None:
    # le_of_eq : forall a b, a = b -> a <= b
    ty = npi("a", Nat,
             npi("b", Nat,
                 nimp(_n_eq(nvar("a"), nvar("b")),
                      napp(nconst("Nat.le"), nvar("a"), nvar("b")))))
    val = nlam("a", Nat,
               nlam("b", Nat,
                    nlam("h", _n_eq(nvar("a"), nvar("b")),
                         napp(nconst("eq_subst"), Nat,
                              nvar("a"), nvar("b"),
                              nlam("x", Nat,
                                   napp(nconst("Nat.le"), nvar("a"), nvar("x"))),
                              nvar("h"),
                              napp(nconst("Nat.le.refl"), nvar("a"))))))
    b.add_theorem("le_of_eq", to_de_brujin(ty, []), to_de_brujin(val, []))

    # zero_le : forall m, zero <= m
    ty = npi("m", Nat, napp(nconst("Nat.le"), Zero, nvar("m")))
    motive = nlam("k", Nat, napp(nconst("Nat.le"), Zero, nvar("k")))
    case_refl = napp(nconst("Nat.le.refl"), Zero)
    case_step = nlam("k", Nat,
                     nlam("ih",
                          napp(nconst("Nat.le"), Zero, nvar("k")),
                          napp(nconst("Nat.le.step"), Zero, nvar("k"),
                               nvar("ih"))))
    val = nlam("m", Nat,
               _nat_rec(motive, case_refl, case_step, nvar("m")))
    b.add_theorem("zero_le", to_de_brujin(ty, []), to_de_brujin(val, []))

    # le_refl : forall n, n <= n   (the Nat.le.refl constructor)
    ty = npi("n", Nat, napp(nconst("Nat.le"), nvar("n"), nvar("n")))
    val = nlam("n", Nat, napp(nconst("Nat.le.refl"), nvar("n")))
    b.add_theorem("le_refl", to_de_brujin(ty, []), to_de_brujin(val, []))

    # le_step : forall n m, n <= m -> n <= succ m   (the Nat.le.step
    # constructor: this is the eliminator's step rule, exposed as a lemma)
    ty = npi("n", Nat,
             npi("m", Nat,
                 nimp(napp(nconst("Nat.le"), nvar("n"), nvar("m")),
                      napp(nconst("Nat.le"), nvar("n"), _succ(nvar("m"))))))
    val = nlam("n", Nat,
               nlam("m", Nat,
                    nlam("h", napp(nconst("Nat.le"), nvar("n"), nvar("m")),
                         napp(nconst("Nat.le.step"), nvar("n"), nvar("m"),
                              nvar("h")))))
    b.add_theorem("le_step", to_de_brujin(ty, []), to_de_brujin(val, []))

    # le_succ : forall n, n <= succ n
    ty = npi("n", Nat,
             napp(nconst("Nat.le"), nvar("n"), _succ(nvar("n"))))
    val = nlam("n", Nat,
               napp(nconst("Nat.le.step"), nvar("n"), nvar("n"),
                    napp(nconst("Nat.le.refl"), nvar("n"))))
    b.add_theorem("le_succ", to_de_brujin(ty, []), to_de_brujin(val, []))

    # le_trans : forall a b c, a <= b -> b <= c -> a <= c
    # by recursion on the second hypothesis, with motive `fun k => a <= k`
    ty = npi("a", Nat,
             npi("b", Nat,
                 npi("c", Nat,
                     nimp(napp(nconst("Nat.le"), nvar("a"), nvar("b")),
                          nimp(napp(nconst("Nat.le"), nvar("b"), nvar("c")),
                               napp(nconst("Nat.le"), nvar("a"),
                                    nvar("c")))))))
    # the motive of an indexed family takes the index *and* the target
    motive = nlam("k", Nat,
                  nlam("t", napp(nconst("Nat.le"), nvar("b"), nvar("k")),
                       napp(nconst("Nat.le"), nvar("a"), nvar("k"))))
    case_refl = nvar("h1")
    case_step = nlam("m", Nat,
                     nlam("h", napp(nconst("Nat.le"), nvar("b"), nvar("m")),
                          nlam("ih",
                               napp(nconst("Nat.le"), nvar("a"), nvar("m")),
                               napp(nconst("Nat.le.step"), nvar("a"),
                                    nvar("m"), nvar("ih")))))
    val = nlam("a", Nat,
               nlam("b", Nat,
                    nlam("c", Nat,
                         nlam("h1",
                              napp(nconst("Nat.le"), nvar("a"), nvar("b")),
                              nlam("h2",
                                   napp(nconst("Nat.le"), nvar("b"),
                                        nvar("c")),
                                   napp(nconst("Nat.le.rec"), nvar("b"),
                                        motive, case_refl, case_step,
                                        nvar("c"), nvar("h2")))))))
    b.add_theorem("le_trans", to_de_brujin(ty, []), to_de_brujin(val, []))
