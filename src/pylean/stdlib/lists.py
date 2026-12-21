"""Standard library, part 3: lists.

Declares ``List`` (parameterised by a type) with ``append`` and
``length``, and proves the standard list lemmas.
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
    nvar, nconst, nlam, npi, napp, ntelescope, to_de_brujin, NSort,
)

U1 = level_one()


def _nil(a):
    return napp(nconst("List.nil", U1), a)


def _cons(a, head, tail):
    return napp(nconst("List.cons", U1), a, head, tail)


def _lst(a):
    return napp(nconst("List", U1), a)


def _append(a, xs, ys):
    return napp(nconst("List.append", level_one()), a, xs, ys)


def _length(a, xs):
    return napp(nconst("List.length", level_one()), a, xs)


def _n_eq(a, xs, ys):
    return napp(nconst("Eq", level_one()), _lst(a), xs, ys)


def _nat_eq(x, y):
    return napp(nconst("Eq", U1), nconst("Nat"), x, y)


def _lrefl(a, term):
    return napp(nconst("Eq.refl", level_one()), _lst(a), term)


def _list_rec(a, motive, case_nil, case_cons, target):
    # all proof recursions in this module eliminate into Prop
    return napp(nconst("List.rec", U1, level_zero()), a, motive, case_nil,
                case_cons, target)


def declare_lists(env: Environment) -> None:
    b = TermBuilder(env)
    U = level_param("u")

    # constructor types must reference List at the inductive's own universe
    # parameter u (not a concrete level)
    Lu = nconst("List", U)
    list_nil = ntelescope(
        [("A", NSort(U), BinderInfo.IMPLICIT)],
        napp(Lu, nvar("A")))
    list_cons = ntelescope(
        [("A", NSort(U), BinderInfo.IMPLICIT),
         ("head", nvar("A"), BinderInfo.DEFAULT),
         ("tail", napp(Lu, nvar("A")), BinderInfo.DEFAULT)],
        napp(Lu, nvar("A")))
    declare_inductive(
        env, "List", ("u",),
        [("A", Sort(U))],
        [],
        [("List.nil", to_de_brujin(list_nil, [])),
         ("List.cons", to_de_brujin(list_cons, []))],
        Sort(U).level.normalize())

    # append : List A -> List A -> List A   (recursion on the first list)
    # universe-polynomial: A : Sort u and every List node is at u
    Lu = nconst("List", U)
    def _ulst(x):
        return napp(Lu, x)
    def _unil(x):
        return napp(nconst("List.nil", U), x)
    def _ucons(a, h, t):
        return napp(nconst("List.cons", U), a, h, t)
    append_body = napp(nconst("List.rec", U, U),
                       nvar("A"),
                       nlam("l", _ulst(nvar("A")), _ulst(nvar("A"))),
                       nvar("ys"),
                       nlam("h", nvar("A"),
                            nlam("t", _ulst(nvar("A")),
                                 nlam("ih", _ulst(nvar("A")),
                                      _ucons(nvar("A"), nvar("h"),
                                             nvar("ih"))))),
                       nvar("xs"))
    append_val = nlam("A", NSort(U),
                      nlam("xs", _ulst(nvar("A")),
                           nlam("ys", _ulst(nvar("A")),
                                append_body)))
    append_ty = npi("A", NSort(U),
                    npi("xs", _ulst(nvar("A")),
                        npi("ys", _ulst(nvar("A")), _ulst(nvar("A")))))
    b.add_def("List.append", to_de_brujin(append_ty, []),
              to_de_brujin(append_val, []), levels=("u",))

    # length : List A -> Nat
    length_body = napp(nconst("List.rec", U, level_one()),
                       nvar("A"),
                       nlam("l", _ulst(nvar("A")), nconst("Nat")),
                       nconst("Nat.zero"),
                       nlam("h", nvar("A"),
                            nlam("t", _ulst(nvar("A")),
                                 nlam("ih", nconst("Nat"),
                                      napp(nconst("Nat.succ"), nvar("ih"))))),
                       nvar("xs"))
    length_val = nlam("A", NSort(U),
                      nlam("xs", _ulst(nvar("A")), length_body))
    length_ty = npi("A", NSort(U), npi("xs", _ulst(nvar("A")), nconst("Nat")))
    b.add_def("List.length", to_de_brujin(length_ty, []),
              to_de_brujin(length_val, []), levels=("u",))

    _prove_lists(env, b)


def _prove_lists(env: Environment, b: TermBuilder) -> None:
    # -- nil_append : forall A ys, append nil ys = ys  (rfl) -------------------
    ty = npi("A", NSort(U1),
             npi("ys", _lst(nvar("A")),
                 _n_eq(nvar("A"),
                       _append(nvar("A"), _nil(nvar("A")), nvar("ys")),
                       nvar("ys"))))
    val = nlam("A", NSort(U1),
               nlam("ys", _lst(nvar("A")),
                    _lrefl(nvar("A"),
                           _append(nvar("A"), _nil(nvar("A")), nvar("ys")))))
    b.add_theorem("nil_append", to_de_brujin(ty, []), to_de_brujin(val, []))

    # -- append_nil : forall A xs, append xs nil = xs ---------------------------
    ty = npi("A", NSort(U1),
             npi("xs", _lst(nvar("A")),
                 _n_eq(nvar("A"),
                       _append(nvar("A"), nvar("xs"), _nil(nvar("A"))),
                       nvar("xs"))))
    motive = nlam("l", _lst(nvar("A")),
                  _n_eq(nvar("A"),
                        _append(nvar("A"), nvar("l"), _nil(nvar("A"))),
                        nvar("l")))
    case_nil = _lrefl(nvar("A"),
                      _append(nvar("A"), _nil(nvar("A")), _nil(nvar("A"))))
    ih_ty = _n_eq(nvar("A"),
                  _append(nvar("A"), nvar("t"), _nil(nvar("A"))),
                  nvar("t"))
    cons_fn = nlam("l", _lst(nvar("A")),
                   _cons(nvar("A"), nvar("h"), nvar("l")))
    case_cons = nlam("h", nvar("A"),
                     nlam("t", _lst(nvar("A")),
                          nlam("ih", ih_ty,
                               napp(nconst("cong"),
                                    _lst(nvar("A")), _lst(nvar("A")),
                                    cons_fn,
                                    _append(nvar("A"), nvar("t"), _nil(nvar("A"))),
                                    nvar("t"),
                                    nvar("ih")))))
    val = nlam("A", NSort(U1),
               nlam("xs", _lst(nvar("A")),
                    _list_rec(nvar("A"), motive, case_nil, case_cons,
                              nvar("xs"))))
    b.add_theorem("append_nil", to_de_brujin(ty, []), to_de_brujin(val, []))

    # -- append_assoc -------------------------------------------------------------
    ty = npi("A", NSort(U1),
             npi("xs", _lst(nvar("A")),
                  npi("ys", _lst(nvar("A")),
                       npi("zs", _lst(nvar("A")),
                            _n_eq(nvar("A"),
                                  _append(nvar("A"),
                                          _append(nvar("A"), nvar("xs"), nvar("ys")),
                                          nvar("zs")),
                                  _append(nvar("A"), nvar("xs"),
                                          _append(nvar("A"), nvar("ys"), nvar("zs"))))))))
    motive = nlam("l", _lst(nvar("A")),
                  _n_eq(nvar("A"),
                        _append(nvar("A"),
                                _append(nvar("A"), nvar("l"), nvar("ys")),
                                nvar("zs")),
                        _append(nvar("A"), nvar("l"),
                                _append(nvar("A"), nvar("ys"), nvar("zs")))))
    case_nil = _lrefl(nvar("A"),
                      _append(nvar("A"),
                              _append(nvar("A"), _nil(nvar("A")), nvar("ys")),
                              nvar("zs")))
    ih_ty = _n_eq(nvar("A"),
                  _append(nvar("A"),
                          _append(nvar("A"), nvar("t"), nvar("ys")),
                          nvar("zs")),
                  _append(nvar("A"), nvar("t"),
                          _append(nvar("A"), nvar("ys"), nvar("zs"))))
    cons_fn = nlam("l", _lst(nvar("A")),
                   _cons(nvar("A"), nvar("h"), nvar("l")))
    case_cons = nlam("h", nvar("A"),
                     nlam("t", _lst(nvar("A")),
                          nlam("ih", ih_ty,
                               napp(nconst("cong"),
                                    _lst(nvar("A")), _lst(nvar("A")),
                                    cons_fn,
                                    _append(nvar("A"),
                                            _append(nvar("A"), nvar("t"), nvar("ys")),
                                            nvar("zs")),
                                    _append(nvar("A"), nvar("t"),
                                            _append(nvar("A"), nvar("ys"), nvar("zs"))),
                                    nvar("ih")))))
    val = nlam("A", NSort(U1),
               nlam("xs", _lst(nvar("A")),
                    nlam("ys", _lst(nvar("A")),
                         nlam("zs", _lst(nvar("A")),
                              _list_rec(nvar("A"), motive, case_nil,
                                        case_cons, nvar("xs"))))))
    b.add_theorem("append_assoc", to_de_brujin(ty, []), to_de_brujin(val, []))

    # -- length_append --------------------------------------------------------------
    ty = npi("A", NSort(U1),
             npi("xs", _lst(nvar("A")),
                  npi("ys", _lst(nvar("A")),
                       _nat_eq(_length(nvar("A"),
                                       _append(nvar("A"), nvar("xs"), nvar("ys"))),
                               napp(nconst("Nat.add"),
                                    _length(nvar("A"), nvar("xs")),
                                    _length(nvar("A"), nvar("ys")))))))
    motive = nlam("l", _lst(nvar("A")),
                  _nat_eq(_length(nvar("A"),
                                  _append(nvar("A"), nvar("l"), nvar("ys"))),
                          napp(nconst("Nat.add"),
                               _length(nvar("A"), nvar("l")),
                               _length(nvar("A"), nvar("ys")))))
    case_nil = _lrefl_nat(_length(nvar("A"),
                                  _append(nvar("A"), _nil(nvar("A")), nvar("ys"))))
    ih_ty = _nat_eq(_length(nvar("A"), _append(nvar("A"), nvar("t"), nvar("ys"))),
                    napp(nconst("Nat.add"), _length(nvar("A"), nvar("t")),
                         _length(nvar("A"), nvar("ys"))))
    case_cons = nlam("h", nvar("A"),
                     nlam("t", _lst(nvar("A")),
                          nlam("ih", ih_ty,
                               napp(nconst("cong"),
                                    nconst("Nat"), nconst("Nat"),
                                    nconst("Nat.succ"),
                                    _length(nvar("A"),
                                            _append(nvar("A"), nvar("t"), nvar("ys"))),
                                    napp(nconst("Nat.add"),
                                         _length(nvar("A"), nvar("t")),
                                         _length(nvar("A"), nvar("ys"))),
                                    nvar("ih")))))
    val = nlam("A", NSort(U1),
               nlam("xs", _lst(nvar("A")),
                    nlam("ys", _lst(nvar("A")),
                         _list_rec(nvar("A"), motive, case_nil, case_cons,
                                   nvar("xs")))))
    b.add_theorem("length_append", to_de_brujin(ty, []), to_de_brujin(val, []))


def _lrefl_nat(term):
    return napp(nconst("Eq.refl", U1), nconst("Nat"), term)
