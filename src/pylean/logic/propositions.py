"""Logical connectives and quantifiers as kernel declarations.

All declarations are propositional (``Prop``-sorted).  ``And`` satisfies
the singleton rule (large elimination), ``Or`` does not (small
elimination only) -- matching Coq/Lean.  Proof terms are built with named
terms (see :mod:`pylean.logic.named`) and kernel-checked on admission.
"""

from __future__ import annotations

from pylean.kernel import (
    Environment,
    Expr,
    Sort,
    Const,
    level_zero,
    level_param,
    level_one,
    declare_inductive,
    BinderInfo,
    DefDecl,
    TheoremDecl,
)
from pylean.logic.builder import TermBuilder
from pylean.logic.named import (
    nvar, nconst, nlam, npi, nimp, napp, ntelescope, n_lambdas, to_de_brujin,
    NSort, NConst,
)

Prop = Sort(level_zero())
NProp = NSort(level_zero())


def declare_logic(env: Environment) -> None:
    """Declare True, False, And, Or, Not, Iff, Exists and basic theorems."""
    b = TermBuilder(env)
    U = level_param("u")

    # True ------------------------------------------------------------------
    declare_inductive(env, "True", (), [], [],
                      [("True.intro", Const("True"))], level_zero())

    # False (empty) -----------------------------------------------------------
    declare_inductive(env, "False", (), [], [], [], level_zero())

    # And ----------------------------------------------------------------------
    and_intro = ntelescope(
        [("A", NProp, BinderInfo.IMPLICIT),
         ("B", NProp, BinderInfo.IMPLICIT),
         ("h1", nvar("A"), BinderInfo.DEFAULT),
         ("h2", nvar("B"), BinderInfo.DEFAULT)],
        napp(nconst("And"), nvar("A"), nvar("B")))
    declare_inductive(
        env, "And", (),
        [("A", Prop), ("B", Prop)],
        [],
        [("And.intro", to_de_brujin(and_intro, []))],
        level_zero())

    # Or ------------------------------------------------------------------------
    or_inl = ntelescope(
        [("A", NProp, BinderInfo.IMPLICIT),
         ("B", NProp, BinderInfo.IMPLICIT),
         ("h", nvar("A"), BinderInfo.DEFAULT)],
        napp(nconst("Or"), nvar("A"), nvar("B")))
    or_inr = ntelescope(
        [("A", NProp, BinderInfo.IMPLICIT),
         ("B", NProp, BinderInfo.IMPLICIT),
         ("h", nvar("B"), BinderInfo.DEFAULT)],
        napp(nconst("Or"), nvar("A"), nvar("B")))
    declare_inductive(
        env, "Or", (),
        [("A", Prop), ("B", Prop)],
        [],
        [("Or.inl", to_de_brujin(or_inl, [])),
         ("Or.inr", to_de_brujin(or_inr, []))],
        level_zero())

    # Not: A -> False (a definition) ----------------------------------------------
    b.add_def("Not", b.pi("A", Prop, Prop),
              to_de_brujin(nlam("A", NProp, npi("h", nvar("A"),
                                                nconst("False"))), []))

    # Iff: (A -> B) and (B -> A) ----------------------------------------------------
    iff_val = nlam("A", NProp,
                   nlam("B", NProp,
                        napp(nconst("And"),
                             nimp(nvar("A"), nvar("B")),
                             nimp(nvar("B"), nvar("A")))))
    b.add_def("Iff", b.pi("A", Prop, b.pi("B", Prop, Prop)),
              to_de_brujin(iff_val, []))

    # Exists: Sigma over a proposition ------------------------------------------------
    exists_intro = ntelescope(
        [("A", NSort(U), BinderInfo.IMPLICIT),
         ("P", npi("x", nvar("A"), NProp), BinderInfo.IMPLICIT),
         ("w", nvar("A"), BinderInfo.DEFAULT),
         ("h", napp(nvar("P"), nvar("w")), BinderInfo.DEFAULT)],
        napp(nconst("Exists", U), nvar("A"), nvar("P")))
    # param types must be converted with the previous parameters in scope
    exists_params = [
        ("A", to_de_brujin(NSort(U), [])),
        ("P", to_de_brujin(npi("x", nvar("A"), NProp), ["A"])),
    ]
    declare_inductive(
        env, "Exists", ("u",),
        exists_params,
        [],
        [("Exists.intro", to_de_brujin(exists_intro, []))],
        level_zero())

    _prove_basic(env, b)


def n_to_kernel(t) -> Expr:
    return to_de_brujin(t, [])


def _prove_basic(env: Environment, b: TermBuilder) -> None:
    FalseC = nconst("False")
    NotC = nconst("Not")
    U = level_param("u")

    # False.elim : {C : Sort u} -> False -> C
    elim_ty = ntelescope(
        [("C", NSort(U), BinderInfo.IMPLICIT),
         ("h", FalseC, BinderInfo.DEFAULT)],
        nvar("C"))
    elim_val = n_lambdas(
        [("C", NSort(U)), ("h", FalseC)],
        napp(nconst("False.rec", U),
             nlam("_", FalseC, nvar("C")),
             nvar("h")))
    b.add_def("False.elim", n_to_kernel(elim_ty), n_to_kernel(elim_val),
              levels=("u",))

    # absurd : {A : Prop} -> a -> Not a -> {C : Sort u} -> C
    # (universe polymorphic: elimination into any sort, including Prop)
    absurd_ty = ntelescope(
        [("A", NProp, BinderInfo.IMPLICIT),
         ("a", nvar("A"), BinderInfo.DEFAULT),
         ("na", napp(NotC, nvar("A")), BinderInfo.DEFAULT),
         ("C", NSort(U), BinderInfo.IMPLICIT)],
        nvar("C"))
    absurd_val = n_lambdas(
        [("A", NProp), ("a", nvar("A")),
         ("na", napp(NotC, nvar("A"))), ("C", NSort(U))],
        napp(nconst("False.elim", U),
             nvar("C"),
             napp(nvar("na"), nvar("a"))))
    b.add_def("absurd", n_to_kernel(absurd_ty), n_to_kernel(absurd_val),
              levels=("u",))

    # imp_refl : Pi (A : Prop), A -> A
    imp_refl_ty = npi("A", NProp, nimp(nvar("A"), nvar("A")))
    imp_refl_val = nlam("A", NProp, nlam("h", nvar("A"), nvar("h")))
    b.add_theorem("imp_refl", n_to_kernel(imp_refl_ty),
                  n_to_kernel(imp_refl_val))

    # imp_trans : Pi A B C : Prop, (A -> B) -> (B -> C) -> A -> C
    imp_trans_ty = ntelescope(
        [("A", NProp, BinderInfo.DEFAULT), ("B", NProp, BinderInfo.DEFAULT),
         ("C", NProp, BinderInfo.DEFAULT),
         ("hab", nimp(nvar("A"), nvar("B")), BinderInfo.DEFAULT),
         ("hbc", nimp(nvar("B"), nvar("C")), BinderInfo.DEFAULT),
         ("ha", nvar("A"), BinderInfo.DEFAULT)],
        nvar("C"))
    imp_trans_val = n_lambdas(
        [("A", NProp), ("B", NProp), ("C", NProp),
         ("hab", nimp(nvar("A"), nvar("B"))),
         ("hbc", nimp(nvar("B"), nvar("C"))), ("ha", nvar("A"))],
        napp(nvar("hbc"), napp(nvar("hab"), nvar("ha"))))
    b.add_theorem("imp_trans", n_to_kernel(imp_trans_ty),
                  n_to_kernel(imp_trans_val))

    # nneg : Pi (A : Prop) (a : A), Not (Not A)
    nneg_ty = npi("A", NProp,
                  npi("a", nvar("A"),
                      napp(NotC, napp(NotC, nvar("A")))))
    nneg_val = n_lambdas(
        [("A", NProp), ("a", nvar("A"))],
        nlam("hna", napp(NotC, nvar("A")),
             napp(nvar("hna"), nvar("a"))))
    b.add_theorem("nneg", n_to_kernel(nneg_ty), n_to_kernel(nneg_val))

    # and_elim_left / and_elim_right via the large-eliminating And.rec
    and_left_ty = ntelescope(
        [("A", NProp, BinderInfo.IMPLICIT), ("B", NProp, BinderInfo.IMPLICIT),
         ("h", napp(nconst("And"), nvar("A"), nvar("B")),
          BinderInfo.DEFAULT)],
        nvar("A"))
    and_left_val = n_lambdas(
        [("A", NProp), ("B", NProp),
         ("h", napp(nconst("And"), nvar("A"), nvar("B")))],
        napp(nconst("And.rec", level_zero()),
             nvar("A"), nvar("B"),
             nlam("_h", napp(nconst("And"),
                             nvar("A"), nvar("B")),
                  nvar("A")),
             nlam("h1", nvar("A"), nlam("h2", nvar("B"), nvar("h1"))),
             nvar("h")))
    b.add_def("and_elim_left", n_to_kernel(and_left_ty),
              n_to_kernel(and_left_val))

    and_right_val = n_lambdas(
        [("A", NProp), ("B", NProp),
         ("h", napp(nconst("And"), nvar("A"), nvar("B")))],
        napp(nconst("And.rec", level_zero()),
             nvar("A"), nvar("B"),
             nlam("_h", napp(nconst("And"),
                             nvar("A"), nvar("B")),
                  nvar("B")),
             nlam("h1", nvar("A"), nlam("h2", nvar("B"), nvar("h2"))),
             nvar("h")))
    and_right_ty = ntelescope(
        [("A", NProp, BinderInfo.IMPLICIT), ("B", NProp, BinderInfo.IMPLICIT),
         ("h", napp(nconst("And"), nvar("A"), nvar("B")),
          BinderInfo.DEFAULT)],
        nvar("B"))
    b.add_def("and_elim_right", n_to_kernel(and_right_ty),
              n_to_kernel(and_right_val))

    # or_elim : Pi A B C, (A -> C) -> (B -> C) -> (Or A B) -> C
    or_elim_ty = ntelescope(
        [("A", NProp, BinderInfo.DEFAULT), ("B", NProp, BinderInfo.DEFAULT),
         ("C", NProp, BinderInfo.DEFAULT),
         ("hac", nimp(nvar("A"), nvar("C")), BinderInfo.DEFAULT),
         ("hbc", nimp(nvar("B"), nvar("C")), BinderInfo.DEFAULT),
         ("h", napp(nconst("Or"), nvar("A"), nvar("B")),
          BinderInfo.DEFAULT)],
        nvar("C"))
    or_elim_val = n_lambdas(
        [("A", NProp), ("B", NProp), ("C", NProp),
         ("hac", nimp(nvar("A"), nvar("C"))),
         ("hbc", nimp(nvar("B"), nvar("C"))),
         ("h", napp(nconst("Or"), nvar("A"), nvar("B")))],
        napp(nconst("Or.rec"),
             nvar("A"), nvar("B"),
             nlam("_h", napp(nconst("Or"),
                             nvar("A"), nvar("B")),
                  nvar("C")),
             nvar("hac"), nvar("hbc"), nvar("h")))
    b.add_def("or_elim", n_to_kernel(or_elim_ty), n_to_kernel(or_elim_val))

    # and_intro is a constructor; provide friendly theorem wrappers
    # conjunct1/2 as aliases already covered; add iff introduction shape
    # true_ne_false is not provable without funext -- documented limitation.


# -- proposition constructors (used by the frontend and tactics) ----------------


def mk_and(a: Expr, bb: Expr) -> Expr:
    return _mk_conn("And", a, bb)


def mk_or(a: Expr, bb: Expr) -> Expr:
    return _mk_conn("Or", a, bb)


def _mk_conn(name: str, a: Expr, bb: Expr) -> Expr:
    from pylean.kernel import App, app_n
    # And / Or / Iff are propositional connectives declared WITHOUT
    # universe parameters, so the constant carries no level arguments
    # (a level-arg mismatch makes the constant untypeable and breaks
    # conversion against the constructor types).
    return app_n(Const(name), [a, bb])


def mk_not(a: Expr) -> Expr:
    from pylean.kernel import App
    return App(Const("Not"), a)


def mk_iff(a: Expr, bb: Expr) -> Expr:
    return _mk_conn("Iff", a, bb)


def mk_forall(name: str, ty: Expr, body: Expr) -> Expr:
    from pylean.kernel import Pi
    return Pi(name, ty, body)


def mk_exists(ty: Expr, pred: Expr) -> Expr:
    """``Exists ty pred`` where ``pred : ty -> Prop``."""
    return _mk_conn("Exists", ty, pred)


def mk_eq(ty: Expr, a: Expr, bb: Expr) -> Expr:
    from pylean.kernel import app_n
    return app_n(Const("Eq", (level_one(),)), [ty, a, bb])


def mk_true() -> Expr:
    return Const("True")


def mk_false() -> Expr:
    return Const("False")


def implies(a: Expr, bb: Expr) -> Expr:
    from pylean.kernel import Pi
    return Pi("_h", a, bb)
