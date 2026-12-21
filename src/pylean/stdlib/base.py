"""Standard library, part 1: the base environment.

Declares ``Nat``, ``Eq`` and the fundamental equality lemmas
(``eq_symm``, ``eq_trans``, ``cong``, ``eq_subst``), all with explicit
kernel-checked proof terms built from ``Eq.rec``.
"""

from __future__ import annotations

from pylean.kernel import (
    Environment,
    Sort,
    Const,
    level_zero,
    level_one,
    level_param,
    declare_inductive,
    BinderInfo,
)
from pylean.logic.builder import TermBuilder
from pylean.logic.named import (
    nvar, nconst, nlam, npi, nimp, napp, ntelescope, n_lambdas,
    to_de_brujin, NSort,
)
from pylean.logic.propositions import declare_logic

NProp = NSort(level_zero())


def _ty1() -> NSort:
    return NSort(level_one())


def _lv1():
    """The raw universe level ``1`` (for nconst level arguments)."""
    return level_one()


def _n_eq(ty, a, b):
    return napp(nconst("Eq", _lv1()), ty, a, b)


def _n_eq_refl(ty, a):
    return napp(nconst("Eq.refl", _lv1()), ty, a)


def declare_base(env: Environment) -> None:
    """Declare Nat, Eq and the basic equality lemmas."""
    b = TermBuilder(env)
    U = level_param("u")

    # -- Nat -----------------------------------------------------------------
    nat_succ = ntelescope(
        [("n", nconst("Nat"), BinderInfo.DEFAULT)],
        nconst("Nat"))
    declare_inductive(
        env, "Nat", (), [], [],
        [("Nat.zero", to_de_brujin(nconst("Nat"), [])),
         ("Nat.succ", to_de_brujin(nat_succ, []))],
        level_one())

    # -- Eq ------------------------------------------------------------------
    # params: A : Type, a : A ; indices: b : A.  Index/param types are
    # converted with the accumulated telescope in scope (innermost first).
    eq_refl_ty = ntelescope(
        [("A", NSort(U), BinderInfo.IMPLICIT),
         ("a", nvar("A"), BinderInfo.DEFAULT)],
        napp(nconst("Eq", U), nvar("A"), nvar("a"), nvar("a")))
    declare_inductive(
        env, "Eq", ("u",),
        [("A", Sort(U)), ("a", to_de_brujin(nvar("A"), ["A"]))],
        [("b", to_de_brujin(nvar("A"), ["a", "A"]))],
        [("Eq.refl", to_de_brujin(eq_refl_ty, []))],
        level_zero())

    # -- equality lemmas ---------------------------------------------------------
    # eq_symm : {A : Type} {a b : A} -> a = b -> b = a
    eq_symm_ty = ntelescope(
        [("A", _ty1(), BinderInfo.IMPLICIT),
         ("a", nvar("A"), BinderInfo.IMPLICIT),
         ("b", nvar("A"), BinderInfo.IMPLICIT),
         ("h", _n_eq(nvar("A"), nvar("a"), nvar("b")), BinderInfo.DEFAULT)],
        _n_eq(nvar("A"), nvar("b"), nvar("a")))
    eq_symm_val = n_lambdas(
        [("A", _ty1()), ("a", nvar("A")), ("b", nvar("A")),
         ("h", _n_eq(nvar("A"), nvar("a"), nvar("b")))],
        napp(nconst("Eq.rec", _lv1(), level_zero()),
             nvar("A"), nvar("a"),
             nlam("__b", nvar("A"),
                  nlam("__h", _n_eq(nvar("A"), nvar("a"), nvar("__b")),
                       _n_eq(nvar("A"), nvar("__b"), nvar("a")))),
             _n_eq_refl(nvar("A"), nvar("a")),
             nvar("b"), nvar("h")))
    b.add_theorem("eq_symm", to_de_brujin(eq_symm_ty, []),
                  to_de_brujin(eq_symm_val, []))

    # eq_subst (transport) : {A} {a b} (P : A -> Prop) -> a = b -> P a -> P b
    subst_ty = ntelescope(
        [("A", _ty1(), BinderInfo.IMPLICIT),
         ("a", nvar("A"), BinderInfo.IMPLICIT),
         ("b", nvar("A"), BinderInfo.IMPLICIT),
         ("P", npi("x", nvar("A"), NProp), BinderInfo.IMPLICIT),
         ("h", _n_eq(nvar("A"), nvar("a"), nvar("b")), BinderInfo.DEFAULT),
         ("ha", napp(nvar("P"), nvar("a")), BinderInfo.DEFAULT)],
        napp(nvar("P"), nvar("b")))
    subst_val = n_lambdas(
        [("A", _ty1()), ("a", nvar("A")), ("b", nvar("A")),
         ("P", npi("x", nvar("A"), NProp)),
         ("h", _n_eq(nvar("A"), nvar("a"), nvar("b"))),
         ("ha", napp(nvar("P"), nvar("a")))],
        napp(nconst("Eq.rec", _lv1(), level_zero()),
             nvar("A"), nvar("a"),
             nlam("__b", nvar("A"),
                  nlam("__h", _n_eq(nvar("A"), nvar("a"), nvar("__b")),
                       napp(nvar("P"), nvar("__b")))),
             nvar("ha"),
             nvar("b"), nvar("h")))
    b.add_theorem("eq_subst", to_de_brujin(subst_ty, []),
                  to_de_brujin(subst_val, []))

    # eq_trans : {A} {a b c} -> a = b -> b = c -> a = c
    eq_trans_ty = ntelescope(
        [("A", _ty1(), BinderInfo.IMPLICIT),
         ("a", nvar("A"), BinderInfo.IMPLICIT),
         ("b", nvar("A"), BinderInfo.IMPLICIT),
         ("c", nvar("A"), BinderInfo.IMPLICIT),
         ("h1", _n_eq(nvar("A"), nvar("a"), nvar("b")), BinderInfo.DEFAULT),
         ("h2", _n_eq(nvar("A"), nvar("b"), nvar("c")), BinderInfo.DEFAULT)],
        _n_eq(nvar("A"), nvar("a"), nvar("c")))
    eq_trans_val = n_lambdas(
        [("A", _ty1()), ("a", nvar("A")), ("b", nvar("A")), ("c", nvar("A")),
         ("h1", _n_eq(nvar("A"), nvar("a"), nvar("b"))),
         ("h2", _n_eq(nvar("A"), nvar("b"), nvar("c")))],
        napp(nconst("eq_subst"),
             nvar("A"), nvar("b"), nvar("c"),
             nlam("__x", nvar("A"), _n_eq(nvar("A"), nvar("a"), nvar("__x"))),
             nvar("h2"), nvar("h1")))
    b.add_theorem("eq_trans", to_de_brujin(eq_trans_ty, []),
                  to_de_brujin(eq_trans_val, []))

    # cong : {A B} (f : A -> B) {a b} -> a = b -> f a = f b
    cong_ty = ntelescope(
        [("A", _ty1(), BinderInfo.IMPLICIT),
         ("B", _ty1(), BinderInfo.IMPLICIT),
         ("f", npi("x", nvar("A"), nvar("B")), BinderInfo.IMPLICIT),
         ("a", nvar("A"), BinderInfo.IMPLICIT),
         ("b", nvar("A"), BinderInfo.IMPLICIT),
         ("h", _n_eq(nvar("A"), nvar("a"), nvar("b")), BinderInfo.DEFAULT)],
        _n_eq(nvar("B"),
              napp(nvar("f"), nvar("a")),
              napp(nvar("f"), nvar("b"))))
    cong_val = n_lambdas(
        [("A", _ty1()), ("B", _ty1()),
         ("f", npi("x", nvar("A"), nvar("B"))),
         ("a", nvar("A")), ("b", nvar("A")),
         ("h", _n_eq(nvar("A"), nvar("a"), nvar("b")))],
        napp(nconst("Eq.rec", _lv1(), level_zero()),
             nvar("A"), nvar("a"),
             nlam("__b", nvar("A"),
                  nlam("__h", _n_eq(nvar("A"), nvar("a"), nvar("__b")),
                       _n_eq(nvar("B"),
                             napp(nvar("f"), nvar("a")),
                             napp(nvar("f"), nvar("__b"))))),
             _n_eq_refl(nvar("B"), napp(nvar("f"), nvar("a"))),
             nvar("b"), nvar("h")))
    b.add_theorem("cong", to_de_brujin(cong_ty, []),
                  to_de_brujin(cong_val, []))

    # congr_arg_of : convenience for congruence under a two-argument f,
    # derived: f a b = f a' b' when a = a' (first argument congruence)
    # (used by the rewriting engine)

    # Bool ---------------------------------------------------------------------
    bool_true = ntelescope([("b", nconst("Bool"), BinderInfo.DEFAULT)],
                           nconst("Bool"))
    declare_inductive(
        env, "Bool", (), [], [],
        [("Bool.true", to_de_brujin(bool_true, [])),
         ("Bool.false", to_de_brujin(bool_true, []))],
        level_one())

    # True / False / And / Or / Not / Iff / Exists -------------------------------
    declare_logic(env)
