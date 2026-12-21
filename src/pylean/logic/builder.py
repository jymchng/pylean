"""Term builder helpers for constructing kernel-checked proof terms.

This module is *untrusted*: everything it produces must pass through the
kernel.  It merely makes building de Bruijn terms by hand less error
prone.
"""

from __future__ import annotations

from typing import List, Optional, Sequence, Tuple

from pylean.kernel import (
    Environment,
    Expr,
    Sort,
    Var,
    Const,
    App,
    Lam,
    Pi,
    BinderInfo,
    TypeChecker,
    Reducer,
    level_zero,
    level_one,
    level_param,
    app_n,
    declare_inductive,
    DefDecl,
    TheoremDecl,
    AxiomDecl,
)
from pylean.kernel.recursion import check_structural_recursion


class TermBuilder:
    """Convenience layer over the raw kernel constructors."""

    def __init__(self, env: Environment) -> None:
        self.env = env
        self.tc = TypeChecker(env)
        self.reducer = Reducer(env)

    # -- raw combinators ---------------------------------------------------
    def var(self, i: int) -> Expr:
        return Var(i)

    def lam(self, name: str, ty: Expr, body: Expr) -> Expr:
        return Lam(name, ty, body)

    def lam_n(self, binders: Sequence[Tuple[str, Expr]], body: Expr) -> Expr:
        result = body
        for name, ty in reversed(binders):
            result = Lam(name, ty, result)
        return result

    def pi(self, name: str, ty: Expr, body: Expr,
           info: BinderInfo = BinderInfo.DEFAULT) -> Expr:
        return Pi(name, ty, body, info)

    def pi_n(self, binders: Sequence[Tuple[str, Expr, BinderInfo]],
             body: Expr) -> Expr:
        result = body
        for name, ty, info in reversed(binders):
            result = Pi(name, ty, result, info)
        return result

    def app(self, fn: Expr, *args: Expr) -> Expr:
        return app_n(fn, list(args))

    def imp(self, a: Expr, b: Expr) -> Expr:
        """``A -> B`` where both ``a`` and ``b`` are written in the *outer*
        scope; the codomain is lifted under the anonymous binder."""
        from pylean.kernel.substitution import lift
        return Pi("_h", a, lift(b, 1))

    def const(self, name: str, *levels) -> Expr:
        return Const(name, tuple(levels))

    def const0(self, name: str) -> Expr:
        return Const(name)

    # -- const application by name ------------------------------------------
    def named(self, name: str, *args: Expr) -> Expr:
        decl = self.env.get(name)
        return app_n(Const(name, tuple(level_param(lv) for lv in decl.levels)),
                     list(args))

    # -- declaration helpers --------------------------------------------------
    def add_def(self, name: str, ty: Expr, value: Expr,
                levels: Tuple[str, ...] = ()) -> DefDecl:
        check_structural_recursion(self.env, DefDecl(name, levels, ty, value))
        self.tc.check_declaration(DefDecl(name, levels, ty, value))
        return self.env.add(DefDecl(name, levels, ty, value))

    def add_theorem(self, name: str, prop: Expr, proof: Expr) -> TheoremDecl:
        decl = TheoremDecl(name, (), prop, proof)
        self.tc.check_declaration(decl)
        return self.env.add(decl)

    def add_axiom(self, name: str, prop: Expr, comment: str = "") -> AxiomDecl:
        decl = AxiomDecl(name, (), prop, comment)
        self.tc.check_declaration(decl)
        return self.env.add(decl)

    # -- numerals ----------------------------------------------------------------
    def nat_numeral(self, n: int, nat: str = "Nat",
                    zero: str = "Nat.zero", succ: str = "Nat.succ") -> Expr:
        if n < 0:
            raise ValueError("natural numerals are non-negative")
        result: Expr = Const(zero)
        for _ in range(n):
            result = App(Const(succ), result)
        return result

    # -- equality helpers (Eq from the standard library) ---------------------------
    def _ty_level(self, ty: Expr):
        from pylean.kernel.universes import Level
        s = self.reducer.whnf(self.tc.infer(ty))
        if not isinstance(s, Sort):
            raise ValueError("expected a type")
        return s.level

    def eq_type(self, ty: Expr, a: Expr, b: Expr) -> Expr:
        """``@Eq ty a b``."""
        return self.app(self.const("Eq", self._ty_level(ty)), ty, a, b)

    def eq_refl(self, ty: Expr, a: Expr) -> Expr:
        return self.app(self.const("Eq.refl", self._ty_level(ty)), ty, a)

    def eq_subst(self, motive: Expr, a: Expr, b: Expr, h: Expr,
                 proof_of_a: Expr, ty: Expr) -> Expr:
        """Transport ``proof_of_a : motive a h'`` along ``h : Eq ty a b``.

        ``motive`` is the two-argument family ``ty -> Eq ty a _ -> Prop``
        expected by ``Eq.rec``; the result proves ``motive b h``.
        """
        ty_level = self._ty_level(ty)
        rec = self.const("Eq.rec", ty_level, ty_level)
        return self.app(rec, ty, a, motive, proof_of_a, b, h)

    def cong(self, f: Expr, domain: Expr, h: Expr, a: Expr, b: Expr) -> Expr:
        """From ``h : Eq domain a b`` derive ``Eq codomain (f a) (f b)``.

        The codomain type of ``f`` is inferred.
        """
        from pylean.kernel.substitution import lift
        f_ty = self.reducer.whnf(self.tc.infer(f))
        codomain = f_ty.codomain
        # the motive body lives under two binders (__b, __h)
        f2 = lift(f, 2)
        a2 = lift(a, 2)
        cod2 = lift(codomain, 2)
        dom2 = lift(domain, 2)
        motive = self.lam("__b", domain,
                          self.lam("__h", self.eq_type(dom2, a2, Var(1)),
                                   self.eq_type(cod2, App(f2, a2),
                                                App(f2, Var(1)))))
        refl = self.eq_refl(codomain, App(f, a))
        return self.eq_subst(motive, a, b, h, refl, domain)

    def eq_symm(self, ty: Expr, a: Expr, b: Expr, h: Expr) -> Expr:
        """From ``h : Eq ty a b`` derive ``Eq ty b a``."""
        from pylean.kernel.substitution import lift
        a2 = lift(a, 2)
        motive = self.lam("__b", ty,
                          self.lam("__h", self.eq_type(lift(ty, 2), a2, Var(1)),
                                   self.eq_type(lift(ty, 2), Var(1), a2)))
        refl = self.eq_refl(ty, a)
        return self.eq_subst(motive, a, b, h, refl, ty)

    def eq_trans(self, ty: Expr, a: Expr, b: Expr, c: Expr,
                 h1: Expr, h2: Expr) -> Expr:
        """From ``h1 : Eq ty a b`` and ``h2 : Eq ty b c`` derive ``Eq ty a c``.

        Transport ``h2 : Eq ty b c`` (proof of ``fun x => Eq ty x c`` at
        ``b``) back to ``a`` along ``eq_symm h1``.
        """
        from pylean.kernel.substitution import lift
        c1 = lift(c, 1)
        motive = self.lam("__x", ty,
                          self.eq_type(lift(ty, 1), Var(0), c1))
        return self.eq_subst(motive, b, a, self.eq_symm(ty, a, b, h1), h2, ty)

    # -- recursor application --------------------------------------------------------
    def recursor(self, ind_name: str, motive: Expr, methods: Sequence[Expr],
                 target: Expr, motive_level=None) -> Expr:
        """Apply ``ind.rec`` to the motive, methods and target."""
        decl = self.env.get(ind_name + ".rec")
        if motive_level is None:
            motive_ty = self.reducer.whnf(self.tc.infer(motive))
            if not isinstance(motive_ty, Sort):
                motive_w = self.reducer.whnf(motive)
                motive_ty_w = self.reducer.whnf(self.tc.infer(motive_w))
                if isinstance(motive_ty_w, Sort):
                    motive = motive_w
                    motive_ty = motive_ty_w
            from pylean.kernel.expressions import unfold_app
            if not isinstance(motive_ty, Sort):
                raise ValueError("motive does not have a sort type")
            motive_level = motive_ty.level
        rec_levels = tuple(level_param(lv) for lv in decl.levels[:-1]) \
            + (motive_level,)
        # recursor levels: the inductive's levels followed by the motive level
        return app_n(Const(decl.name, rec_levels),
                     list(methods) + [target])


def levels_of(names: Sequence[str]) -> Tuple:
    return tuple(level_param(n) for n in names)
