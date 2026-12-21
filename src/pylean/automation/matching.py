"""First-order matching for rewrite lemmas.

A lemma ``Pi (x1, T1, ... Pi (xk, Tk, Eq A lhs rhs))`` provides the rewrite
rule ``lhs -> rhs`` where ``Var(0..k-1)`` inside ``lhs``/``rhs`` refer to
the lemma's binders.  :func:`match` matches ``lhs`` against a concrete
term, producing the instantiation for each binder, so the lemma's proof
term can be applied (``lemma a1 ... ak``) to obtain a kernel-checked
equation for the concrete occurrence.

Matching is first-order and syntactic on the *whnf'd* term; the final
proof is still kernel-checked, so an imprecise match can only cause a
tactic failure, never an unsound proof.
"""

from __future__ import annotations

from typing import Dict, List, Optional, Tuple

from pylean.kernel import (
    Expr,
    Var,
    Const,
    App,
    Lam,
    Pi,
    Sort,
    unfold_app,
    Reducer,
)


def lemma_pattern(lemma_ty: Expr) -> Optional[Tuple[int, Expr, Expr]]:
    """Extract ``(num_binders, lhs, rhs)`` from a lemma type ``Pi ... Eq``.

    Returns None when the lemma is not a plain equation.
    """
    red = Reducer.__new__(Reducer)   # no env needed for syntactic whnf-free walk
    ty = lemma_ty
    binders = 0
    while isinstance(ty, Pi):
        binders += 1
        ty = ty.codomain
    head, args = unfold_app(ty)
    if not (isinstance(head, Const) and head.name == "Eq" and len(args) == 3):
        return None
    _ty, lhs, rhs = args
    return (binders, lhs, rhs)


def match(pattern: Expr, term: Expr, num_binders: int,
          depth: int = 0) -> Optional[Dict[int, Expr]]:
    """Match ``pattern`` (with de Bruijn vars < num_binders as pattern
    variables) against ``term``.

    Pattern variables bind whole subterms.  Returns the binding map
    ``binder_position (0 = last binder) -> concrete term`` or None.
    """
    if depth > 100:
        return None
    if isinstance(pattern, Var) and pattern.index < num_binders:
        # pattern variable: binds the whole concrete subterm; the binding
        # lives in the goal's context (no re-lifting needed -- the lemma's
        # binders are outside the pattern)
        return {pattern.index: term}
    if isinstance(pattern, Var):
        return {pattern.index: term} if (isinstance(term, Var)
                                         and term.index == pattern.index) \
            else None
    if isinstance(pattern, Const):
        return {} if (isinstance(term, Const) and term.name == pattern.name
                      and term.levels == pattern.levels) else None
    if isinstance(pattern, App):
        if not isinstance(term, App):
            return None
        b = match(pattern.fn, term.fn, num_binders, depth + 1)
        if b is None:
            return None
        b2 = match(pattern.arg, term.arg, num_binders, depth + 1)
        if b2 is None:
            return None
        return _merge(b, b2)
    if isinstance(pattern, Sort):
        return {} if isinstance(term, Sort) and term.level == pattern.level \
            else None
    return None


def lift_for_binding(term: Expr, depth: int) -> Expr:
    """The bound subterm is placed under ``depth`` additional binders in the
    pattern, so it must be lifted accordingly to live in the pattern's
    scope."""
    if depth == 0:
        return term
    from pylean.kernel.substitution import lift
    return lift(term, depth)


def _merge(a: Dict[int, Expr], b: Dict[int, Expr]) -> Optional[Dict[int, Expr]]:
    out = dict(a)
    for k, v in b.items():
        if k in out and out[k] != v:
            return None
        out[k] = v
    return out


def instantiate_proof(proof: Expr, binding: Dict[int, Expr],
                      num_binders: int) -> Expr:
    """Apply the lemma's proof term to the bound terms, in binder order
    (first binder first)."""
    from pylean.kernel import app_n
    args = []
    for i in range(num_binders):
        # binder i (first = outermost) corresponds to pattern index
        # num_binders - 1 - i
        t = binding.get(num_binders - 1 - i)
        if t is None:
            return proof
        args.append(t)
    return app_n(proof, args)
