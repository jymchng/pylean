"""Closed-term arithmetic normalisation (``norm_num``).

Evaluates natural-number subterms of the goal that contain no free
variables, replaces them by their canonical numeral, and produces the
proof by ``rfl`` over the whole (definitionally equal) goal.

This is honest computation: the kernel verifies that the original goal and
the rewritten goal are definitionally equal, and the final proof term is
kernel-checked.  Open arithmetic (goals about variables) is handled by
``simp`` with the standard library lemmas.
"""

from __future__ import annotations

from pylean.kernel import (
    Expr,
    Const,
    App,
    unfold_app,
    Reducer,
    TypeChecker,
    KernelError,
)

MAX_NUMERAL = 4096


def _numeral_value(e: Expr):
    """If ``e`` is a closed Nat numeral, return its integer value."""
    head, args = unfold_app(e)
    if not isinstance(head, Const):
        return None
    if head.name == "Nat.zero" and not args:
        return 0
    if head.name == "Nat.succ" and len(args) == 1:
        inner = _numeral_value(args[0])
        if inner is not None and inner + 1 <= MAX_NUMERAL:
            return inner + 1
    return None


def _is_closed(e: Expr) -> bool:
    return not e.has_loose_bvars()


def _eval_nat(e: Expr, red: Reducer):
    """Whnf ``e`` and if it becomes a closed numeral, return the value."""
    try:
        w = red.whnf(e)
    except KernelError:
        return None
    if not _is_closed(w):
        return None
    return _numeral_value(w)


def norm_num_goal(state) -> bool:
    """Normalise both sides of the goal and close it by reflexivity.

    Closed numerals are evaluated first (``2 + 3`` is ``5``), which also
    rejects an unequal pair cheaply.  Beyond that the judge is conversion:
    the kernel reduces both sides fully, and truncating subtraction reduces
    on open terms as well (``n - 0`` is ``n``, ``succ a - 1`` is ``a``), so
    a goal like ``n - 0 = n`` is reflexive.  Only when the two sides really
    do convert is the ``rfl`` proof built - a goal that does not convert is
    left open rather than reported as proved.
    """
    from pylean.tactics.engine import tactic_rfl, TacticError
    red = Reducer(state.env)
    tc = TypeChecker(state.env, metas=state.metas)
    g = state.current
    goal_w = red.whnf(state.metas.deref(g.ty))
    head, args = unfold_app(goal_w)
    if not (isinstance(head, Const) and head.name == "Eq" and len(args) == 3):
        return False
    _ty, lhs, rhs = args
    lv = _eval_nat(lhs, red)
    rv = _eval_nat(rhs, red)
    if lv is not None and rv is not None and lv != rv:
        return False
    try:
        if not tc.is_def_eq(lhs, rhs):
            return False
    except KernelError:
        return False
    try:
        tactic_rfl()
        return True
    except TacticError:
        return False
