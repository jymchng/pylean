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

from dataclasses import dataclass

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


@dataclass
class NormNumResult:
    """What ``norm_num`` did with one goal.

    ``closed`` is the answer, and ``goal`` is the goal it could not close,
    rendered with the pretty printer - empty when it closed. A caller that
    only asks "did it work" keeps ``if not result``: ``__bool__`` is
    ``closed``, so a failed result is falsy even though the object is not.
    """

    closed: bool
    goal: str = ""

    def __bool__(self) -> bool:
        return self.closed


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


def _open(state) -> NormNumResult:
    """The failure answer: not closed, naming the goal that stopped it."""
    from pylean.interactive.pretty import pretty_goal
    return NormNumResult(False, pretty_goal(state.current))


def norm_num_goal(state) -> NormNumResult:
    """Normalise both sides of the goal and close it by reflexivity.

    Closed numerals are evaluated first (``2 + 3`` is ``5``), which also
    rejects an unequal pair cheaply.  Beyond that the judge is conversion:
    the kernel reduces both sides fully, and truncating subtraction reduces
    on open terms as well (``n - 0`` is ``n``, ``succ a - 1`` is ``a``), so
    a goal like ``n - 0 = n`` is reflexive.  Only when the two sides really
    do convert is the ``rfl`` proof built - a goal that does not convert is
    left open rather than reported as proved, and the result names it.
    """
    from pylean.tactics.engine import tactic_rfl, TacticError
    red = Reducer(state.env)
    tc = TypeChecker(state.env, metas=state.metas)
    g = state.current
    goal_w = red.whnf(state.metas.deref(g.ty))
    head, args = unfold_app(goal_w)
    if not (isinstance(head, Const) and head.name == "Eq" and len(args) == 3):
        return _open(state)
    _ty, lhs, rhs = args
    lv = _eval_nat(lhs, red)
    rv = _eval_nat(rhs, red)
    if lv is not None and rv is not None and lv != rv:
        return _open(state)
    try:
        if not tc.is_def_eq(lhs, rhs):
            return _open(state)
    except KernelError:
        return _open(state)
    try:
        tactic_rfl()
        return NormNumResult(True)
    except TacticError:
        return _open(state)
