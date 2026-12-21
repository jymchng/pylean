"""Intuitionistic propositional tautology prover.

A bounded, depth-limited search that constructs proof terms through the
ordinary tactic machinery (``intro`` / ``constructor`` / ``assumption`` /
``exfalso`` / ``contradiction``).  Nothing is trusted: the final term is
kernel-checked like any other proof.
"""

from __future__ import annotations

from pylean.kernel import Const, Pi, App, unfold_app, Reducer


MAX_DEPTH = 12


def tauto_goal(state) -> bool:
    from pylean.tactics.engine import (tactic_intro, tactic_assumption,
                                       tactic_constructor, tactic_split,
                                       tactic_exfalso,
                                       tactic_contradiction,
                                       TacticError)
    for _ in range(_num_intros(state)):
        try:
            tactic_intro()
        except TacticError:
            break
    if _try_close(state):
        return True
    if _depth_first(state, MAX_DEPTH):
        return True
    return False


def _num_intros(state) -> int:
    from pylean.kernel import Pi
    red = Reducer(state.env)
    n = 0
    ty = red.whnf(state.current.ty)
    while isinstance(ty, Pi) and n < 16:
        n += 1
        ty = red.whnf(ty.codomain)
    return n


def _try_close(state) -> bool:
    from pylean.tactics.engine import (tactic_rfl, tactic_assumption,
                                       TacticError)
    before = len(state.goals)
    for closer in (tactic_rfl, tactic_assumption):
        try:
            closer()
            if len(state.goals) < before:
                return True
        except TacticError:
            continue
    return False


def _depth_first(state, depth: int) -> bool:
    from pylean.tactics.engine import (tactic_intro, tactic_constructor,
                                       tactic_split, tactic_left,
                                       tactic_right, tactic_exfalso,
                                       tactic_contradiction, TacticError)
    if depth <= 0:
        return False
    if _try_close(state):
        return True

    ty_w = Reducer(state.env).whnf(state.current.ty)
    head, _ = unfold_app(ty_w)
    moves = []

    if isinstance(head, Const):
        if head.name == "And":
            moves.append(tactic_split)
        elif head.name == "Or":
            moves.append(tactic_left)
            moves.append(tactic_right)
        elif head.name == "True":
            moves.append(lambda: tactic_constructor(0))

    # destructing conjunction hypotheses creates new goals; keep simple:
    # try contradiction first (cheap)
    try:
        tactic_contradiction()
        return True
    except TacticError:
        pass

    for move in moves:
        snapshot = _snapshot(state)
        try:
            move()
        except TacticError:
            _restore(state, snapshot)
            continue
        if _solve_all(state, depth - 1):
            return True
        _restore(state, snapshot)
    return False


def _solve_all(state, depth: int) -> bool:
    from pylean.tactics.engine import TacticError
    if not state.goals:
        return True
    saved = list(state.goals)
    first = state.goals[0]
    snapshot = _snapshot(state)
    if _depth_first(state, depth):
        if not state.goals:
            return True
        return _solve_all(state, depth)
    _restore(state, snapshot)
    return False


def _snapshot(state):
    return {
        "goals": list(state.goals),
        "trace_len": len(state.trace),
    }


def _restore(state, snap):
    state.goals = list(snap["goals"])
    del state.trace[snap["trace_len"]:]
