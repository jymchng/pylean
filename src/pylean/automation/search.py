"""Automated proof search.

Searches the space of tactic applications with configurable strategies
(depth-first, breadth-first, iterative deepening) and hard limits.  A
timeout or limit exhaustion is **never** a proof: only a completed search
whose proof term passes the kernel counts.
"""

from __future__ import annotations

import time
from dataclasses import dataclass, field
from typing import Callable, List, Optional

from pylean.kernel import (
    Environment, Expr, Const, Pi, unfold_app, Reducer, TypeChecker,
)
from pylean.tactics.engine import (
    ProofState,
    ProofRunner,
    TacticError,
    KernelError,
    Goal,
    CURRENT,
    LocalContext as _LC,
)
from pylean.elaboration.metavariables import MetaContext
from pylean.tactics.engine import (
    tactic_rfl, tactic_assumption, tactic_intro, tactic_constructor,
    tactic_exfalso, tactic_contradiction, tactic_apply, tactic_trivial,
    tactic_tauto, tactic_simp, tactic_left,
)


@dataclass
class SearchLimits:
    max_depth: int = 12
    max_states: int = 5000
    max_time_s: float = 20.0
    strategy: str = "iterative_deepening"   # dfs | bfs | iterative_deepening


@dataclass
class SearchResult:
    success: bool
    proof_term: Optional[Expr] = None
    tactic_trace: List[str] = field(default_factory=list)
    states_explored: int = 0
    time_s: float = 0.0
    reason: str = ""


# the primitive moves used by search
def _available_moves(env: Environment):
    decls = env.decl_names()
    return decls


class ProofSearch:
    """Searches for a proof of ``statement`` in ``env``."""

    def __init__(self, env: Environment, limits: Optional[SearchLimits] = None) -> None:
        self.env = env
        self.limits = limits or SearchLimits()
        self.tc = TypeChecker(env)
        self.reducer = Reducer(env)

    # ------------------------------------------------------------------
    def search(self, statement: Expr) -> SearchResult:
        start = time.time()
        limits = self.limits
        metas = MetaContext()
        root = metas.new_meta(statement, 0)
        state = ProofState(self.env, metas,
                           Goal(_LC(), statement, root, "search"))
        explored = 0

        def budget_exceeded() -> Optional[str]:
            if time.time() - start > limits.max_time_s:
                return "time limit exceeded"
            if explored >= limits.max_states:
                return "state limit exceeded"
            return None

        def dfs(state: ProofState, depth: int) -> Optional[ProofState]:
            nonlocal explored
            explored += 1
            reason = budget_exceeded()
            if reason is not None:
                raise _Budget(reason)
            if not state.goals:
                return state
            if depth <= 0:
                return None
            for move in self._moves(state):
                snap = _snap(state)
                try:
                    move()
                except (TacticError, KernelError, ValueError):
                    _restore(state, snap)
                    continue
                result = dfs(state, depth - 1)
                if result is not None:
                    return result
                _restore(state, snap)
            return None

        strategy = limits.strategy
        try:
            with CURRENT.run(state):
                if strategy == "dfs":
                    result = dfs(state, limits.max_depth)
                elif strategy == "bfs":
                    result = self._bfs(state, limits)
                else:  # iterative deepening
                    result = None
                    for d in range(1, limits.max_depth + 1):
                        if time.time() - start > limits.max_time_s:
                            break
                        result = dfs(state, d)
                        if result is not None:
                            break
                elapsed = time.time() - start
                if result is None:
                    return SearchResult(
                        success=False, tactic_trace=state.trace,
                        states_explored=explored, time_s=elapsed,
                        reason="no proof found within the limits")
                term = metas.instantiate_mvars(root)
                if metas.has_unassigned(term):
                    return SearchResult(success=False,
                                        tactic_trace=state.trace,
                                        states_explored=explored,
                                        time_s=elapsed,
                                        reason="unsolved metavariables")
                # trusted boundary
                self.tc.check_proof(term, statement)
                return SearchResult(success=True, proof_term=term,
                                    tactic_trace=state.trace,
                                    states_explored=explored, time_s=elapsed)
        except _Budget as b:
            return SearchResult(success=False, tactic_trace=state.trace,
                                states_explored=explored,
                                time_s=time.time() - start,
                                reason=str(b))
        except KernelError as e:
            return SearchResult(success=False, tactic_trace=state.trace,
                                states_explored=explored,
                                time_s=time.time() - start,
                                reason="kernel rejected the proof: "
                                       + e.message)

    # ------------------------------------------------------------------
    def _moves(self, state: ProofState) -> List[Callable]:
        moves: List[Callable] = []
        g = state.current
        try:
            ty_w = self.reducer.whnf(g.ty)
        except KernelError:
            return moves
        head, _ = unfold_app(ty_w)
        if isinstance(ty_w, Pi):
            moves.append(tactic_intro)
        if isinstance(head, Const):
            if head.name == "Eq":
                moves.append(tactic_rfl)
            elif head.name in ("And", "True"):
                moves.append(lambda: tactic_constructor(0))
            elif head.name == "Or":
                moves.append(tactic_left)
            if head.name == "And":
                pass
        moves.append(tactic_assumption)
        moves.append(tactic_contradiction)
        # apply every theorem whose name suggests relevance (cheap filter)
        for name in self.env.decl_names():
            d = self.env.get(name)
            if d.kind.value == "theorem":
                moves.append(lambda n=name: tactic_apply(n))
        return moves

    def _bfs(self, state: ProofState, limits: SearchLimits):
        from collections import deque
        start = time.time()
        queue = deque([(state, 0)])
        explored = 0
        while queue:
            if time.time() - start > limits.max_time_s:
                raise _Budget("time limit exceeded")
            cur, depth = queue.popleft()
            explored += 1
            if explored >= limits.max_states:
                raise _Budget("state limit exceeded")
            if not cur.goals:
                return cur
            if depth >= limits.max_depth:
                continue
            for move in self._moves(cur):
                snap = _snap(cur)
                try:
                    move()
                except (TacticError, KernelError, ValueError):
                    _restore(cur, snap)
                    continue
                if not cur.goals:
                    return cur
                queue.append((cur, depth + 1))
                _restore(cur, snap)
        return None


class _Budget(Exception):
    pass


def _snap(state: ProofState):
    return {
        "goals": list(state.goals),
        "trace_len": len(state.trace),
        "meta_count": state.metas._next_id,
        "assigned": set(state.metas._assign.keys()),
    }


def _restore(state: ProofState, snap):
    state.goals = list(snap["goals"])
    del state.trace[snap["trace_len"]:]
    # unassign every metavariable that was assigned after the snapshot
    # (either created after it, or pre-existing but assigned by the
    # aborted move)
    for mid in list(state.metas._assign.keys()):
        if mid >= snap["meta_count"] or mid not in snap["assigned"]:
            del state.metas._assign[mid]
