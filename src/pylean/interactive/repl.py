"""Interactive theorem proving session.

The REPL maintains a proof state; each line is a tactic (with simple
arguments).  The interface shows goals, hypotheses and tactic history and
finishes with a kernel verdict::

    PyLean Interactive Theorem Prover
    theorem add_zero:  forall n : Nat, n + 0 = n

    Goal 1:
      n : Nat
      ----------------------------------------
      n + 0 = n

    pylean> induction n
    ...
    pylean> simp

    All goals completed.
    Kernel verification: SUCCESS.
"""

from __future__ import annotations

from typing import Callable, List, Optional

from pylean.kernel import (
    Environment,
    Expr,
    LocalContext,
    TypeChecker,
    KernelError,
)
from pylean.elaboration.metavariables import MetaContext
from pylean.tactics.engine import ProofState, Goal, TacticError
from pylean.interactive.pretty import pretty_state, pretty
from pylean.tactics import (
    intro, intros, exact, assumption, apply, rfl, constructor, exfalso,
    contradiction, have, show, cases, induction, rewrite, trivial, simp,
    tauto, norm_num, split, left, right,
)

PROMPT = "pylean> "


class InteractiveSession:
    """One interactive proof of one theorem statement."""

    def __init__(self, env: Environment, statement: Expr,
                 theorem_name: str = "interactive") -> None:
        self.env = env
        self.theorem_name = theorem_name
        self.statement = statement
        self.tc = TypeChecker(env)
        metas = MetaContext()
        root = metas.new_meta(statement, 0)
        self.state = ProofState(env, metas,
                                Goal(LocalContext(), statement, root,
                                     theorem_name),
                                theorem_name)
        self.history: List[str] = []
        self.finished = False
        self.failed = False

    # ------------------------------------------------------------------
    def header(self) -> str:
        lines = ["PyLean Interactive Theorem Prover",
                 "theorem " + self.theorem_name + ":",
                 "  " + pretty(self.statement)]
        return "\n".join(lines)

    def current_view(self) -> str:
        return pretty_state(self.state)

    # ------------------------------------------------------------------
    def execute(self, line: str) -> str:
        """Execute one tactic line; returns the view to display."""
        line = line.strip()
        if not line:
            return self.current_view()
        if line in ("q", "quit", "exit"):
            self.failed = True
            return "Session aborted."
        if line == "goals":
            return self.current_view()
        if line == "history":
            return "\n".join(self.history) or "(no tactics yet)"
        self.history.append(line)
        from pylean.tactics.engine import CURRENT
        try:
            with CURRENT.run(self.state):
                self._dispatch(line)
        except TacticError as e:
            self.history.append("(failed)")
            return "error: " + (": ".join(filter(None, (e.tactic, str(e)))))
        if not self.state.goals:
            self.finished = True
            return self._finish()
        return self.current_view()

    # ------------------------------------------------------------------
    def _dispatch(self, line: str) -> None:
        parts = line.split()
        name = parts[0]
        args = parts[1:]
        import re
        fn: Optional[Callable] = TACTICS.get(name)
        if fn is None:
            raise TacticError("unknown tactic: " + name, name)
        if name == "exact" or name == "show" or name == "have":
            # argument is an expression (currently unsupported in the
            # textual interface -- use the Python API)
            raise TacticError(
                "the '%s' tactic needs a proof term; use the Python API"
                % name, name)
        if name in ("intro", "cases", "induction", "rewrite", "apply"):
            if not args:
                raise TacticError(name + " expects an argument", name)
            fn(args[0])
            return
        if name == "constructor":
            idx = int(args[0]) if args else 0
            fn(idx)
            return
        fn()

    def _finish(self) -> str:
        try:
            term = self.state.metas.instantiate_mvars(self.state.root_mvar)
            if self.state.metas.has_unassigned(term):
                raise TacticError("unsolved metavariables", "kernel")
            self.tc.check_proof(term, self.statement)
        except (TacticError, KernelError) as e:
            self.failed = True
            return "Kernel verification: FAILED (" + str(e) + ")"
        return ("All goals completed.\nKernel verification: SUCCESS.\n"
                "Proof term:\n  " + pretty(term))


TACTICS: dict = {
    "intro": intro,
    "intros": intros,
    "assumption": assumption,
    "apply": apply,
    "rfl": rfl,
    "refl": rfl,
    "constructor": constructor,
    "exfalso": exfalso,
    "contradiction": contradiction,
    "cases": cases,
    "induction": induction,
    "rewrite": rewrite,
    "trivial": trivial,
    "simp": simp,
    "tauto": tauto,
    "norm_num": norm_num,
    "split": split,
    "left": left,
    "right": right,
}


def run_session(env: Environment, statement: Expr,
                lines: List[str],
                theorem_name: str = "interactive",
                echo: Callable[[str], None] = print) -> bool:
    """Run a scripted interactive session; returns True on success."""
    session = InteractiveSession(env, statement, theorem_name)
    echo(session.header())
    echo(session.current_view())
    for line in lines:
        echo(PROMPT + line)
        echo(session.execute(line))
        if session.finished or session.failed:
            break
    return session.finished and not session.failed


def repl(env: Environment, statement: Expr,
         theorem_name: str = "interactive",
         input_fn: Optional[Callable[[], str]] = None) -> bool:
    """True interactive loop (uses input())."""
    input_fn = input_fn or input
    session = InteractiveSession(env, statement, theorem_name)
    print(session.header())
    print(session.current_view())
    while not session.finished and not session.failed:
        try:
            line = input_fn(PROMPT)
        except EOFError:
            return False
        print(session.execute(line))
    return session.finished and not session.failed
