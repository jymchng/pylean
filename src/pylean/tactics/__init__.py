"""Tactic registry and user-facing tactic functions."""

from __future__ import annotations

from pylean.tactics.engine import (
    ProofState,
    Goal,
    ProofRunner,
    TacticError,
    TacticContext,
    CURRENT,
    tactic_intro,
    tactic_intros,
    tactic_exact,
    tactic_assumption,
    tactic_apply,
    tactic_rfl,
    tactic_refl,
    tactic_constructor,
    tactic_exfalso,
    tactic_contradiction,
    tactic_have,
    tactic_show,
    tactic_cases,
    tactic_induction,
    tactic_rewrite,
    tactic_trivial,
    tactic_simp,
    tactic_tauto,
    tactic_norm_num,
    tactic_split,
    tactic_left,
    tactic_right,
)

__all__ = [
    "ProofState", "Goal", "ProofRunner", "TacticError", "TacticContext",
    "CURRENT",
    "intro", "intros", "exact", "assumption", "apply", "rfl", "refl",
    "constructor", "exfalso", "contradiction", "have", "show", "cases",
    "induction", "rewrite", "trivial", "simp", "tauto", "norm_num",
    "split", "left", "right",
]


def intro(name=None):
    """Introduce the first binder of the goal as a hypothesis."""
    tactic_intro(name)


def intros():
    tactic_intros()


def exact(term):
    tactic_exact(term)


def assumption():
    tactic_assumption()


def apply(thm_name, with_args=None):
    tactic_apply(thm_name, with_args)


def rfl():
    tactic_rfl()


def refl():
    tactic_refl()


def constructor(index=0):
    tactic_constructor(index)


def exfalso():
    tactic_exfalso()


def contradiction():
    tactic_contradiction()


def have(name, prop, proof):
    tactic_have(name, prop, proof)


def show(prop):
    tactic_show(prop)


def cases(hyp_name):
    tactic_cases(hyp_name)


def induction(hyp_name):
    tactic_induction(hyp_name)


def rewrite(hyp_name):
    tactic_rewrite(hyp_name)


def trivial():
    tactic_trivial()


def simp():
    tactic_simp()


def tauto():
    tactic_tauto()


def norm_num():
    tactic_norm_num()


def split():
    tactic_split()


def left():
    tactic_left()


def right():
    tactic_right()
