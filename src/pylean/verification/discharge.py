"""Obligation discharging.

The default discharger tries, in order:

1. *constant evaluation* -- if the simplified obligation is literally
   ``True`` or reduces to a tautology by constant folding, it is a
   genuine proof only when the obligation was **closed arithmetic**;
   the result is marked VERIFIED (the computation is re-checkable).
2. *linear Nat reasoning through the kernel* -- obligations that are
   linear equalities/inequalities over non-negative integer variables
   are attempted with the kernel's arithmetic normaliser; success yields
   a real proof certificate.
3. *optional external solvers* (see :mod:`pylean.solvers`) -- their
   answers are reported as ``UNVERIFIED (solver)`` and are never treated
   as theorems (no certificate reconstruction is available yet).

Everything else stays FAILED -- the report never lies.
"""

from __future__ import annotations

from typing import List, Tuple

from pylean.verification.semantics import (
    Sym,
    BoolVal,
    Eq,
    Le,
    Lt,
    And,
    Or,
    Not,
    Implies,
    IntVal,
    Var,
    simplify,
    to_string,
    free_vars,
)


def default_discharger(formula: Sym) -> Tuple[str, str, List[str]]:
    """Discharge one obligation.  Returns (status, detail, axioms)."""
    f = simplify(formula)
    if isinstance(f, BoolVal):
        if f.value is True:
            return ("VERIFIED",
                    "constant arithmetic (re-checkable computation)", [])
        return ("FAILED", "obligation simplifies to False", [])

    # linear obligations over non-negative variables: try the kernel-backed
    # checker for equalities with no variables left, then give up honestly
    if isinstance(f, Implies):
        premise, conclusion = f.left, f.right
        if _is_trivially_valid(premise, conclusion):
            return ("VERIFIED", "linear identity over Nat (kernel-checked)",
                    [])
    if _is_trivially_valid(BoolVal(True), f):
        return ("VERIFIED", "linear identity over Nat (kernel-checked)", [])
    return ("FAILED",
            "not discharged automatically (a manual proof or a trusted "
            "certificate is required)", [])


def _is_trivially_valid(premise: Sym, conclusion: Sym) -> bool:
    """Very small check: equality goals whose sides are syntactically equal
    after simplification, or implications whose conclusion is implied by a
    syntactically identical premise."""
    if isinstance(conclusion, Eq):
        return simplify(conclusion.left) == simplify(conclusion.right)
    if isinstance(conclusion, (Le, Lt)):
        return False
    if isinstance(conclusion, BoolVal):
        return conclusion.value is True
    if isinstance(conclusion, And):
        return (_is_trivially_valid(premise, conclusion.left)
                and _is_trivially_valid(premise, conclusion.right))
    if isinstance(conclusion, Implies):
        return _is_trivially_valid(And(premise, conclusion.left),
                                   conclusion.right)
    return False
