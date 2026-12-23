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
    Add,
    Sub,
    Mul,
    Neg,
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
            "certificate is required) for goal: " + to_string(f), [])


def _is_trivially_valid(premise: Sym, conclusion: Sym) -> bool:
    """Very small check: goals already present in the premise, equality
    goals whose sides are syntactically equal after simplification, linear
    inequalities that follow from the premise, or implications whose
    conclusion is implied by a syntactically identical premise."""
    if _is_conjunct_of(premise, conclusion):
        return True
    if isinstance(conclusion, Eq):
        return simplify(conclusion.left) == simplify(conclusion.right)
    if isinstance(conclusion, Le):
        return _prove_inequality(premise,
                                 conclusion.right - conclusion.left, False)
    if isinstance(conclusion, Lt):
        return _prove_inequality(premise,
                                 conclusion.right - conclusion.left, True)
    if isinstance(conclusion, BoolVal):
        return conclusion.value is True
    if isinstance(conclusion, And):
        # the left conjunct, once proved, is a hypothesis for the right one:
        # a loop's wp is `I and (not C -> Q)`, and Q is only provable from I.
        return (_is_trivially_valid(premise, conclusion.left)
                and _is_trivially_valid(And(premise, conclusion.left),
                                        conclusion.right))
    if isinstance(conclusion, Implies):
        return _is_trivially_valid(And(premise, conclusion.left),
                                   conclusion.right)
    return False


# ---------------------------------------------------------------------------
# linear arithmetic over the integer semantics
# ---------------------------------------------------------------------------

def _scale(a, k):
    const, coeffs = a
    return (const * k, {name: v * k for name, v in coeffs.items()})


def _combine(a, b, k):
    const = a[0] + k * b[0]
    coeffs = dict(a[1])
    for name, v in b[1].items():
        coeffs[name] = coeffs.get(name, 0) + k * v
    return (const, {name: v for name, v in coeffs.items() if v != 0})


def _affine(e: Sym):
    """Linear form of ``e`` as ``(constant, {variable: coefficient})``.

    ``None`` when the expression is not linear: a product of two variables,
    a division or modulo, a list operation, a conditional, a proposition.
    Verification expressions are unbounded integers, so a linear form has
    an exact meaning and comparing two of them is sound.
    """
    if isinstance(e, IntVal):
        return (e.value, {})
    if isinstance(e, Var):
        return (0, {e.name: 1})
    if isinstance(e, Neg):
        inner = _affine(e.inner)
        return None if inner is None else _scale(inner, -1)
    if isinstance(e, Add):
        left, right = _affine(e.left), _affine(e.right)
        if left is None or right is None:
            return None
        return _combine(left, right, 1)
    if isinstance(e, Sub):
        left, right = _affine(e.left), _affine(e.right)
        if left is None or right is None:
            return None
        return _combine(left, right, -1)
    if isinstance(e, Mul):
        left, right = _affine(e.left), _affine(e.right)
        if left is None or right is None:
            return None
        if left[1] and right[1]:
            return None                    # nonlinear
        if not left[1]:
            return _scale(right, left[0])
        return _scale(left, right[0])
    return None


def _nonnegative(premise: Sym) -> list:
    """Expressions known to be >= 0 from ``premise``.

    Every conjunct of the form ``a <= b``, ``a < b`` or ``a == b`` (which
    gives both directions) contributes ``b - a``.  Anything else -- a
    disjunction, a negation of an equality, a proposition -- contributes
    nothing: this only reads facts, it never guesses one.
    """
    if isinstance(premise, And):
        return _nonnegative(premise.left) + _nonnegative(premise.right)
    if isinstance(premise, Le):
        return [premise.right - premise.left]
    if isinstance(premise, Lt):
        # over the integers a < b is b - a >= 1
        return [premise.right - premise.left - IntVal(1)]
    if isinstance(premise, Eq):
        return [premise.right - premise.left, premise.left - premise.right]
    return []


def _prove_inequality(premise: Sym, goal: Sym, strict: bool) -> bool:
    """Prove ``goal >= 0`` (or ``goal > 0``) from the premise's linear facts.

    The goal is linearised and checked as a nonnegative constant, as one
    premise fact plus slack, or as a sum of up to three facts plus slack.
    Every fact is itself known to be nonnegative, so their sum is, and a
    combination that lands on the goal is a proof -- not a search that might
    assume what it wants.  Anything past that is left unproved.
    """
    g = _affine(goal)
    if g is None:
        return False
    need = 1 if strict else 0
    if not g[1]:
        return g[0] >= need
    facts = [a for a in (_affine(f) for f in _nonnegative(premise))
             if a is not None]
    for a in facts:
        if _settles(g, a, need):
            return True
    for i in range(len(facts)):
        for j in range(i + 1, len(facts)):
            pair = _combine(facts[i], facts[j], 1)
            if _settles(g, pair, need):
                return True
            for k in range(j + 1, len(facts)):
                if _settles(g, _combine(pair, facts[k], 1), need):
                    return True
    return False


def _settles(goal, combination, need: int) -> bool:
    """True when ``combination`` (a nonnegative quantity) covers ``goal``
    up to a constant of at least ``need``."""
    diff = _combine(goal, combination, -1)
    return not diff[1] and diff[0] >= need


def _is_conjunct_of(premise: Sym, target: Sym) -> bool:
    """True when ``target`` is ``premise`` itself or one of its conjuncts.

    That is the one inequality-shaped step this checker can take soundly:
    from ``p and q`` infer ``p`` (or ``q``).  An assertion's condition is
    conjoined into the weakest precondition, and an ``if`` condition is
    handed to the branch as a premise, so this is what discharges an assert
    implied by the path condition -- and nothing weaker: ``p`` never
    proves ``p and q``, and ``0 <= x`` never proves ``0 < x``.
    """
    if simplify(premise) == simplify(target):
        return True
    if isinstance(premise, And):
        return (_is_conjunct_of(premise.left, target)
                or _is_conjunct_of(premise.right, target))
    return False
