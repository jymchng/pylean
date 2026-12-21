"""Recursion validation.

In PyLean every recursive computation is expressed through the recursor of
an inductive type.  This makes termination a *structural* property that
the kernel guarantees by construction: the iota rule only fires when the
major argument is a constructor application, so every reduction sequence
strictly decreases the size of the target and the normaliser always
terminates.

General fixpoints are rejected: a definition may not reference its own
name in its value (use the recursor instead).  This module implements that
check and documents the termination argument.
"""

from __future__ import annotations

from typing import List

from pylean.kernel.environment import (
    Environment,
    DefDecl,
    RecursorDecl,
)
from pylean.kernel.expressions import Expr, Const


class RecursionError(ValueError):
    """A definition attempts unsupported recursion."""


def check_structural_recursion(env: Environment, decl: DefDecl) -> None:
    """Validate that ``decl`` does not reference itself directly.

    Structural recursion must be expressed via a recursor of an inductive
    type (which the kernel reduces by the iota rule and which is
    terminating by construction).  A direct self reference would make
    delta-unfolding diverge and is therefore rejected -- fail closed.
    """
    occurrences = _count_self_references(decl.value, decl.name)
    if occurrences > 0:
        raise RecursionError(
            "definition '%s' references itself %d time(s); express structural "
            "recursion with the recursor %s.rec instead"
            % (decl.name, occurrences, _infer_inductive_hint(env, decl.value)))


def _count_self_references(e: Expr, name: str) -> int:
    count = 0
    for node, _ in e._walk_with_depth():
        if isinstance(node, Const) and node.name == name:
            count += 1
    return count


def _infer_inductive_hint(env: Environment, value: Expr) -> str:
    """Suggest an inductive type used by the definition (best effort)."""
    for node, _ in value._walk_with_depth():
        if isinstance(node, Const):
            decl = env.find(node.name)
            if decl is not None and decl.kind.value == "recursor":
                return node.name.rsplit(".rec", 1)[0]
    return "the relevant"
