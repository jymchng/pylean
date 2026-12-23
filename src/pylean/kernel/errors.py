"""Structured kernel errors.

``KernelError`` lives here rather than in ``typecheck.py`` so that reduction
can raise an error that *is* a kernel error without importing the type checker
(which itself imports reduction).  ``typecheck`` re-exports it for callers.
"""

from __future__ import annotations

from typing import Optional

from pylean.kernel.expressions import Expr
from pylean.kernel.context import LocalContext


class KernelError(Exception):
    """A structured type-checking error."""

    def __init__(self, message: str, kind: str = "type",
                 expr: Optional[Expr] = None,
                 expected: Optional[Expr] = None,
                 actual: Optional[Expr] = None,
                 context: Optional[LocalContext] = None) -> None:
        super().__init__(message)
        self.message = message
        self.kind = kind            # type | application | scope | universe | ...
        self.expr = expr
        self.expected = expected
        self.actual = actual
        self.context = context

    def render(self) -> str:
        lines = ["KERNEL ERROR (" + self.kind + "): " + self.message]
        if self.expr is not None:
            lines.append("  expression: " + self.expr.to_string())
        if self.expected is not None:
            lines.append("  expected:   " + self.expected.to_string())
        if self.actual is not None:
            lines.append("  actual:     " + self.actual.to_string())
        if self.context is not None and len(self.context) > 0:
            lines.append("  context:")
            for d in reversed(list(self.context)):
                lines.append("    " + repr(d))
        return "\n".join(lines)
