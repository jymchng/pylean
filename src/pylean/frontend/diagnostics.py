"""Structured diagnostics with source locations."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List, Optional


@dataclass
class SourceLocation:
    file: str
    line: int
    column: int

    def __str__(self) -> str:
        return "%s:%d:%d" % (self.file, self.line, self.column)


@dataclass
class Diagnostic:
    severity: str            # error | warning | info
    message: str
    location: Optional[SourceLocation] = None
    explanation: str = ""
    possible_resolution: str = ""
    expected: str = ""
    actual: str = ""

    def render(self) -> str:
        lines = []
        tag = self.severity.upper()
        if self.location is not None:
            lines.append("%s at %s" % (tag, self.location))
        else:
            lines.append(tag)
        lines.append("  " + self.message)
        if self.expected:
            lines.append("  expected: " + self.expected)
        if self.actual:
            lines.append("  actual:   " + self.actual)
        if self.explanation:
            lines.append("  " + self.explanation)
        if self.possible_resolution:
            lines.append("  possible resolution: " + self.possible_resolution)
        return "\n".join(lines)


class DiagnosticBag:
    """Collects diagnostics for one checking run."""

    def __init__(self) -> None:
        self.items: List[Diagnostic] = []

    def error(self, message: str, location: Optional[SourceLocation] = None,
              **kwargs) -> None:
        self.items.append(Diagnostic("error", message, location, **kwargs))

    def warning(self, message: str, location: Optional[SourceLocation] = None,
                **kwargs) -> None:
        self.items.append(Diagnostic("warning", message, location, **kwargs))

    def info(self, message: str, location: Optional[SourceLocation] = None,
             **kwargs) -> None:
        self.items.append(Diagnostic("info", message, location, **kwargs))

    @property
    def has_errors(self) -> bool:
        return any(d.severity == "error" for d in self.items)

    def render(self) -> str:
        return "\n\n".join(d.render() for d in self.items)
