"""Pretty printer for kernel expressions, contexts and proof states."""

from __future__ import annotations

from typing import List, Optional

from pylean.kernel import (
    Expr,
    Sort,
    Var,
    Const,
    App,
    Lam,
    Pi,
    Let,
    Meta,
    unfold_app,
)


def pretty(e: Expr, names: Optional[List[str]] = None) -> str:
    """Render an expression with binder names.

    ``names`` is the list of in-scope names, outermost first.
    """
    if names is None:
        names = []
    kind = e.kind()
    if kind == "sort":
        n = e.level.normalize()
        if n.is_zero() and not n.has_param():
            return "Prop"
        from pylean.kernel.universes import Level
        as_int = Level._as_int(n)
        if as_int is not None:
            return "Type" if as_int == 1 else "Type " + str(as_int - 1)
        return "Sort " + e.level.to_string()
    if kind == "var":
        if e.index < len(names):
            return names[-1 - e.index]
        return "#" + str(e.index)
    if kind == "const":
        if e.levels:
            return e.name + ".{" + ",".join(
                lv.to_string() for lv in e.levels) + "}"
        return e.name
    if kind == "app":
        head, args = unfold_app(e)
        parts = [pretty(head, names)]
        parts += [pretty(a, names) for a in args]
        return "(" + " ".join(parts) + ")"
    if kind == "lam":
        inner = names + [e.name]
        body = pretty(e.body, inner)
        return "fun (" + e.name + " : " + pretty(e.domain, names) + ") => " + body
    if kind == "pi":
        inner = names + [e.name]
        body = pretty(e.codomain, inner)
        info = "{" + e.name + " : " if e.info.value != 0 else "(" + e.name + " : "
        if _binder_unused(e.codomain):
            return pretty(e.domain, names) + " -> " + body
        return info + pretty(e.domain, names) + ") -> " + body
    if kind == "let":
        inner = names + [e.name]
        return "let " + e.name + " : " + pretty(e.type, names) + " := " \
            + pretty(e.value, names) + " in " + pretty(e.body, inner)
    if kind == "meta":
        return "?m" + str(e.id)
    return "<" + kind + ">"


def _binder_unused(body: Expr) -> bool:
    """Is the Pi binder's variable unused in the codomain (i.e. a plain
    function type)?"""
    from pylean.kernel.substitution import occurs_with_lift
    return not occurs_with_lift(body, 0)


def pretty_context(ctx) -> str:
    """Render a local context (hypotheses, innermost last)."""
    lines = []
    decls = list(ctx)
    for d in reversed(decls):        # outermost first for readability
        if d.value is not None:
            lines.append(d.name + " : " + pretty(d.type) + " := "
                         + pretty(d.value))
        else:
            lines.append(d.name + " : " + pretty(d.type))
    return "\n".join(lines)


def pretty_goal(goal) -> str:
    lines = []
    hyps = list(goal.ctx)
    for d in reversed(hyps):
        lines.append("  " + d.name + " : " + pretty(d.type))
    if hyps:
        lines.append("  " + "-" * 40)
    lines.append("  " + pretty(goal.ty))
    return "\n".join(lines)


def pretty_state(state) -> str:
    lines = []
    if state.theorem_name:
        lines.append("theorem " + state.theorem_name + ":")
    for i, g in enumerate(state.goals, 1):
        lines.append("Goal %d:" % i)
        lines.append(pretty_goal(g))
    return "\n".join(lines)
