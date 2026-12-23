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


def context_names(ctx) -> List[str]:
    """The context's binder names, outermost first, shadowing disambiguated.

    ``pretty`` resolves ``Var(i)`` through a list that is outermost first, so
    this is that list for a ``LocalContext`` (which stores innermost first).
    A name bound twice would render both binders the same way and the reader
    could not tell which one a variable is; the innermost occurrence keeps the
    plain name - it is the one a name resolves to, innermost-first, as in
    ``cli/certificate.py`` - and the older ones become ``name#1``,
    ``name#2``, ... in the same ``#`` spelling ``pretty`` already uses for an
    index it cannot name.
    """
    decls = list(ctx)                       # innermost first
    seen = {}
    names = []
    for d in decls:                         # innermost keeps the plain name
        k = seen.get(d.name, 0)
        if k == 0:
            names.append(d.name)
        else:
            names.append(d.name + "#" + str(k))
        seen[d.name] = k + 1
    names.reverse()                         # outermost first for `pretty`
    return names


def pretty_goal(goal) -> str:
    lines = []
    decls = list(goal.ctx)                   # innermost first
    names = context_names(decls)             # outermost first
    for d in reversed(decls):                # print outermost first
        # A stored type is already lifted for the whole context (h's type
        # names the outer n as #1 because h itself is #0), so it is rendered
        # with the same names as the goal.
        lines.append("  " + d.name + " : " + pretty(d.type, names))
    if decls:
        lines.append("  " + "-" * 40)
    lines.append("  " + pretty(goal.ty, names))
    return "\n".join(lines)


def pretty_state(state) -> str:
    lines = []
    if state.theorem_name:
        lines.append("theorem " + state.theorem_name + ":")
    for i, g in enumerate(state.goals, 1):
        lines.append("Goal %d:" % i)
        lines.append(pretty_goal(g))
    return "\n".join(lines)
