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
        parts = [_argument(head, names, head=True)]
        parts += [_argument(a, names, head=False) for a in args]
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


# The probe head an argument is re-parsed beside. It only has to be a name the
# certificate reader resolves, so the probe is about the argument's own
# delimiters and nothing else.
_PROBE = "Nat.zero"


def _argument(e: Expr, names: List[str], head: bool) -> str:
    """Render an application's head or argument, parenthesised when it must be.

    The decision is made by re-parsing, not from a list of node kinds: the
    argument is put in the position it will occupy - ``(HEAD probe)`` or
    ``(probe ARG)`` - once bare and once wrapped in parentheses, and both
    texts are read back with the same reader certificates use
    (``cli/certificate.py``). If the wrapped text parses and the bare one
    either fails or parses to something else, the bare form is ambiguous and
    the parentheses are printed. A ``Lam`` is the clear case: ``(f fun (x :
    Nat) => x)`` reads ``fun`` as a constant and then chokes on ``=>``, while
    ``(f (fun (x : Nat) => x))`` is the lambda. A ``Pi`` whose binder is used
    needs no parentheses - ``(f (x : Nat) -> x)`` already reads as one
    argument, because the ``->`` and its codomain are consumed inside the
    group.

    When neither text parses there is nothing to compare, so the argument is
    left as it was: adding parentheses could not make it readable, and this
    slice does not claim the printer's whole output is in the reader's
    language (it is not - ``Eq.{1}`` and the arrow form ``Nat -> Nat`` are
    spellings only the printer produces).
    """
    text = pretty(e, names)
    if head:
        bare = "(" + text + " " + _PROBE + ")"
        wrapped = "((" + text + ") " + _PROBE + ")"
    else:
        bare = "(" + _PROBE + " " + text + ")"
        wrapped = "(" + _PROBE + " (" + text + "))"
    if _reparses_differently(bare, wrapped):
        return "(" + text + ")"
    return text


def _reparses_differently(bare: str, wrapped: str) -> bool:
    """Does wrapping change what ``bare`` parses to?

    True only when ``wrapped`` parses and ``bare`` does not, or parses to
    another term. The reader is imported here rather than at module level: the
    pretty printer is used by the REPL and the CLI imports it, so a top-level
    import of the CLI's certificate module would tie the two packages together
    for a decision that is only needed when this printer actually runs.
    """
    from pylean.cli.certificate import CertificateError, parse_term
    try:
        want = parse_term(wrapped)
    except CertificateError:
        return False
    try:
        got = parse_term(bare)
    except CertificateError:
        return True
    return got != want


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
