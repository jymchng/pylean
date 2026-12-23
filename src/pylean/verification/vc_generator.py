"""Contract extraction and verification-condition generation.

Usage::

    @contract
    @requires(lambda x: x >= 0)
    @ensures(lambda x, result: result == x + 1)
    def increment(x: int) -> int:
        return x + 1

    report = verify_program(increment)
    print(report.render())

The decorators store the contract lambdas; their Python ASTs are
translated into the symbolic semantics (never executed as trust
evidence).  ``verify_program`` translates the function body into the
statement language, generates the obligations and discharges them:

* obligations provable by the internal kernel-backed linear reasoning
  over Nat are ``VERIFIED``;
* obligations discharged by an optional external solver are
  ``UNVERIFIED (solver)`` -- never theorems;
* everything else is ``FAILED``.

The obligation list of a report is ordered rather than left in the order the
rules ran: by source line when the obligation is attributed to one, then by
kind in ``OBLIGATION_KIND_ORDER``, then by generation order (the sort is
stable).  The same input therefore renders the same report twice, and a
report diffs by line instead of by accident.
"""

from __future__ import annotations

import ast as pyast
import inspect
import textwrap
from dataclasses import dataclass, field
from typing import Callable, Dict, List, Optional, Tuple

from pylean.verification.semantics import (
    Sym,
    Var,
    IntVal,
    BoolVal,
    Add,
    Eq,
    Le,
    Lt,
    And,
    Or,
    Not,
    Implies,
    Ite,
    c,
    to_string,
    free_vars,
    simplify,
)
from pylean.verification.weakest_precondition import (
    Assign,
    AugAssign,
    If,
    While,
    Assert,
    Return,
    Break,
    Continue,
    Fail,
    UnrolledFor,
    Noop,
    Raise,
    wp,
    safety_obligations,
)


# ---------------------------------------------------------------------------
# contract decorators
# ---------------------------------------------------------------------------

def requires(cond: Callable) -> Callable:
    def deco(f: Callable) -> Callable:
        contracts = list(getattr(f, "__pylean_requires__", []))
        contracts.append(cond)
        f.__pylean_requires__ = contracts
        return f
    return deco


def ensures(cond: Callable) -> Callable:
    def deco(f: Callable) -> Callable:
        contracts = list(getattr(f, "__pylean_ensures__", []))
        contracts.append(cond)
        f.__pylean_ensures__ = contracts
        return f
    return deco


def invariant(cond: Callable) -> Callable:
    def deco(f: Callable) -> Callable:
        contracts = list(getattr(f, "__pylean_invariant__", []))
        contracts.append(cond)
        f.__pylean_invariant__ = contracts
        return f
    return deco


def contract(f: Callable) -> Callable:
    """Mark a function as formally specified.  The decorator stores the
    source for contract extraction."""
    f.__pylean_contract__ = True
    return f


# ---------------------------------------------------------------------------
# lambda AST translation
# ---------------------------------------------------------------------------

def _lambda_source(fn: Callable) -> str:
    src = inspect.getsource(fn)
    return textwrap.dedent(src).strip()


def _lambda_body_expr(fn: Callable) -> pyast.expr:
    """Find the contract lambda in the source.

    ``inspect.getsource`` on a lambda defined in a decorator line returns
    the whole decorated block, so we parse it and select the lambda whose
    parameter list matches the contract callable's signature.
    """
    import inspect as _inspect
    want = list(_inspect.signature(fn).parameters)
    tree = pyast.parse(_lambda_source(fn))
    candidates = []
    for node in pyast.walk(tree):
        if isinstance(node, pyast.Lambda):
            params = [a.arg for a in node.args.args]
            if params == want:
                candidates.append(node)
    if not candidates:
        raise ValueError(
            "no contract lambda with parameters %r found in the source"
            % (want,))
    return candidates[0].body


def translate_lambda(fn: Callable, scope: Dict[str, Sym],
                     unsupported: Optional[List[str]] = None) -> Sym:
    """Translate a contract lambda into a symbolic proposition.

    The lambda's own parameter names are bound to the verification scope:
    a parameter whose name already exists in ``scope`` maps to that entry;
    a trailing parameter conventionally named ``result``/``res``/``ret``
    maps to the function result ``__result__``; anything else becomes a
    fresh symbolic variable.

    ``unsupported`` is the sink for constructs the translator has no rule
    for. When it is given, such a construct is appended to it (as a message
    naming the construct and the source expression) and the proposition is
    ``True``, so verification continues and the caller records the entry as a
    FAILED obligation. Without a sink there is nowhere to record it and the
    error is raised.
    """
    import inspect as _inspect
    sig_params = list(_inspect.signature(fn).parameters)
    binding = dict(scope)
    for i, p in enumerate(sig_params):
        if p in scope:
            continue
        if i == len(sig_params) - 1 and p.lower() in (
                "result", "res", "ret", "__result__", "output", "out"):
            binding[p] = Var("__result__")
        else:
            binding[p] = Var(p)
    body = _lambda_body_expr(fn)
    try:
        return _translate_expr(body, binding)
    except _UnsupportedContract as exc:
        if unsupported is None:
            raise ValueError(exc.message) from None
        unsupported.append(exc.message)
        return BoolVal(True)


class _UnsupportedContract(Exception):
    """A contract expression this translator has no rule for.

    It is not a bare error: the verification path turns it into an explicit
    ``Fail`` obligation (see ``translate_lambda``) so the report names the
    construct instead of aborting with a traceback. The message names both the
    construct and the source expression.
    """

    def __init__(self, message: str) -> None:
        super().__init__(message)
        self.message = message


def _contract_text(node: pyast.expr) -> str:
    """The source spelling of a contract sub-expression, for a message."""
    try:
        return pyast.unparse(node)
    except Exception:  # pragma: no cover - unparse covers every parsed node
        return type(node).__name__


def _unsupported(what: str, node: pyast.expr) -> _UnsupportedContract:
    return _UnsupportedContract(what + ": " + _contract_text(node))


_OPS = {
    pyast.Add: "+", pyast.Sub: "-", pyast.Mult: "*",
    pyast.FloorDiv: "//", pyast.Mod: "%",
}


def _translate_expr(node: pyast.expr, scope: Dict[str, Sym]) -> Sym:
    if isinstance(node, pyast.Name):
        if node.id in scope:
            return scope[node.id]
        raise ValueError("unknown identifier in contract: " + node.id)
    if isinstance(node, pyast.Constant):
        if isinstance(node.value, bool):
            return BoolVal(node.value)
        if isinstance(node.value, int):
            return IntVal(node.value)
        raise _unsupported("a constant in contract", node)
    if isinstance(node, pyast.Compare):
        if len(node.ops) != 1:
            raise _unsupported("a chained comparison in contract", node)
        left = _translate_expr(node.left, scope)
        right = _translate_expr(node.comparators[0], scope)
        op = node.ops[0]
        if isinstance(op, pyast.Eq):
            return Eq(left, right)
        if isinstance(op, pyast.NotEq):
            return Not(Eq(left, right))
        if isinstance(op, pyast.Lt):
            return Lt(left, right)
        if isinstance(op, pyast.LtE):
            return Le(left, right)
        if isinstance(op, pyast.Gt):
            return Lt(right, left)
        if isinstance(op, pyast.GtE):
            return Le(right, left)
        raise _unsupported("a comparison in contract", node)
    if isinstance(node, pyast.IfExp):
        return Ite(_translate_expr(node.test, scope),
                   _translate_expr(node.body, scope),
                   _translate_expr(node.orelse, scope))
    if isinstance(node, pyast.BoolOp):
        values = [_translate_expr(v, scope) for v in node.values]
        result = values[-1]
        for v in reversed(values[:-1]):
            result = And(v, result) if isinstance(node.op, pyast.And) \
                else Or(v, result)
        return result
    if isinstance(node, pyast.UnaryOp):
        inner = _translate_expr(node.operand, scope)
        if isinstance(node.op, pyast.Not):
            return Not(inner)
        if isinstance(node.op, pyast.USub):
            return IntVal(-1) * inner
        raise _unsupported("a unary operator in contract", node)
    if isinstance(node, pyast.BinOp):
        left = _translate_expr(node.left, scope)
        right = _translate_expr(node.right, scope)
        op = _OPS.get(type(node.op))
        if op is None:
            raise _unsupported("a binary operator in contract", node)
        return _mk_binop(op, left, right)
    if isinstance(node, pyast.Subscript):
        # `xs[i]` is the semantics' list element: its safety walk is where the
        # index-bounds obligation is generated, under the short-circuit guard
        # of the enclosing `and`/`or`.
        from pylean.verification.semantics import ListElem
        if not isinstance(node.value, pyast.Name):
            raise _unsupported("a subscript of something other than a name",
                               node)
        return ListElem(node.value.id, _translate_expr(node.slice, scope))
    if isinstance(node, pyast.Call):
        fn = node.func
        if isinstance(fn, ast_name := pyast.Name) and fn.id == "len":
            if len(node.args) == 1 and isinstance(node.args[0], pyast.Name):
                from pylean.verification.semantics import ListLen
                return ListLen(node.args[0].id)
        raise _unsupported("a call in contract", node)
    raise _unsupported("an expression in contract: "
                       + type(node).__name__, node)


def _mk_binop(op: str, left: Sym, right: Sym) -> Sym:
    from pylean.verification.semantics import Add, Sub, Mul, FloorDiv, Mod
    return {"+": Add, "-": Sub, "*": Mul, "//": FloorDiv,
            "%": Mod}[op](left, right)


def _translate_operand(node: pyast.expr,
                       scope: Dict[str, Sym]) -> Optional[Sym]:
    """Translate an evaluated operand, dropping a plain string constant.

    A message like ``raise ValueError("negative")`` has no symbolic content
    and no safety obligation, while everything else is translated normally.
    """
    if isinstance(node, pyast.Constant) and isinstance(node.value, str):
        return None
    return _translate_expr(node, scope)


def _route_raises(stmts: List, handler: List) -> List:
    """Make a matching raise in ``stmts`` run ``handler``.

    A ``raise ZeroDivisionError`` inside ``try ... except
    ZeroDivisionError`` is caught, so its path is the handler's, not an
    unproved exception exit.  A raise that already has a handler (an inner
    ``try`` caught it) is left alone, and so is a raise of another type - no
    handler matches it.  The rewrite follows ``if`` branches; a raise inside a
    nested loop is left alone, because the exception would leave the loop and
    the inlined handler does not model that.
    """
    out = []
    for stmt in stmts:
        if (isinstance(stmt, Raise) and stmt.handler is None
                and stmt.exception == "ZeroDivisionError"):
            out.append(Raise(stmt.exception, stmt.exprs, handler))
        elif isinstance(stmt, If):
            out.append(If(stmt.cond, _route_raises(stmt.then, handler),
                          _route_raises(stmt.orelse, handler)))
        else:
            out.append(stmt)
    return out


ast_name = pyast.Name


# ---------------------------------------------------------------------------
# function body translation
# ---------------------------------------------------------------------------

def translate_body(f: Callable, scope: Dict[str, Sym]) -> Tuple[List, List]:
    """Translate a function body into statements.

    Returns ``(statements, used_scopes)``.  Assignments introduce fresh
    symbolic variables (SSA-style naming keeps WP substitution sound).
    """
    src = _source_of(f)
    tree = pyast.parse(textwrap.dedent(src))
    fn_node = None
    for node in pyast.walk(tree):
        if isinstance(node, pyast.FunctionDef) and node.name == f.__name__:
            fn_node = node
    if fn_node is None:
        raise ValueError("cannot find the function body")
    ctx = _BodyTranslator(scope, _collect_annotations(textwrap.dedent(src)))
    stmts = ctx.translate_list(fn_node.body)
    return stmts, ctx.scopes


def _source_of(f: Callable) -> str:
    try:
        return inspect.getsource(f)
    except (OSError, TypeError) as exc:
        raise ValueError("the function must be defined in a real file") from exc


class _BodyTranslator:
    def __init__(self, scope: Dict[str, Sym],
                 annotations: Optional[Dict[int, List]] = None) -> None:
        self.base_scope = dict(scope)
        self.scopes: List[Dict[str, Sym]] = []
        self.counter = 0
        self.annotations = annotations or {}
        # Depth of literal-`for` bodies being unrolled.  A `break`/`continue`
        # translated inside one records the scope it occurs in, which is what
        # the unrolling's wp uses to check that exit in the right state.  A
        # `while`'s exits carry it too but ignore it (its invariant is the
        # summary), and nested loops are unaffected.
        self._unrolling = 0

    def fresh(self, base: str) -> Sym:
        self.counter += 1
        return Var("%s!%d" % (base, self.counter))

    def translate_list(self, stmts, scope: Optional[Dict[str, Sym]] = None) -> List:
        out = []
        current = dict(self.base_scope if scope is None else scope)
        for s in stmts:
            new_stmts, current = self.translate_stmt(s, current)
            out.extend(new_stmts)
        return out

    def translate_stmt(self, s: pyast.stmt,
                       scope: Dict[str, Sym]) -> Tuple[List, Dict[str, Sym]]:
        if isinstance(s, pyast.Return):
            value = _translate_expr(s.value, scope)
            return [Return(value)], scope
        if isinstance(s, pyast.Assign):
            if len(s.targets) != 1 or not isinstance(s.targets[0], pyast.Name):
                raise ValueError("only simple single-target assignments are "
                                 "supported")
            value = _translate_expr(s.value, scope)
            fresh = self.fresh(s.targets[0].id)
            new_scope = dict(scope)
            new_scope[s.targets[0].id] = fresh
            return [Assign(fresh.name, value)], new_scope
        if isinstance(s, pyast.AugAssign):
            if not isinstance(s.target, pyast.Name):
                raise ValueError("augmented assignment to a simple name "
                                 "expected")
            value = _translate_expr(s.value, scope)
            op = _OPS.get(type(s.op))
            if op is None:
                # An operator the symbolic semantics has no rule for is an
                # explicit unsupported-construct obligation, never a silent
                # no-op: `Fail` makes wp record it and the discharger mark it
                # FAILED, so a report can never read VERIFIED for it.
                return [Fail("an augmented assignment with this operator")], \
                    scope
            fresh = self.fresh(s.target.id)
            new_scope = dict(scope)
            new_scope[s.target.id] = fresh
            return [Assign(fresh.name,
                           _mk_binop(op, Var(self._latest(s.target.id, scope)),
                                     value))], new_scope
        if isinstance(s, pyast.If):
            cond = _translate_expr(s.test, scope)
            then = self.translate_list(s.body, scope)
            orelse = self.translate_list(s.orelse, scope)
            return [If(cond, then, orelse)], scope
        if isinstance(s, pyast.Assert):
            cond = _translate_expr(s.test, scope)
            msg = s.msg.id if isinstance(s.msg, pyast.Name) else ""
            return [Assert(cond, msg)], scope
        if isinstance(s, pyast.Break):
            return [Break(dict(scope) if self._unrolling else None)], scope
        if isinstance(s, pyast.Continue):
            return [Continue(dict(scope) if self._unrolling else None)], scope
        if isinstance(s, pyast.While):
            cond = _translate_expr(s.test, scope)
            body = self.translate_list(s.body, scope)
            orelse = self.translate_list(s.orelse, scope)
            inv = self._while_invariant(s, scope)
            variant = self._while_variant(s, scope)
            return [While(cond, body, inv, variant,
                          "line %d" % s.lineno, orelse)], scope
        if isinstance(s, pyast.For):
            return self.translate_for(s, scope)
        if isinstance(s, pyast.Match):
            return self.translate_match(s, scope), scope
        if isinstance(s, pyast.Try):
            return self.translate_try(s, scope), scope
        if isinstance(s, pyast.Raise):
            return self.translate_raise(s, scope)
        if isinstance(s, (pyast.Import, pyast.ImportFrom, pyast.Pass)):
            return [], scope
        if isinstance(s, pyast.Expr):
            return self.translate_expr_stmt(s, scope)
        raise ValueError("unsupported statement: " + type(s).__name__)

    def translate_expr_stmt(
            self, s: pyast.Expr,
            scope: Dict[str, Sym]) -> Tuple[List, Dict[str, Sym]]:
        """Translate a bare expression statement.

        Only ``print(...)`` is modelled: it changes no state, so it becomes a
        ``Noop`` carrying its translated operands.  The operands are kept
        (rather than the statement being dropped) because they are still
        evaluated: the safety walk reads them for index-bounds and division
        obligations.  Anything else stays unsupported by name - a docstring
        is an ``Expr`` too, and is not silently swallowed.
        """
        call = s.value
        if not (isinstance(call, pyast.Call)
                and isinstance(call.func, pyast.Name)
                and call.func.id == "print"):
            raise ValueError("unsupported statement: Expr")
        args = [_translate_expr(a.value if isinstance(a, pyast.Starred) else a,
                                scope)
                for a in call.args]
        args.extend(_translate_expr(k.value, scope) for k in call.keywords)
        return [Noop(args)], scope

    def translate_raise(self, s: pyast.Raise,
                        scope: Dict[str, Sym]) -> Tuple[List, Dict[str, Sym]]:
        """Translate ``raise X(...)`` into a ``Raise`` that ends the path.

        ``X`` labels the exception obligation; the arguments are kept because
        they are evaluated (and so walked for safety) before the exception
        leaves.  A string argument is a message with no symbolic content and
        is dropped, but any other argument is translated.  A bare ``raise``
        and ``raise ... from ...`` have no state to model here and refuse by
        name.
        """
        if s.cause is not None:
            raise ValueError("a `raise ... from ...` is not supported")
        if s.exc is None:
            raise ValueError("a bare `raise` is not supported")
        exc = s.exc
        if isinstance(exc, pyast.Name):
            name = exc.id
            exprs: List[Sym] = []
        elif isinstance(exc, pyast.Call) and isinstance(exc.func, pyast.Name):
            name = exc.func.id
            exprs = [e for e in (_translate_operand(a, scope)
                                 for a in exc.args) if e is not None]
            exprs.extend(e for e in (_translate_operand(k.value, scope)
                                     for k in exc.keywords)
                         if e is not None)
        else:
            raise ValueError("unsupported raise expression")
        return [Raise(name, exprs)], scope

    def translate_try(self, s: pyast.Try, scope: Dict[str, Sym]) -> List:
        """Translate a `try`/`except ZeroDivisionError` into the `if` rule.

        The handler runs exactly when a division in the body has a zero
        divisor, and the existing `if` rule already states that: the body is
        the `then` branch under the conjunction of its own division-safety
        conditions, and the handler is the `else` branch, taken when one of
        them fails.  So `try: return a // b except ZeroDivisionError: return 0`
        becomes `if b != 0: return a // b else: return 0`, whose division-safety
        obligation is `b != 0 -> b != 0` (discharged) instead of the bare
        `b != 0` a failed guard would leave.

        The handler is checked under the negation of that conjunction, which
        is weaker than the real exception condition (a division might be
        unreachable): the handler is then proved in more cases than it can
        run in, which is the safe direction.  Anything the semantics cannot
        name - a `finally`, an `else`, a bare `except`, several handlers, an
        exception other than ZeroDivisionError, a bound exception name -
        refuses by name rather than being guessed at.
        """
        if s.finalbody:
            raise ValueError("a `finally` on a `try` is not supported")
        if s.orelse:
            raise ValueError("an `else` on a `try` is not supported")
        if len(s.handlers) != 1:
            raise ValueError("a `try` with more than one `except` is not "
                             "supported")
        handler = s.handlers[0]
        if handler.type is None:
            raise ValueError("an `except` without an exception type is not "
                             "supported")
        if not (isinstance(handler.type, pyast.Name)
                and handler.type.id == "ZeroDivisionError"):
            raise ValueError("an `except` of another exception is not "
                             "supported")
        if handler.name:
            raise ValueError("an `except` that binds a name is not supported")
        caught = self.translate_list(handler.body, scope)
        body = _route_raises(self.translate_list(s.body, scope), caught)
        conditions = []
        for _label, formula in safety_obligations(body):
            # A safety obligation is `path guard -> divisor != 0`; at the top
            # of the body that guard is `True`, and `simplify` does not fold
            # an `Implies`, so unwrap it here: the condition itself is what
            # the handler is the alternative to.
            if isinstance(formula, Implies) \
                    and isinstance(formula.left, BoolVal) \
                    and formula.left.value:
                conditions.append(formula.right)
            else:
                conditions.append(formula)
        guard = _conjoin(conditions) if conditions else BoolVal(True)
        return [If(guard, body, caught)]

    def translate_match(self, s: pyast.Match, scope: Dict[str, Sym]) -> List:
        """Translate a `match` over literal/wildcard cases into `if`/`elif`.

        `match x: case 0: A; case _: B` is `if x == 0: A else: B`, so the
        existing `If` rule - both branches under their guards, never one
        standing in for the other - decides it.  A wildcard is the final
        `else`; with no wildcard the chain ends in an empty `else`, which is
        Python's fall-through: the path where no case matched still has to
        establish the postcondition, so it is constrained like any other,
        not dropped.

        Cases are read last to first and wrapped, which builds the chain in
        source order.  A case's guard is the pattern's equality conjoined
        with its `if` guard.  Patterns the semantics cannot decide (capture,
        class, sequence, or-patterns, a non-literal value) refuse by name
        rather than being guessed at.
        """
        subject = _translate_expr(s.subject, scope)
        chain: List = []
        for case in reversed(s.cases):
            # The pattern is decided before the body is translated: a
            # capture pattern would otherwise fail on the first use of the
            # name it binds, with a message about an unknown identifier
            # instead of the pattern this slice does not model.
            guard = self._pattern_guard(case.pattern, subject)
            if case.guard is not None:
                extra = _translate_expr(case.guard, scope)
                guard = extra if guard is None else And(guard, extra)
            body = self.translate_list(case.body, scope)
            if guard is None:
                # A wildcard matches everything: the cases after it are
                # unreachable, exactly as in Python.
                chain = body
            else:
                chain = [If(guard, body, chain)]
        return chain

    def _pattern_guard(self, p: pyast.pattern,
                       subject: Sym) -> Optional[Sym]:
        """The condition a pattern matches on, or None for a wildcard."""
        if isinstance(p, pyast.MatchValue):
            v = p.value
            if isinstance(v, pyast.Constant):
                if isinstance(v.value, bool):
                    return Eq(subject, BoolVal(v.value))
                if isinstance(v.value, int):
                    return Eq(subject, IntVal(v.value))
            raise ValueError("unsupported match value pattern")
        if isinstance(p, pyast.MatchSingleton):
            if isinstance(p.value, bool):
                return Eq(subject, BoolVal(p.value))
            raise ValueError("unsupported match pattern: singleton "
                             + repr(p.value))
        if isinstance(p, pyast.MatchAs):
            if p.pattern is None and p.name is None:
                return None
            raise ValueError("unsupported match pattern: capture pattern")
        if isinstance(p, pyast.MatchClass):
            raise ValueError("unsupported match pattern: class pattern")
        if isinstance(p, pyast.MatchSequence):
            raise ValueError("unsupported match pattern: sequence pattern")
        if isinstance(p, pyast.MatchOr):
            raise ValueError("unsupported match pattern: or pattern")
        raise ValueError("unsupported match pattern: " + type(p).__name__)

    def _latest(self, name: str, scope: Dict[str, Sym]) -> str:
        sym = scope.get(name)
        if sym is not None and isinstance(sym, Var):
            return sym.name
        return name

    def translate_for(self, s: pyast.For,
                      scope: Dict[str, Sym]) -> Tuple[List, Dict[str, Sym]]:
        """Translate a ``for`` into statements and the scope after it.

        Four iterables are modelled: ``range(..)``, which becomes a guarded
        loop; a tuple/list display, whose fixed length lets the loop be
        unrolled exactly (see :meth:`translate_for_literal`);
        ``enumerate(..)`` of such a display, unrolled with both names
        (see :meth:`translate_for_enumerate`); and ``zip(..)`` of such
        displays, unrolled pairwise (see :meth:`translate_for_zip`).  Anything
        else is refused by name rather than approximated.
        """
        if isinstance(s.iter, (pyast.Tuple, pyast.List)):
            return self.translate_for_literal(s, scope)
        call = s.iter
        if isinstance(call, pyast.Dict):
            raise ValueError(
                "a dict literal is not unrolled: a dict has no fixed "
                "element order and only a tuple/list literal or range(..) "
                "is supported")
        if (isinstance(call, pyast.Call)
                and isinstance(call.func, pyast.Attribute)
                and call.func.attr == "items"):
            raise ValueError(
                "iterating over `.items()` is not supported: a dict is not "
                "unrolled")
        if (isinstance(call, pyast.Call)
                and isinstance(call.func, pyast.Name)
                and call.func.id == "enumerate"):
            return self.translate_for_enumerate(s, call, scope)
        if (isinstance(call, pyast.Call)
                and isinstance(call.func, pyast.Name)
                and call.func.id == "zip"):
            return self.translate_for_zip(s, call, scope)
        if not (isinstance(call, pyast.Call)
                and isinstance(call.func, pyast.Name)
                and call.func.id == "range"):
            raise ValueError("only `for .. in range(..)` or a tuple/list "
                             "literal is supported")
        if not isinstance(s.target, pyast.Name):
            raise ValueError("only a simple name as the `for` target is "
                             "supported")
        args = call.args
        if len(args) == 1:
            start: Sym = IntVal(0)
            stop = _translate_expr(args[0], scope)
        elif len(args) == 2:
            start = _translate_expr(args[0], scope)
            stop = _translate_expr(args[1], scope)
        elif len(args) == 3:
            raise ValueError("`range` with a step is not supported")
        else:
            raise ValueError("`range` takes one to three arguments")
        # The counter is a fresh name of its own rather than `x` itself,
        # because the body may reassign `x`; `x` inside the body reads the
        # counter.  The `# invariant:` comment is translated in the loop's own
        # scope so it can name `x`.  The increment keeps the counter's name
        # instead of a fresh one: it is the last statement of the body, so no
        # later statement reads the old value, and the invariant - which names
        # the counter - is preserved by `counter + 1` rather than handed back
        # to itself unchanged.
        counter = self.fresh("for_" + s.target.id)
        inner = dict(scope)
        inner[s.target.id] = Var(counter.name)
        body = self.translate_list(s.body, inner)
        # Python's `continue` in a `for` still advances the iterator, while a
        # `while` body's continue would skip the increment at its end and spin
        # forever. Put the increment in front of every `continue` (and after
        # the body for the ordinary path) so the desugaring keeps Python's
        # meaning; wp then checks the invariant against the advanced counter on
        # the continue path too.
        body = self._inject_increment(body, counter.name)
        body = body + [Assign(counter.name,
                              Add(Var(counter.name), IntVal(1)))]
        inv = self._while_invariant(s, inner)
        return [Assign(counter.name, start),
                While(Lt(Var(counter.name), stop), body, inv,
                      label="line %d" % s.lineno)], scope

    def translate_for_literal(self, s: pyast.For,
                              scope: Dict[str, Sym],
                              ) -> Tuple[List, Dict[str, Sym]]:
        """Unroll ``for x in (e1, ..., en): BODY`` into n copies of BODY.

        The iterable is a tuple/list display, so its length is fixed and the
        loop is exactly its elements in order.  Each copy binds ``x`` to a
        fresh SSA name, so a copy reads what the previous one left and an
        earlier binding is never overwritten; the scope threaded from copy to
        copy is what makes consecutive iterations see each other's names.
        The element expressions are translated once, in the scope the loop is
        entered from: Python evaluates the whole display before the first
        iteration, so a body that reassigns a name an element mentions must
        not change that element's value.

        An ``# invariant:`` comment becomes a check before every copy and one
        more after the last one: the ``UnrolledFor`` wp records each as an
        obligation of its own kind (``loop invariant (iteration N)`` /
        ``loop invariant (exit)``), walked back to the function's parameters.
        With the loop gone there is no ``While`` to carry it, and the exit
        check is the exit obligation, stated in the state the last iteration
        leaves.  A check that fails makes the report FAILED, never VERIFIED,
        and the postcondition no longer repeats the checks as conjuncts.
        Without an invariant comment the unrolling is still exact (it is not
        an over-approximation), so nothing is required.

        ``break`` and ``continue`` written directly in the body are what the
        unrolling can model exactly: a ``break`` ends the copy and drops every
        later one, a ``continue`` drops the rest of the copy and the next one
        starts.  An exit inside a branch is kept as the branch's own ``if``
        and handled by the ``UnrolledFor`` wp: the branch that exits is
        checked against the postcondition in the state it leaves, while the
        other branch goes on with the later copies.  The copies are then one
        ``UnrolledFor`` statement (with the scopes each starts and ends in)
        rather than a flat list, because the two exits of one branch are
        checked in different states and only the scopes say which is which.
        A nested real loop is left alone: its ``break``/``continue`` belong to
        it, and the ``While`` rule handles them.
        """
        if not isinstance(s.target, pyast.Name):
            raise ValueError("only a simple name as the `for` target is "
                             "supported")
        if s.orelse:
            raise ValueError("an `else` on a `for` over a tuple/list literal "
                             "is not supported")
        elements = s.iter.elts
        for element in elements:
            if isinstance(element, pyast.Starred):
                raise ValueError("a starred element in a `for` literal is "
                                 "not supported")
        values = [_translate_expr(element, scope) for element in elements]
        return self._unroll_literal(s, scope, [[v] for v in values],
                                    [s.target.id])

    def translate_for_enumerate(self, s: pyast.For, call: pyast.Call,
                                scope: Dict[str, Sym],
                                ) -> Tuple[List, Dict[str, Sym]]:
        """Unroll ``for i, x in enumerate((e1, ..., en)): BODY``.

        ``enumerate`` of a literal is the same fixed-length unrolling with
        two bound names per copy: ``i`` is the position (a constant) and
        ``x`` the element.  Both get a fresh SSA name per iteration, and the
        invariant is checked per iteration (reading both names) plus at the
        exit, exactly as for the plain literal.
        """
        if s.orelse:
            raise ValueError("an `else` on a `for` over enumerate(..) is not "
                             "supported")
        if len(call.args) != 1 or call.keywords:
            raise ValueError("`enumerate` with a start is not supported")
        seq = call.args[0]
        if not isinstance(seq, (pyast.Tuple, pyast.List)):
            raise ValueError("only `enumerate(..)` over a tuple/list literal "
                             "is supported")
        if not (isinstance(s.target, pyast.Tuple)
                and len(s.target.elts) == 2
                and all(isinstance(e, pyast.Name) for e in s.target.elts)):
            raise ValueError("only `for i, x in enumerate(..)` with two "
                             "simple names is supported")
        elements = seq.elts
        for element in elements:
            if isinstance(element, pyast.Starred):
                raise ValueError("a starred element in a `for` literal is "
                                 "not supported")
        values = [_translate_expr(element, scope) for element in elements]
        rows = [[IntVal(number - 1), value]
                for number, value in enumerate(values, start=1)]
        return self._unroll_literal(
            s, scope, rows, [s.target.elts[0].id, s.target.elts[1].id])

    def _unroll_literal(self, s: pyast.For, scope: Dict[str, Sym],
                        rows: List[List[Sym]], names: List[str],
                        ) -> Tuple[List, Dict[str, Sym]]:
        """Unroll a fixed-length literal into one copy per row.

        ``names`` is the target and every row is one iteration's values for
        those names: one name for a plain literal, ``(index, element)`` for
        ``enumerate`` and ``(a, b, ...)`` for ``zip``.
        """
        out: List = []
        copies: List = []
        entry_scopes: List = []
        checks: List = []
        has_invariant = bool(self._annotations(s))
        current = dict(scope)
        branch_exit = False
        self._unrolling += 1
        try:
            for number, row in enumerate(rows, start=1):
                bindings = {name: self.fresh(name) for name in names}
                inner = dict(current)
                inner.update(bindings)
                entry_scopes.append(dict(inner))
                copy: List = [Assign(bindings[name].name, value)
                              for name, value in zip(names, row)]
                if has_invariant:
                    # The check runs after the targets are bound: the values
                    # themselves stand in for the fresh SSA names.
                    check_scope = dict(current)
                    check_scope.update(zip(names, row))
                    checks.append((
                        "loop invariant (iteration %d) (line %d)"
                        % (number, s.lineno),
                        self._invariant_sym(s, check_scope), number - 1))
                leave = None
                for stmt in s.body:
                    new_stmts, inner = self.translate_stmt(stmt, inner)
                    for translated in new_stmts:
                        if self._branch_exit(translated) is not None:
                            branch_exit = True
                        if isinstance(translated, (Break, Continue)):
                            leave = translated
                            break
                        copy.append(translated)
                    if leave is not None:
                        break
                copies.append(copy)
                current = inner
                if isinstance(leave, Break):
                    break
        finally:
            self._unrolling -= 1
        if has_invariant:
            checks.append(("loop invariant (exit) (line %d)" % s.lineno,
                           self._invariant_sym(s, current), len(copies)))
        if branch_exit or checks:
            # A check needs the scopes of every copy, and a branch exit needs
            # them per path: one statement keeps both, and the wp above turns
            # each check into its own obligation.
            out.append(UnrolledFor(copies, entry_scopes, dict(current),
                                   checks))
        else:
            for copy in copies:
                out.extend(copy)
        return out, current

    def translate_for_zip(self, s: pyast.For, call: pyast.Call,
                          scope: Dict[str, Sym],
                          ) -> Tuple[List, Dict[str, Sym]]:
        """Unroll ``for a, b in zip((e1, ..), (f1, ..)): BODY`` pairwise.

        Every argument must be a tuple/list literal, so each length is fixed.
        Python's ``zip`` stops at the shortest iterable, and the unrolling
        reproduces that truncation exactly (it is Python's own semantics, not
        an over-approximation): the number of copies is the shortest length.
        Each copy binds one fresh SSA name per target name.
        """
        if s.orelse:
            raise ValueError("an `else` on a `for` over zip(..) is not "
                             "supported")
        if call.keywords:
            raise ValueError("`zip` with keyword arguments is not supported")
        if not call.args:
            raise ValueError("`zip` needs at least one iterable")
        for arg in call.args:
            if not isinstance(arg, (pyast.Tuple, pyast.List)):
                raise ValueError("only `zip(..)` over tuple/list literals is "
                                 "supported")
        if not (isinstance(s.target, pyast.Tuple)
                and len(s.target.elts) == len(call.args)
                and all(isinstance(e, pyast.Name) for e in s.target.elts)):
            raise ValueError("only `for a, b, ... in zip(..)` with one simple "
                             "name per iterable is supported")
        seqs: List[List[Sym]] = []
        for arg in call.args:
            elements = arg.elts
            for element in elements:
                if isinstance(element, pyast.Starred):
                    raise ValueError("a starred element in a `for` literal is "
                                     "not supported")
            seqs.append([_translate_expr(element, scope)
                         for element in elements])
        # Python truncates to the shortest iterable; do the same.
        length = min(len(seq) for seq in seqs)
        rows = [[seq[t] for seq in seqs] for t in range(length)]
        return self._unroll_literal(s, scope, rows,
                                    [e.id for e in s.target.elts])

    def _branch_exit(self, stmt) -> Optional[object]:
        """A ``break``/``continue`` hidden in a branch of ``stmt``, or None.

        The unrolling handles one inside a branch through the ``UnrolledFor``
        wp; this only detects it, to decide whether the copies must stay one
        statement.  The walk stops at ``While``: a nested real loop owns its
        own exits, and the ``While`` rule handles them.
        """
        if isinstance(stmt, If):
            return self._branch_exit_in(stmt.then) \
                or self._branch_exit_in(stmt.orelse)
        return None

    def _branch_exit_in(self, stmts: List) -> Optional[object]:
        for stmt in stmts:
            if isinstance(stmt, (Break, Continue)):
                return stmt
            hidden = self._branch_exit(stmt)
            if hidden is not None:
                return hidden
        return None

    def _inject_increment(self, stmts: List, counter: str) -> List:
        """Rewrite every `continue` that belongs to this loop into
        `counter += 1; continue`."""
        out = []
        for s in stmts:
            if isinstance(s, Continue):
                out.append(Assign(counter, Add(Var(counter), IntVal(1))))
                out.append(s)
            elif isinstance(s, If):
                out.append(If(s.cond,
                              self._inject_increment(s.then, counter),
                              self._inject_increment(s.orelse, counter)))
            else:
                # A nested loop owns its own `continue`; anything else has none.
                out.append(s)
        return out

    def _invariant_exprs(self, s: pyast.stmt, scope) -> List[Sym]:
        # invariants are attached as comments of the form
        #   # invariant: <expr>   (possibly several)
        return [_translate_expr(pyast.parse(text, mode="eval").body, scope)
                for text in self._annotations(s)]

    def _invariant_sym(self, s: pyast.stmt, scope) -> Sym:
        """The `# invariant:` comments of ``s`` conjoined, in ``scope``."""
        exprs = self._invariant_exprs(s, scope)
        result = exprs[0]
        for expr in exprs[1:]:
            result = And(result, expr)
        return result

    def _while_invariant(self, s: pyast.stmt, scope) -> Sym:
        if not self._annotations(s):
            raise ValueError(
                "while loops require an explicit invariant comment "
                "'# invariant: <expr>' (the generator never assumes "
                "loop properties)")
        return self._invariant_sym(s, scope)

    def _while_variant(self, s: pyast.While, scope) -> Optional[Sym]:
        variants = self._annotations(s, prefix="variant")
        if not variants:
            return None
        return _translate_expr(pyast.parse(variants[0], mode="eval").body,
                               scope)

    def _annotations(self, s: pyast.stmt, prefix: str = "invariant") -> List[str]:
        """Recover ``# invariant: <expr>`` / ``# variant: <expr>`` comments
        attached to the statement at ``s.lineno`` (comments are not part of
        the AST; they are collected from the source by the tokenizer)."""
        hits = self.annotations.get(s.lineno, [])
        return [text for kind, text in hits if kind == prefix]


def _collect_annotations(src: str) -> Dict[int, List]:
    """Map every statement line to the ``# invariant:`` / ``# variant:``
    comments that directly precede it.

    Python's AST drops comments, so the source is re-tokenized: a comment
    line is *pending* until the next real token, whose line it attaches to.
    """
    import io
    import tokenize

    out: Dict[int, List] = {}
    pending: List = []
    last_real_line = None
    try:
        toks = tokenize.generate_tokens(io.StringIO(src).readline)
        for tok in toks:
            if tok.type == tokenize.COMMENT:
                text = tok.string[1:].strip()          # drop the '#'
                low = text.lower()
                pair = None
                if low.startswith("invariant:"):
                    pair = ("invariant",
                            text[len("invariant:"):].strip())
                elif low.startswith("variant:"):
                    pair = ("variant",
                            text[len("variant:"):].strip())
                if pair is not None:
                    if (last_real_line is not None
                            and tok.start[0] == last_real_line):
                        # trailing comment on the statement's own line
                        out.setdefault(last_real_line, []).append(pair)
                    else:
                        pending.append(pair)
            elif tok.type in (tokenize.NL, tokenize.NEWLINE,
                              tokenize.INDENT, tokenize.DEDENT,
                              tokenize.ENCODING, tokenize.ENDMARKER):
                continue
            else:
                if pending:
                    out.setdefault(tok.start[0], []).extend(pending)
                    pending = []
                last_real_line = tok.start[0]
    except (tokenize.TokenError, IndentationError, SyntaxError):
        return out
    return out


# ---------------------------------------------------------------------------
# verification report
# ---------------------------------------------------------------------------

@dataclass
class Obligation:
    kind: str
    formula: Sym
    status: str          # VERIFIED | UNVERIFIED (solver) | FAILED
    detail: str = ""
    # A solver answer is not a proof: the backend that answered and the
    # one-line reason the answer is not one are kept beside the canonical
    # status, so a reader knows what to install or trust instead of guessing.
    backend: str = ""
    reason: str = ""

    @property
    def solver_label(self) -> str:
        """The status as the report renders it: the backend named, if any."""
        if self.status == "UNVERIFIED (solver)" and self.backend:
            return "UNVERIFIED (solver: %s)" % self.backend
        return self.status


@dataclass
class VerificationReport:
    function: str
    obligations: List[Obligation] = field(default_factory=list)
    used_axioms: List[str] = field(default_factory=list)

    @property
    def verified(self) -> bool:
        return bool(self.obligations) and \
            all(o.status == "VERIFIED" for o in self.obligations)

    @property
    def partially_verified(self) -> bool:
        return not self.verified and \
            any(o.status != "FAILED" for o in self.obligations)

    def render(self, source: Optional[List[str]] = None,
               line_offset: int = 0) -> str:
        """The human report.

        ``source`` is the verified file's lines, when the caller read the file
        from disk: a FAILED obligation that is attributed to a source line
        (``_kind_line``) then shows that line's text under it, so a reader does
        not have to find the statement themselves.  Obligations without a line
        (the postcondition, a contract failure) and lines outside the file are
        left out, and the text is stripped - the report is not a code listing.

        ``line_offset`` maps the recorded line to the file: the translator
        parses the function's own source block (``inspect.getsource``), so its
        line numbers are relative to that block and the caller - which knows
        where the block starts - supplies the difference.  It defaults to 0 so
        a report rendered without the file keeps the numbers it records.
        """
        lines = ["Verification Report",
                 "===================", "",
                 "Function: " + self.function, "",
                 "Obligations:"]
        for o in self.obligations:
            kind = o.kind
            n = _kind_line(kind)
            if n > 0 and line_offset:
                kind = kind.replace("(line %d)" % n,
                                    "(line %d)" % (n + line_offset))
            lines.append("  [%s] %s: %s" % (o.solver_label, kind,
                                            to_string(o.formula)))
            if o.detail:
                lines.append("         " + o.detail)
            if source is not None and o.status == "FAILED":
                if n > 0:
                    n = n + line_offset
                if 0 < n <= len(source):
                    text = source[n - 1].strip()
                    if text:
                        lines.append("         line %d: %s" % (n, text))
        lines.append("")
        if self.verified:
            lines.append("Kernel:  all generated proofs independently "
                         "verified.")
            lines.append("Result:  VERIFIED")
        elif self.partially_verified:
            # "Partial" covers two different things and the message has to
            # keep them apart: an obligation that is only solver-checked is
            # evidence but not a theorem, while a FAILED one is no evidence at
            # all. Naming the counts says which, and a zero count is left out
            # so a report with no solver answer never mentions one.
            failed = 0
            solver = 0
            for o in self.obligations:
                if o.status == "FAILED":
                    failed += 1
                elif o.status == "UNVERIFIED (solver)":
                    solver += 1
            parts = []
            if failed:
                parts.append("%d failed" % failed)
            if solver:
                parts.append("%d solver-only (not theorems)" % solver)
            if not parts:
                parts.append("some obligations are unresolved")
            lines.append("Result:  PARTIALLY VERIFIED ("
                         + ", ".join(parts) + ")")
        else:
            lines.append("Result:  FAILED (obligations remain unresolved)")
        if self.used_axioms:
            lines.append("Axioms:  " + ", ".join(self.used_axioms))
        return "\n".join(lines)


# ---------------------------------------------------------------------------
# the verifier
# ---------------------------------------------------------------------------

# ---------------------------------------------------------------------------
# the obligation order
# ---------------------------------------------------------------------------

# Every base kind of obligation the verifier can produce, as _kind_base()
# spells it: the kind without its source-line attribution or reason.  It is the
# list docs/DESIGN.md's obligation table must cover exactly, and
# tests/verification/test_obligation_kinds.py checks the two against each
# other, so a new kind cannot land undocumented.
OBLIGATION_KINDS = [
    "unsupported construct",
    "loop invariant initialization",
    "loop invariant preservation",
    "loop invariant",
    "termination variant",
    "loop exit",
    "division safety",
    "index bounds",
    "postcondition",
]

# The order a report lists its obligations in, by base kind.  It is part of the
# output, so it is written down once: a diagnostic that explains why the rest
# may be missing comes first, then a loop's obligations in the order a reader
# checks them (the invariant holds on entry, the body preserves it, the variant
# decreases, the exit establishes the postcondition), then the safety
# obligations, and the postcondition last as the summary of the function.
#
# A kind not listed here sorts after every listed one, in generation order.
OBLIGATION_KIND_ORDER = list(OBLIGATION_KINDS)


def _kind_base(kind: str) -> str:
    """The kind without its source-line attribution or reason.

    ``"loop exit (line 7)"`` -> ``"loop exit"`` and
    ``"unsupported construct: a closure"`` -> ``"unsupported construct"``.
    """
    base = kind
    at = base.rfind(" (line ")
    if at >= 0 and base.endswith(")"):
        base = base[:at]
    colon = base.find(": ")
    if colon >= 0:
        base = base[:colon]
    # An unrolled loop's checks are one base kind: `loop invariant (iteration
    # 2)` and `loop invariant (exit)` differ only in which check they are.
    if base.startswith("loop invariant ("):
        return "loop invariant"
    return base


# Where `loop invariant (exit)` sorts among the checks: after every iteration.
_EXIT_AFTER_ALL = 1 << 30


def _kind_iteration(kind: str) -> int:
    """Which check of an unrolled loop ``kind`` is, for the report order.

    ``loop invariant (iteration 2)`` is the second check and ``loop invariant
    (exit)`` comes after every iteration.  Every other kind is 0, so it keeps
    the order it had.
    """
    base = kind
    at = base.rfind(" (line ")
    if at >= 0 and base.endswith(")"):
        base = base[:at]
    prefix = "loop invariant ("
    if not base.startswith(prefix) or not base.endswith(")"):
        return 0
    inner = base[len(prefix):-1]
    if inner == "exit":
        return _EXIT_AFTER_ALL
    if inner.startswith("iteration "):
        digits = inner[len("iteration "):]
        if digits.isdigit():
            return int(digits)
    return 0


def _kind_rank(kind: str) -> int:
    """Position of ``kind`` in OBLIGATION_KIND_ORDER; unlisted kinds last."""
    base = _kind_base(kind)
    for i, known in enumerate(OBLIGATION_KIND_ORDER):
        if base == known:
            return i
    return len(OBLIGATION_KIND_ORDER)


def _kind_line(kind: str) -> int:
    """The source line a kind is attributed to (``"... (line 7)"``), or -1."""
    marker = "(line "
    at = kind.rfind(marker)
    if at < 0 or not kind.endswith(")"):
        return -1
    digits = kind[at + len(marker):-1]
    if digits == "":
        return -1
    n = 0
    for ch in digits:
        if ch < "0" or ch > "9":
            return -1
        n = n * 10 + (ord(ch) - ord("0"))
    return n


def order_obligations(obligations: List[Obligation]) -> List[Obligation]:
    """Sort obligations into the report's stable, source-ordered list.

    The key is the source line when the kind carries one (ascending), then the
    kind's rank in OBLIGATION_KIND_ORDER, and nothing else: Python's ``sorted``
    is stable, so obligations the key cannot tell apart stay in the order the
    wp walk and the rules generated them.  An obligation with no source line
    (the postcondition, an unsupported construct) follows every attributed
    one.

    Without this the order is whatever the backwards wp walk happened to
    append: an inner loop's obligations come before its enclosing loop's, so
    the same program can read differently from the source.
    """
    def key(o: Obligation):
        line = _kind_line(o.kind)
        # The checks of one unrolled loop share a line and a rank, and wp
        # generates them in reverse; the iteration number is what puts them
        # back in source order.
        iteration = _kind_iteration(o.kind)
        if line < 0:
            return (1, 0, _kind_rank(o.kind), iteration)
        return (0, line, _kind_rank(o.kind), iteration)

    return sorted(obligations, key=key)


def verify_program(f: Callable,
                   discharger: Optional[Callable[[Sym], str]] = None,
                   ) -> VerificationReport:
    """Verify a contract-annotated function.

    ``discharger`` is an optional callable ``Sym -> str`` returning
    "VERIFIED" or "UNVERIFIED (solver)" for one obligation.  Without one,
    the internal kernel-backed checker is used and honest failures are
    reported.
    """
    from pylean.verification.discharge import default_discharger
    discharger = discharger or default_discharger

    param_names = list(f.__code__.co_varnames[:f.__code__.co_argcount])
    scope: Dict[str, Sym] = {n: Var(n) for n in param_names}
    scope["__result__"] = Var("__result__")

    unsupported: List[str] = []
    requires = [translate_lambda(r, scope, unsupported)
                for r in getattr(f, "__pylean_requires__", [])]
    ensures = [translate_lambda(e, dict(scope,
               __result__=Var("__result__")), unsupported)
               for e in getattr(f, "__pylean_ensures__", [])]
    invariants = [translate_lambda(i, dict(scope,
                 __result__=Var("__result__")), unsupported)
                 for i in getattr(f, "__pylean_invariant__", [])]
    stmts, _scopes = translate_body(f, scope)
    # A contract the translator has no rule for is an obligation, not an
    # abort: one `Fail` per construct, placed at the entry of the body so it
    # can never be mistaken for unreachable code (a `Fail` appended after the
    # last `return` would be dropped as dead). wp records the obligation and
    # continues, so the rest of the body is still analysed.
    if unsupported:
        stmts = [Fail(reason) for reason in unsupported] + stmts

    obligations: List[Obligation] = []
    pre = _conjoin(requires) if requires else BoolVal(True)
    post = _conjoin(ensures) if ensures else BoolVal(True)
    if invariants:
        # A function-level `@invariant` is an *exit* condition, not an entry
        # one: it must hold wherever the function leaves. Folding it into the
        # postcondition is what makes that true at every exit rather than
        # only at the final value, because wp applies Q at every `return`
        # (substituting `__result__`) and, through the loop's postcondition,
        # at every `break` out of a loop. Checking it only against the
        # function's last expression would miss an early return entirely.
        post = And(_conjoin(invariants), post)

    body_wp, side = wp(stmts, post)
    for label, formula in side:
        if (label.startswith("loop invariant initialization")
                or label.startswith("loop invariant (")
                or label.startswith("exception path")):
            # The initialization obligation, an unrolled loop's checks and an
            # exception path are proved in the state they are reached from,
            # where the function's precondition holds: the main obligation
            # gets it as an implication's premise, and these have to as well
            # or a check whose invariant follows from `requires` would report
            # a failure it does not have.
            formula = Implies(pre, formula)
        obligations.append(Obligation(label, formula, "FAILED"))
    # The safety walk starts from the function's precondition: it is assumed
    # at entry everywhere else in the calculus, so an index or divisor the
    # precondition constrains is not reported as unsafe.
    for label, formula in safety_obligations(stmts, pre):
        obligations.append(Obligation(label, formula, "FAILED"))
    main = simplify(Implies(pre, body_wp))
    obligations.append(Obligation("postcondition", main, "FAILED"))
    obligations = order_obligations(obligations)

    report = VerificationReport(f.__name__, obligations)
    used_axioms: List[str] = []
    for o in obligations:
        used_axioms.extend(_record_answer(o, discharger(o.formula)))
    report.used_axioms = sorted(set(used_axioms))
    return report


# The canonical status of an answer that came from a solver backend. The
# backend itself is kept apart (Obligation.backend) so every consumer compares
# one spelling of the status.
_SOLVER_PREFIX = "UNVERIFIED (solver"


def _record_answer(o: Obligation, answer) -> List[str]:
    """Store one discharger answer on ``o`` and return its axioms.

    A discharger returns ``(status, detail, axioms)``; it may add a fourth
    element naming the solver backend, or spell it in the status
    (``UNVERIFIED (solver: z3)``).  Either way the status is canonicalised to
    ``UNVERIFIED (solver)`` and the backend plus the reason are recorded beside
    it, which is what makes the report and the JSON say *why* a solver answer is
    not a proof.
    """
    if len(answer) >= 4:
        status, detail, axioms, backend = (answer[0], answer[1], answer[2],
                                           answer[3])
    else:
        status, detail, axioms = answer[0], answer[1], answer[2]
        backend = ""
    if status.startswith(_SOLVER_PREFIX):
        if not backend:
            backend = _solver_backend(status)
        status = "UNVERIFIED (solver)"
        o.backend = backend
        o.reason = detail
    o.status = status
    o.detail = detail
    return axioms


def _solver_backend(status: str) -> str:
    """The backend a status spells as ``UNVERIFIED (solver: NAME)``, or ""."""
    rest = status[len(_SOLVER_PREFIX):].strip()
    if not rest.startswith(":"):
        return ""
    rest = rest[1:].strip()
    if rest.endswith(")"):
        rest = rest[:-1]
    return rest.strip()


def _conjoin(props: List[Sym]) -> Sym:
    result = props[-1]
    for p in reversed(props[:-1]):
        result = And(p, result)
    return result
