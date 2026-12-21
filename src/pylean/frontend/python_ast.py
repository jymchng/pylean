"""Python AST translation for theorem statements.

Translates Python expressions (the bodies of ``@theorem`` functions) into
kernel propositions over the elaborated local binders.  This is the
PyLean expression subset -- anything outside it is rejected with a
structured diagnostic, never silently ignored.
"""

from __future__ import annotations

import ast
from typing import Dict, Optional, Tuple

from pylean.kernel import (
    Expr,
    Sort,
    Var,
    Const,
    App,
    Lam,
    Pi,
    level_zero,
    level_one,
    level_param,
    app_n,
)
from pylean.kernel.expressions import substitute_levels_in_expr
from pylean.frontend.diagnostics import DiagnosticBag, SourceLocation


class TranslationError(Exception):
    def __init__(self, message: str, diag: DiagnosticBag) -> None:
        super().__init__(message)
        self.diag = diag


class StatementTranslator:
    """Translates Python expression ASTs into kernel expressions.

    ``scope`` maps Python variable names to (kind, payload):
    * ``("var", index)``     -- a de Bruijn variable (theorem parameter)
    * ``("const", name)``    -- an environment constant
    """

    def __init__(self, scope: Dict[str, Tuple[str, object]],
                 diagnostics: DiagnosticBag,
                 file: str = "<stdin>") -> None:
        self.scope = scope
        self.diag = DiagnosticBag() if diagnostics is None else diagnostics
        self.file = file

    # ------------------------------------------------------------------
    def translate(self, node: ast.expr) -> Expr:
        try:
            return self._tr(node)
        except TranslationError:
            raise
        except Exception as exc:  # unexpected -- still fail closed
            self.diag.error("unsupported construct: %s" % exc,
                            self._loc(node))
            raise TranslationError(str(exc), self.diag)

    def _loc(self, node) -> Optional[SourceLocation]:
        if node is None or not hasattr(node, "lineno"):
            return None
        return SourceLocation(self.file, node.lineno, node.col_offset)

    def _fail(self, node, message: str, **kw) -> None:
        self.diag.error(message, self._loc(node), **kw)
        raise TranslationError(message, self.diag)

    # ------------------------------------------------------------------
    def _tr(self, node: ast.expr) -> Expr:
        if isinstance(node, ast.Name):
            return self._tr_name(node)
        if isinstance(node, ast.Compare):
            return self._tr_compare(node)
        if isinstance(node, ast.BoolOp):
            return self._tr_boolop(node)
        if isinstance(node, ast.UnaryOp):
            return self._tr_unaryop(node)
        if isinstance(node, ast.BinOp):
            return self._tr_binop(node)
        if isinstance(node, ast.Call):
            return self._tr_call(node)
        if isinstance(node, ast.Constant):
            return self._tr_constant(node)
        if isinstance(node, ast.IfExp):
            return self._tr_ifexp(node)
        self._fail(node, "unsupported expression: " + ast.dump(node)[:80])

    # ------------------------------------------------------------------
    def _tr_name(self, node: ast.Name) -> Expr:
        entry = self.scope.get(node.id)
        if entry is None:
            self._fail(node, "unknown identifier '%s'" % node.id,
                       possible_resolution="check the spelling or import "
                                           "the constant")
        kind, payload = entry
        if kind == "var":
            return Var(payload)
        if kind == "const":
            decl = payload
            return Const(decl.name,
                         tuple(level_param(lv) for lv in decl.levels))
        self._fail(node, "unknown scope entry kind " + kind)

    def _tr_compare(self, node: ast.Compare) -> Expr:
        if len(node.ops) != 1 or len(node.comparators) != 1:
            self._fail(node, "chained comparisons are not supported")
        left = self._tr(node.left)
        right = self._tr(node.comparators[0])
        op = node.ops[0]
        if isinstance(op, ast.Eq):
            return self._eq(left, right)
        if isinstance(op, ast.NotEq):
            return app_n(Const("Not"), [self._eq(left, right)])
        self._fail(node, "unsupported comparison operator: "
                   + type(op).__name__)
        return app_n(Const("Not"), [self._eq(left, right)])

    def _eq(self, left: Expr, right: Expr) -> Expr:
        # infer the type of `left` from the scope when possible; otherwise
        # require the caller to have arranged a Nat-typed equality
        ty = self._infer_type(left)
        return app_n(Const("Eq", (ty_level(ty),)), [ty, left, right])

    def _infer_type(self, e: Expr) -> Expr:
        # in the statement language every term is either a Nat expression
        # or a proposition variable; Eq over propositions is meaningless,
        # so we default to Nat unless the term is a bound type variable
        if isinstance(e, Var):
            return Const("Nat")
        # constant application like add a b : Nat
        return Const("Nat")

    def _tr_boolop(self, node: ast.BoolOp) -> Expr:
        values = [self._tr(v) for v in node.values]
        if isinstance(node.op, ast.And):
            result = values[-1]
            for v in reversed(values[:-1]):
                result = app_n(Const("And", (level_zero(),)), [v, result])
            return result
        if isinstance(node.op, ast.Or):
            result = values[-1]
            for v in reversed(values[:-1]):
                result = app_n(Const("Or", (level_zero(),)), [v, result])
            return result
        self._fail(node, "unsupported boolean operator")

    def _tr_unaryop(self, node: ast.UnaryOp) -> Expr:
        if isinstance(node.op, ast.Not):
            return app_n(Const("Not"), [self._tr(node.operand)])
        if isinstance(node.op, ast.USub):
            inner = self._tr(node.operand)
            # negation of numerals is not a Nat: reject
            self._fail(node, "unary minus is not supported over Nat")
        self._fail(node, "unsupported unary operator: " + type(node.op).__name__)

    def _tr_binop(self, node: ast.BinOp) -> Expr:
        left = self._tr(node.left)
        right = self._tr(node.right)
        if isinstance(node.op, ast.Add):
            return app_n(Const("Nat.add"), [left, right])
        if isinstance(node.op, ast.Mult):
            return app_n(Const("Nat.mul"), [left, right])
        self._fail(node, "unsupported arithmetic operator: "
                   + type(node.op).__name__)

    def _tr_call(self, node: ast.Call) -> Expr:
        func = node.func
        name = None
        if isinstance(func, ast.Name):
            name = func.id
        elif isinstance(func, ast.Attribute):
            name = func.attr
        if name is None:
            self._fail(node, "only simple function calls are supported")
        args = [self._tr(a) for a in node.args]
        if name in ("forall", "Forall"):
            if len(args) != 2 or not isinstance(node.args[0], ast.Call):
                self._fail(node, "forall(name, type, predicate) expected")
            binder_call = node.args[0]
            bargs = binder_call.args
            if len(bargs) != 2:
                self._fail(node, "forall((name, type), predicate) expected")
            bname = bargs[0].id if isinstance(bargs[0], ast.Name) else None
            bty_node = bargs[1]
            bty = self._tr(bty_node)
            inner_scope = dict(self.scope)
            # extend scope: the binder shadows the outermost var slot --
            # we shift all existing vars by one and add the binder at 0
            inner_scope = {k: (("var", v + 1) if kind == "var" else (kind, v))
                           for k, (kind, v) in inner_scope.items()}
            inner_scope[bname or "_"] = ("var", 0)
            sub = StatementTranslator(inner_scope, self.diag, self.file)
            pred = sub.translate(node.args[1])
            return Pi(bname or "_", bty, pred)
        if name in ("exists", "Exists"):
            if len(args) != 2 or not isinstance(node.args[0], ast.Call):
                self._fail(node, "exists((name, type), predicate) expected")
            bargs = node.args[0].args
            bname = bargs[0].id if isinstance(bargs[0], ast.Name) else None
            bty = self._tr(bargs[1])
            inner_scope = {k: (("var", v + 1) if kind == "var" else (kind, v))
                           for k, (kind, v) in self.scope.items()}
            inner_scope[bname or "_"] = ("var", 0)
            sub = StatementTranslator(inner_scope, self.diag, self.file)
            pred = sub.translate(node.args[1])
            return app_n(Const("Exists", (level_param("u_1"),)),
                         [bty, Lam(bname or "_", bty, pred)])
        if name in ("implies", "Implies"):
            if len(args) != 2:
                self._fail(node, "implies(A, B) expected")
            return Pi("_h", args[0], args[1])
        if name in ("And", "Or", "Not", "Iff"):
            conn = {"And": "And", "Or": "Or", "Not": "Not", "Iff": "Iff"}[name]
            if conn == "Not":
                if len(args) != 1:
                    self._fail(node, "Not(A) expected")
                return app_n(Const("Not"), args)
            if len(args) != 2:
                self._fail(node, "%s(A, B) expected" % conn)
            lvls = (level_zero(),) if conn in ("And", "Or") else ()
            return app_n(Const(conn, lvls), args)
        # fall back to an environment constant applied to the arguments
        entry = self.scope.get(name)
        if entry is not None and entry[0] == "const":
            decl = entry[1]
            const = Const(decl.name,
                          tuple(level_param(lv) for lv in decl.levels))
            return app_n(const, args)
        self._fail(node, "unknown function '%s'" % name,
                   possible_resolution="use a declared constant or a "
                                       "proposition constructor")

    def _tr_constant(self, node: ast.Constant) -> Expr:
        v = node.value
        if isinstance(v, bool):
            if v:
                return Const("True")
            return Const("False")
        if isinstance(v, int) and v >= 0:
            if v > 4096:
                self._fail(node, "numerals above 4096 are not supported")
            result = Const("Nat.zero")
            for _ in range(v):
                result = App(Const("Nat.succ"), result)
            return result
        self._fail(node, "unsupported constant: " + repr(v))

    def _tr_ifexp(self, node: ast.IfExp) -> Expr:
        # (A if c else B) translates to (c and A) or (not c and B)
        c = self._tr(node.test)
        a = self._tr(node.body)
        b = self._tr(node.orelse)
        not_c = app_n(Const("Not"), [c])
        return app_n(Const("Or", (level_zero(),)),
                     [app_n(Const("And", (level_zero(),)), [c, a]),
                      app_n(Const("And", (level_zero(),)), [not_c, b])])


def ty_level(ty: Expr) -> object:
    """The universe level for ``Eq`` over ``ty``: Nat lives in ``Type 0``."""
    return level_one()
