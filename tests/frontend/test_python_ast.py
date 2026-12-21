"""Tests for the Python statement translator (``pylean.frontend.python_ast``).

The translator turns small Python expression ASTs into kernel
propositions and must reject everything outside its supported subset
with a structured :class:`TranslationError` (never silently ignore a
construct).
"""

import ast

import pytest

from pylean.frontend.diagnostics import DiagnosticBag
from pylean.frontend.python_ast import (
    StatementTranslator,
    TranslationError,
    ty_level,
)
from pylean.kernel import (
    App,
    Const,
    Lam,
    Pi,
    Var,
    app_n,
    level_one,
    level_param,
    level_zero,
)

FILE = "theorem.py"


@pytest.fixture()
def stdlib_env():
    from pylean.stdlib import build_stdlib
    return build_stdlib()


@pytest.fixture()
def nat_scope(stdlib_env):
    """Scope with two Nat parameters (``m`` outer, ``n`` inner) and Nat."""
    return {
        "n": ("var", 0),
        "m": ("var", 1),
        "Nat": ("const", stdlib_env.get("Nat")),
    }


@pytest.fixture()
def prop_scope():
    """Scope with two proposition variables and the logic constants."""
    return {"p": ("var", 1), "q": ("var", 0)}


def translate(src, scope, file=FILE):
    """Parse ``src`` as an expression and translate it."""
    diag = DiagnosticBag()
    translator = StatementTranslator(scope, diag, file)
    node = ast.parse(src, mode="eval").body
    return translator, node


def translate_ok(src, scope):
    translator, node = translate(src, scope)
    expr = translator.translate(node)
    assert not translator.diag.has_errors
    return expr


def expect_error(src, scope, match=None):
    translator, node = translate(src, scope)
    with pytest.raises(TranslationError, match=match) as excinfo:
        translator.translate(node)
    return translator, excinfo


def eq_nat(left, right):
    """The kernel encoding of ``Eq Nat left right`` used by the translator."""
    return app_n(Const("Eq", (ty_level(Const("Nat")),)),
                 [Const("Nat"), left, right])


def numeral(n):
    result = Const("Nat.zero")
    for _ in range(n):
        result = App(Const("Nat.succ"), result)
    return result


# ---------------------------------------------------------------------------
# ty_level
# ---------------------------------------------------------------------------

def test_ty_level_is_level_one():
    assert ty_level(Const("Nat")) == level_one()


# ---------------------------------------------------------------------------
# names and scope entries
# ---------------------------------------------------------------------------

def test_name_translates_to_de_brujn_variable(nat_scope):
    assert translate_ok("n", nat_scope) == Var(0)
    assert translate_ok("m", nat_scope) == Var(1)


def test_unknown_identifier_fails_with_resolution_hint(nat_scope):
    translator, excinfo = expect_error("zzz", nat_scope, match="unknown identifier 'zzz'")
    assert translator.diag.has_errors
    diag = translator.diag.items[0]
    assert diag.possible_resolution != ""


def test_unknown_scope_entry_kind_fails():
    translator = StatementTranslator({"x": ("bogus", None)}, DiagnosticBag())
    node = ast.parse("x", mode="eval").body
    with pytest.raises(TranslationError, match="unknown scope entry kind bogus"):
        translator.translate(node)


def test_translate_wraps_unexpected_scope_errors():
    """A malformed scope entry fails closed with a recorded diagnostic."""
    translator, node = translate("n", {"n": ("var",)})
    with pytest.raises(TranslationError) as excinfo:
        translator.translate(node)
    assert "unsupported construct" in translator.diag.items[0].message
    assert excinfo.value.diag is translator.diag


def test_missing_diagnostics_argument_creates_a_bag():
    translator = StatementTranslator({"n": ("var", 0)}, None)
    assert isinstance(translator.diag, DiagnosticBag)
    node = ast.parse("n", mode="eval").body
    assert translator.translate(node) == Var(0)


# ---------------------------------------------------------------------------
# comparisons
# ---------------------------------------------------------------------------

def test_equality_translation(nat_scope):
    assert translate_ok("n == n", nat_scope) == eq_nat(Var(0), Var(0))


def test_equality_of_two_terms(nat_scope):
    assert translate_ok("n == m", nat_scope) == eq_nat(Var(0), Var(1))


def test_equality_with_numeral(nat_scope):
    assert translate_ok("n == 1", nat_scope) == \
        eq_nat(Var(0), numeral(1))


def test_equality_type_inference_for_non_variable_left(nat_scope):
    """``0 == 0`` goes through ``_infer_type`` with a non-Var term."""
    assert translate_ok("0 == 0", nat_scope) == \
        eq_nat(numeral(0), numeral(0))


def test_inequality_translation(nat_scope):
    expected = app_n(Const("Not"), [eq_nat(Var(0), numeral(2))])
    assert translate_ok("n != 2", nat_scope) == expected


def test_chained_comparisons_rejected(nat_scope):
    expect_error("0 < n < 5", nat_scope,
                 match="chained comparisons are not supported")


@pytest.mark.parametrize("src", ["n < 0", "n > 0", "n <= 0", "n >= 0"])
def test_unsupported_comparison_operators_rejected(nat_scope, src):
    expect_error(src, nat_scope, match="unsupported comparison operator")


# ---------------------------------------------------------------------------
# boolean operators
# ---------------------------------------------------------------------------

def test_and_boolop(prop_scope):
    expected = app_n(Const("And", (level_zero(),)), [Var(1), Var(0)])
    assert translate_ok("p and q", prop_scope) == expected


def test_or_boolop(prop_scope):
    expected = app_n(Const("Or", (level_zero(),)), [Var(1), Var(0)])
    assert translate_ok("p or q", prop_scope) == expected


def test_and_is_right_associative(prop_scope):
    """``p and q and r`` nests to the right: And(p, And(q, r))."""
    scope = {"p": ("var", 2), "q": ("var", 1), "r": ("var", 0)}
    inner = app_n(Const("And", (level_zero(),)), [Var(1), Var(0)])
    expected = app_n(Const("And", (level_zero(),)), [Var(2), inner])
    assert translate_ok("p and q and r", scope) == expected


def test_not_unaryop(prop_scope):
    assert translate_ok("not p", prop_scope) == \
        app_n(Const("Not"), [Var(1)])


def test_unsupported_boolop_rejected():
    """A BoolOp outside And/Or cannot be spelled in Python; the node is
    constructed directly to cover the rejection path."""
    node = ast.BoolOp(op=ast.BitOr(),
                      values=[ast.Name(id="p"), ast.Name(id="q")])
    translator = StatementTranslator({"p": ("var", 0), "q": ("var", 1)},
                                     DiagnosticBag())
    with pytest.raises(TranslationError, match="unsupported boolean operator"):
        translator.translate(node)


def test_unary_minus_rejected(nat_scope):
    expect_error("-n", nat_scope, match="unary minus is not supported over Nat")


def test_unary_plus_rejected(nat_scope):
    expect_error("+n", nat_scope, match="unsupported unary operator: UAdd")


# ---------------------------------------------------------------------------
# arithmetic binary operators
# ---------------------------------------------------------------------------

def test_addition_translation(nat_scope):
    expected = app_n(Const("Nat.add"), [Var(0), numeral(1)])
    assert translate_ok("n + 1", nat_scope) == expected


def test_multiplication_translation(nat_scope):
    expected = app_n(Const("Nat.mul"), [Var(0), numeral(2)])
    assert translate_ok("n * 2", nat_scope) == expected


@pytest.mark.parametrize("src", ["n - 1", "n / 1"])
def test_unsupported_arithmetic_rejected(nat_scope, src):
    expect_error(src, nat_scope, match="unsupported arithmetic operator")


# ---------------------------------------------------------------------------
# quantifiers and proposition constructors
# ---------------------------------------------------------------------------

def test_forall_translation(nat_scope):
    expr = translate_ok("forall(Nat(n, Nat), n == n)", nat_scope)
    assert isinstance(expr, Pi)
    assert expr.name == "n"
    assert expr.domain == Const("Nat")
    assert expr.codomain == eq_nat(Var(0), Var(0))


def test_forall_binder_shadows_outer(nat_scope):
    """The outer ``n`` (Var 0) shifts to Var 1 and is shadowed; ``m``
    shifts to Var 2."""
    expr = translate_ok("forall(Nat(n, Nat), m == n)", nat_scope)
    assert isinstance(expr, Pi)
    assert expr.codomain == eq_nat(Var(2), Var(0))


def test_forall_wrong_arity_rejected(nat_scope):
    expect_error("forall(Nat(n, Nat))", nat_scope,
                 match="forall\\(name, type, predicate\\) expected")


def test_forall_extra_arguments_rejected(nat_scope):
    expect_error("forall(Nat(n, Nat), n == n, 3)", nat_scope,
                 match="forall\\(name, type, predicate\\) expected")


def test_forall_non_call_binder_rejected(nat_scope):
    expect_error("forall(n, n == n)", nat_scope,
                 match="forall\\(name, type, predicate\\) expected")


def test_forall_binder_call_with_one_argument_rejected(nat_scope):
    expect_error("forall(Nat(n), n == n)", nat_scope,
                 match="forall\\(\\(name, type\\), predicate\\) expected")


def test_exists_translation(nat_scope):
    expr = translate_ok("exists(Nat(n, Nat), n == n)", nat_scope)
    expected = app_n(Const("Exists", (level_param("u_1"),)),
                     [Const("Nat"),
                      Lam("n", Const("Nat"), eq_nat(Var(0), Var(0)))])
    assert expr == expected


def test_exists_anonymous_binder(nat_scope):
    """A non-Name binder argument falls back to the ``_`` binder name."""
    expr = translate_ok("exists(Nat(1, Nat), n == n)", nat_scope)
    lam = expr.arg  # App(Const Exists..., [ty, Lam])
    assert isinstance(lam, Lam)
    assert lam.name == "_"


def test_exists_non_call_binder_rejected(nat_scope):
    expect_error("exists(n, n == n)", nat_scope,
                 match="exists\\(\\(name, type\\), predicate\\) expected")


def test_implies_translation(prop_scope):
    expr = translate_ok("implies(p, q)", prop_scope)
    assert expr == Pi("_h", Var(1), Var(0))


def test_implies_wrong_arity_rejected(nat_scope):
    expect_error("implies(n == n)", nat_scope,
                 match="implies\\(A, B\\) expected")


def test_and_call_translation(prop_scope):
    expected = app_n(Const("And", (level_zero(),)), [Var(1), Var(0)])
    assert translate_ok("And(p, q)", prop_scope) == expected


def test_or_call_translation(prop_scope):
    expected = app_n(Const("Or", (level_zero(),)), [Var(1), Var(0)])
    assert translate_ok("Or(p, q)", prop_scope) == expected


def test_iff_call_translation(prop_scope):
    """``Iff`` carries no universe levels."""
    expected = app_n(Const("Iff"), [Var(1), Var(0)])
    assert translate_ok("Iff(p, q)", prop_scope) == expected


def test_not_call_translation(prop_scope):
    assert translate_ok("Not(p)", prop_scope) == \
        app_n(Const("Not"), [Var(1)])


def test_and_call_wrong_arity_rejected(nat_scope):
    expect_error("And(n)", nat_scope, match="And\\(A, B\\) expected")


def test_not_call_wrong_arity_rejected(nat_scope):
    expect_error("Not(n, n)", nat_scope, match="Not\\(A\\) expected")


# ---------------------------------------------------------------------------
# constant calls and unknown functions
# ---------------------------------------------------------------------------

def test_scope_constant_call(stdlib_env):
    scope = {"add": ("const", stdlib_env.get("Nat.add")),
             "n": ("var", 0), "m": ("var", 1)}
    expected = app_n(Const("Nat.add"), [Var(0), Var(1)])
    assert translate_ok("add(n, m)", scope) == expected


def test_attribute_call_uses_the_attribute_name(stdlib_env):
    scope = {"add": ("const", stdlib_env.get("Nat.add")),
             "n": ("var", 0), "m": ("var", 1)}
    expected = app_n(Const("Nat.add"), [Var(0), Var(1)])
    assert translate_ok("obj.add(n, m)", scope) == expected


def test_unknown_function_rejected(nat_scope):
    translator, excinfo = expect_error("binder(n, Nat)", nat_scope,
                                       match="unknown function 'binder'")
    diag = translator.diag.items[0]
    assert diag.possible_resolution != ""


def test_non_simple_call_rejected(nat_scope):
    expect_error("(lambda x: x)(n)", nat_scope,
                 match="only simple function calls are supported")


# ---------------------------------------------------------------------------
# constants
# ---------------------------------------------------------------------------

def test_true_and_false_constants():
    assert translate_ok("True", {}) == Const("True")
    assert translate_ok("False", {}) == Const("False")


def test_zero_constant():
    assert translate_ok("0", {}) == Const("Nat.zero")


def test_numeral_constants():
    assert translate_ok("3", {}) == numeral(3)


def test_numeral_above_limit_rejected():
    expect_error("5000", {}, match="numerals above 4096 are not supported")


def test_limit_is_inclusive():
    """4096 itself is still accepted (checked iteratively to avoid deep
    recursive structural equality on the 4096-deep application spine)."""
    translator, node = translate("4096", {})
    expr = translator.translate(node)
    assert not translator.diag.has_errors
    current = expr
    depth = 0
    while isinstance(current, App):
        current = current.arg
        depth += 1
    assert depth == 4096
    assert current == Const("Nat.zero")


def test_string_constant_rejected():
    expect_error("'hi'", {}, match="unsupported constant")


def test_negative_constant_node_rejected():
    """Negative literals are UnaryOps in Python; a bare negative Constant
    node (no source location) must still be rejected."""
    translator = StatementTranslator({}, DiagnosticBag())
    node = ast.Constant(value=-5)
    with pytest.raises(TranslationError, match="unsupported constant: -5"):
        translator.translate(node)
    # nodes without a lineno produce diagnostics without a location
    assert translator.diag.items[0].location is None


def test_ifexp_translation(prop_scope):
    expr = translate_ok("p if q else p", prop_scope)
    and1 = app_n(Const("And", (level_zero(),)), [Var(0), Var(1)])
    not_c = app_n(Const("Not"), [Var(0)])
    and2 = app_n(Const("And", (level_zero(),)), [not_c, Var(1)])
    expected = app_n(Const("Or", (level_zero(),)), [and1, and2])
    assert expr == expected


# ---------------------------------------------------------------------------
# unsupported expressions
# ---------------------------------------------------------------------------

def test_subscript_rejected(nat_scope):
    expect_error("n[0]", nat_scope, match="unsupported expression")


def test_lambda_expression_rejected(nat_scope):
    expect_error("(lambda a: a)", nat_scope, match="unsupported expression")


# ---------------------------------------------------------------------------
# diagnostics plumbing
# ---------------------------------------------------------------------------

def test_error_diagnostics_carry_source_location(nat_scope):
    src = "(n ==\n zzz)"
    translator, node = translate(src, nat_scope)
    with pytest.raises(TranslationError):
        translator.translate(node)
    location = translator.diag.items[0].location
    assert location is not None
    assert location.file == FILE
    assert location.line == 2


def test_translation_error_exposes_the_diagnostic_bag(nat_scope):
    translator, excinfo = expect_error("zzz", nat_scope)
    assert excinfo.value.diag is translator.diag
    assert excinfo.value.diag.has_errors


def test_translate_reraises_translation_errors_unchanged(nat_scope):
    """A TranslationError raised deep inside a sub-translation (forall
    body) is not re-wrapped."""
    translator, node = translate("forall(Nat(n, Nat), zzz == n)", nat_scope)
    with pytest.raises(TranslationError, match="unknown identifier 'zzz'"):
        translator.translate(node)
