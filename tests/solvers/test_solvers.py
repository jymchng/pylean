"""Tests for the optional solver backend registry (``pylean.solvers``).

The module must degrade gracefully when z3/sympy are missing: every
backend returns ``None`` and the registry keeps working.  The optional
dependencies are simulated here by putting ``None`` into ``sys.modules``
(monkeypatched, so it is restored after each test) and by installing a
fake ``z3`` module for the answer-mapping branches.
"""

import importlib.util
import sys
import types

import pytest

import pylean.solvers as solvers
from pylean.solvers import (
    _parse_asserts,
    _split_top,
    _sympy_backend,
    _to_sympy,
    _z3_backend,
    available_backends,
    query,
    register_backend,
    reset_backends,
    try_all,
)

HAS_SYMPY = importlib.util.find_spec("sympy") is not None


# ---------------------------------------------------------------------------
# helpers / fixtures
# ---------------------------------------------------------------------------

def _fake_backend(answer):
    """A backend function returning a canned answer and recording calls."""
    calls = []

    def fn(script):
        calls.append(script)
        return answer

    fn.calls = calls
    return fn


@pytest.fixture()
def clean_backends(monkeypatch):
    """Isolate the backend registry for the duration of one test.

    The module-level dict is replaced with an empty copy, so any
    registration performed by the test is private; the original dict
    (with the built-in registrations) is restored afterwards.
    """
    monkeypatch.setattr(solvers, "_BACKENDS", dict(solvers._BACKENDS))
    solvers._BACKENDS.clear()
    return solvers._BACKENDS


class _FakeSolver:
    """Minimal stand-in for ``z3.Solver`` with a canned check result."""

    def __init__(self, result, fail_from_string=False):
        self._result = result
        self._fail_from_string = fail_from_string
        self.script = None

    def from_string(self, script):
        if self._fail_from_string:
            raise ValueError("cannot parse script")
        self.script = script

    def check(self):
        return self._result


def _install_fake_z3(monkeypatch, result, fail_from_string=False):
    """Register a fake ``z3`` module whose Solver always gives *result*."""
    mod = types.ModuleType("z3")
    mod.sat = "sat-result"
    mod.unsat = "unsat-result"
    mod.unknown = "unknown-result"
    mod.Solver = lambda: _FakeSolver(result, fail_from_string)
    monkeypatch.setitem(sys.modules, "z3", mod)


# ---------------------------------------------------------------------------
# registry: register_backend / available_backends / query / try_all / reset
# ---------------------------------------------------------------------------

def test_builtin_backends_registered_at_import():
    """Importing the module registers the two optional built-ins."""
    names = available_backends()
    assert "sympy" in names
    assert "z3" in names
    assert names == sorted(names)


def test_register_and_available_backends(clean_backends):
    register_backend("alpha", _fake_backend("sat"))
    register_backend("beta", _fake_backend(None))
    assert available_backends() == ["alpha", "beta"]


def test_duplicate_registration_raises(clean_backends):
    register_backend("dup", _fake_backend("sat"))
    with pytest.raises(ValueError, match="duplicate solver backend"):
        register_backend("dup", _fake_backend("unsat"))


def test_query_dispatches_to_backend(clean_backends):
    fn = _fake_backend("unsat")
    register_backend("fake", fn)
    assert query("fake", "(check-sat)") == "unsat"
    assert fn.calls == ["(check-sat)"]


def test_query_unknown_backend_raises(clean_backends):
    with pytest.raises(KeyError, match="unknown solver backend"):
        query("no_such_backend", "(check-sat)")


def test_try_all_runs_every_registered_backend(clean_backends):
    a = _fake_backend("sat")
    b = _fake_backend(None)
    register_backend("alpha", a)
    register_backend("beta", b)
    script = "(assert (= x 1)) (check-sat)"
    assert try_all(script) == {"alpha": "sat", "beta": None}
    assert a.calls == [script]
    assert b.calls == [script]


def test_try_all_over_empty_registry(clean_backends):
    assert try_all("(check-sat)") == {}


def test_reset_backends_empties_registry(clean_backends):
    register_backend("alpha", _fake_backend("sat"))
    reset_backends()
    assert available_backends() == []
    assert try_all("(check-sat)") == {}
    # registering again works after a reset
    register_backend("alpha", _fake_backend("sat"))
    assert available_backends() == ["alpha"]


def test_builtins_answer_or_degrade():
    """The registered built-ins either answer or degrade to ``None``."""
    results = try_all("(check-sat)")
    for name in ("sympy", "z3"):
        assert name in results
        assert results[name] in ("sat", "unsat", "unknown", None)


# ---------------------------------------------------------------------------
# _parse_asserts
# ---------------------------------------------------------------------------

def test_parse_asserts_two_assertions():
    script = "(check-sat) (assert (> x 3)) (assert (< x 10))"
    assert _parse_asserts(script) == ["(> x 3)", "(< x 10)"]


def test_parse_asserts_nested_parens():
    script = "(assert (and (< x 10) (> x 3))) (check-sat)"
    assert _parse_asserts(script) == ["(and (< x 10) (> x 3))"]


def test_parse_asserts_no_assertions():
    assert _parse_asserts("(check-sat)") == []
    assert _parse_asserts("") == []


def test_parse_asserts_unterminated_is_ignored():
    """A missing closing paren simply yields no assertion (fail closed)."""
    assert _parse_asserts("(assert (> x 3)") == []


def test_parse_asserts_strips_surrounding_whitespace():
    script = "(assert    (= x 3)    )"
    assert _parse_asserts(script) == ["(= x 3)"]


# ---------------------------------------------------------------------------
# _split_top
# ---------------------------------------------------------------------------

def test_split_top_atoms():
    """``_split_top`` operates on the *inner* text of a parenthesised
    expression and splits at top-level spaces only."""
    assert _split_top("> x 3") == [">", "x", "3"]


def test_split_top_keeps_nested_groups():
    assert _split_top("and (< x 10) (> x 3)") == \
        ["and", "(< x 10)", "(> x 3)"]


def test_split_top_deeply_nested():
    assert _split_top("+ (* x 2) (- y 1)") == \
        ["+", "(* x 2)", "(- y 1)"]


def test_split_top_single_and_empty():
    assert _split_top("x") == ["x"]
    assert _split_top("") == []


def test_split_top_collapses_runs_of_spaces():
    assert _split_top("=  x   3") == ["=", "x", "3"]


# ---------------------------------------------------------------------------
# _to_sympy
# ---------------------------------------------------------------------------

def test_to_sympy_integers():
    import sympy

    assert _to_sympy("42", {}, sympy) == sympy.Integer(42)
    assert _to_sympy("-7", {}, sympy) == sympy.Integer(-7)


def test_to_sympy_symbols_are_cached_and_integer():
    import sympy

    symbols = {}
    s1 = _to_sympy("x", symbols, sympy)
    s2 = _to_sympy("x", symbols, sympy)
    assert s1 is s2
    assert symbols["x"] is s1
    assert isinstance(s1, sympy.Symbol)
    assert s1.is_integer is True


def test_to_sympy_arithmetic_operators():
    import sympy

    x = sympy.Symbol("x", integer=True)
    y = sympy.Symbol("y", integer=True)
    symbols = {"x": x, "y": y}
    assert _to_sympy("(+ x 1)", symbols, sympy) == x + 1
    assert _to_sympy("(- x 1)", symbols, sympy) == x - 1
    assert _to_sympy("(* x y)", symbols, sympy) == x * y
    assert _to_sympy("(+ (* 2 x) (* 3 y))", symbols, sympy) == 2 * x + 3 * y


def test_to_sympy_comparisons():
    import sympy

    x = sympy.Symbol("x", integer=True)
    symbols = {"x": x}
    assert _to_sympy("(= x 0)", symbols, sympy) == sympy.Eq(x, 0)
    assert _to_sympy("(< x 0)", symbols, sympy) == sympy.Lt(x, 0)
    assert _to_sympy("(<= x 0)", symbols, sympy) == sympy.Le(x, 0)
    assert _to_sympy("(> x 0)", symbols, sympy) == sympy.Gt(x, 0)
    assert _to_sympy("(>= x 0)", symbols, sympy) == sympy.Ge(x, 0)


def test_to_sympy_logical_operators():
    import sympy

    x = sympy.Symbol("x", integer=True)
    symbols = {"x": x}
    assert _to_sympy("(and (< x 3) (> x 0))", symbols, sympy) == \
        sympy.And(sympy.Lt(x, 3), sympy.Gt(x, 0))
    assert _to_sympy("(or (= x 0) (= x 1))", symbols, sympy) == \
        sympy.Or(sympy.Eq(x, 0), sympy.Eq(x, 1))
    assert _to_sympy("(not (= x 0))", symbols, sympy) == \
        sympy.Not(sympy.Eq(x, 0))


def test_to_sympy_unsupported_operator_raises():
    import sympy

    with pytest.raises(ValueError, match="unsupported SMT operator"):
        _to_sympy("(foo x 1)", {}, sympy)


# ---------------------------------------------------------------------------
# _z3_backend (z3 is absent in this environment; a fake module is used to
# exercise the answer-mapping branches)
# ---------------------------------------------------------------------------

def test_z3_backend_returns_none_when_import_fails(monkeypatch):
    monkeypatch.setitem(sys.modules, "z3", None)
    assert _z3_backend("(check-sat)") is None


def test_z3_backend_sat(monkeypatch):
    _install_fake_z3(monkeypatch, "sat-result")
    assert _z3_backend("(assert (= x 1)) (check-sat)") == "sat"


def test_z3_backend_unsat(monkeypatch):
    _install_fake_z3(monkeypatch, "unsat-result")
    assert _z3_backend("(assert (= x 1)) (check-sat)") == "unsat"


def test_z3_backend_unknown(monkeypatch):
    _install_fake_z3(monkeypatch, "unknown-result")
    assert _z3_backend("(check-sat)") == "unknown"


def test_z3_backend_parse_failure_degrades_to_none(monkeypatch):
    _install_fake_z3(monkeypatch, "sat-result", fail_from_string=True)
    assert _z3_backend("not smt-lib at all") is None


# ---------------------------------------------------------------------------
# _sympy_backend
# ---------------------------------------------------------------------------

def test_sympy_backend_returns_none_when_import_fails(monkeypatch):
    monkeypatch.setitem(sys.modules, "sympy", None)
    assert _sympy_backend("(assert (= x 1)) (check-sat)") is None


@pytest.mark.skipif(not HAS_SYMPY, reason="sympy not installed")
def test_sympy_backend_trivial_script_is_sat():
    assert _sympy_backend("(check-sat)") == "sat"


@pytest.mark.skipif(not HAS_SYMPY, reason="sympy not installed")
def test_sympy_backend_single_equality_is_sat():
    assert _sympy_backend("(assert (= x 3)) (check-sat)") == "sat"


@pytest.mark.skipif(not HAS_SYMPY, reason="sympy not installed")
def test_sympy_backend_two_variables_is_sat():
    script = "(assert (= (+ x y) 5)) (check-sat)"
    assert _sympy_backend(script) == "sat"


@pytest.mark.skipif(not HAS_SYMPY, reason="sympy not installed")
def test_sympy_backend_contradictory_equalities_are_unsat():
    script = "(assert (= (+ x 1) (* x 1))) (check-sat)"
    assert _sympy_backend(script) == "unsat"


@pytest.mark.skipif(not HAS_SYMPY, reason="sympy not installed")
def test_sympy_backend_two_asserts_combined():
    script = "(assert (= x 3)) (assert (= x (+ x 1))) (check-sat)"
    assert _sympy_backend(script) == "unsat"


@pytest.mark.skipif(not HAS_SYMPY, reason="sympy not installed")
def test_sympy_backend_unsupported_operator_degrades_to_none():
    assert _sympy_backend("(assert (foo x 1)) (check-sat)") is None


def test_sympy_backend_malformed_script_degrades_to_none(monkeypatch):
    """Even with sympy absent the backend answers ``None``, never raises."""
    monkeypatch.setitem(sys.modules, "sympy", None)
    assert _sympy_backend("complete garbage") is None
