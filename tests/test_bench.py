"""Tests for the benchmark harness in ``scripts/bench.py``.

Only the harness logic is pinned: the generated proof really type-checks
and the ceiling decision (the part CI gates on) behaves.
"""

import importlib.util
import pathlib

import pytest

from pylean.kernel import Const, TypeChecker
from pylean.stdlib import build_stdlib

ROOT = pathlib.Path(__file__).resolve().parents[1]


def _load():
    spec = importlib.util.spec_from_file_location(
        "pylean_bench", ROOT / "scripts" / "bench.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


bench = _load()


@pytest.mark.parametrize("size", [0, 1, 5])
def test_generated_proof_typechecks(size):
    env = build_stdlib()
    proof = bench.generate_proof(size)
    prop = bench._eq_nat(Const("Nat.zero"), Const("Nat.zero"))
    TypeChecker(env).check_proof(proof, prop)


def test_generated_proof_rejects_negative_size():
    with pytest.raises(ValueError):
        bench.generate_proof(-1)


def test_stdlib_proofs_are_the_library_theorems():
    env = build_stdlib()
    names = [d.name for d in bench.stdlib_proofs(env)]
    assert "eq_trans" in names
    assert names == sorted(names)


@pytest.mark.parametrize("median, ceiling, expected", [
    (10.0, None, False),
    (10.0, 9.0, True),
    (10.0, 10.0, False),
    (10.0, 20.0, False),
])
def test_exceeded(median, ceiling, expected):
    assert bench.exceeded(median, ceiling) is expected


def test_main_exits_nonzero_when_ceiling_is_exceeded(monkeypatch):
    stats = {"median_ms": 10.0, "min_ms": 9.0, "max_ms": 11.0, "iters": 1}
    monkeypatch.setattr(bench, "run", lambda *a, **k: dict(stats))
    assert bench.main(["--ceiling-ms", "5", "--json"]) == 1


def test_main_exits_zero_without_a_ceiling(monkeypatch):
    stats = {"median_ms": 10.0, "min_ms": 9.0, "max_ms": 11.0, "iters": 1}
    monkeypatch.setattr(bench, "run", lambda *a, **k: dict(stats))
    assert bench.main([]) == 0
