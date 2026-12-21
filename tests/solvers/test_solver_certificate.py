"""Tests for solver certificate handling (``pylean.solvers.certificate``).

Per the trust policy, a solver answer may only enter the environment
after being *reconstructed* as a kernel proof.  The reconstruction step
is intentionally not implemented for any backend: it must fail closed.
These tests pin that behaviour and the independent kernel validation
helper :func:`validate_reconstructed`.
"""

import pytest

from pylean.kernel import App, Const, Lam, Pi, Var, level_one
from pylean.solvers.certificate import (
    ReconstructionResult,
    SolverCertificate,
    reconstruct,
    validate_reconstructed,
)

Nat = Const("Nat")
U1 = (level_one(),)


def forall_nat_eq_self():
    """``forall n : Nat, n = n`` as a kernel proposition."""
    return Pi("n", Nat,
              App(App(App(Const("Eq", U1), Nat), Var(0)), Var(0)))


def nat_eq_refl_proof():
    """``fun n => Eq.refl Nat n`` proves ``forall n : Nat, n = n``."""
    return Lam("n", Nat, App(App(Const("Eq.refl", U1), Nat), Var(0)))


@pytest.fixture()
def stdlib_env():
    from pylean.stdlib import build_stdlib
    return build_stdlib()


# ---------------------------------------------------------------------------
# dataclasses
# ---------------------------------------------------------------------------

def test_solver_certificate_fields():
    cert = SolverCertificate(backend="z3", kind="unsat-core",
                             payload="core-bytes")
    assert cert.backend == "z3"
    assert cert.kind == "unsat-core"
    assert cert.payload == "core-bytes"
    assert cert.proposition is None


def test_solver_certificate_with_proposition(stdlib_env):
    prop = forall_nat_eq_self()
    cert = SolverCertificate(backend="sympy", kind="model", payload="{}",
                             proposition=prop)
    assert cert.proposition is prop


def test_reconstruction_result_defaults():
    res = ReconstructionResult(ok=False)
    assert res.ok is False
    assert res.proof_term is None
    assert res.message == ""


# ---------------------------------------------------------------------------
# reconstruct: always fails closed
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("backend,kind", [
    ("z3", "unsat-core"),
    ("z3", "model"),
    ("sympy", "proof-object"),
    ("unknown-backend", "trace"),
])
def test_reconstruct_never_produces_a_proof(stdlib_env, backend, kind):
    cert = SolverCertificate(backend=backend, kind=kind, payload="whatever",
                             proposition=forall_nat_eq_self())
    result = reconstruct(stdlib_env, cert, forall_nat_eq_self())
    assert isinstance(result, ReconstructionResult)
    assert result.ok is False
    assert result.proof_term is None


def test_reconstruct_message_names_backend_and_kind(stdlib_env):
    cert = SolverCertificate(backend="z3", kind="model", payload="m")
    result = reconstruct(stdlib_env, cert, forall_nat_eq_self())
    assert "z3" in result.message
    assert "model" in result.message
    assert "not a theorem" in result.message


def test_reconstruct_ignores_payload_content(stdlib_env):
    """No payload, however promising, is ever turned into a proof term."""
    cert = SolverCertificate(backend="z3", kind="proof-object",
                             payload="Lam(n, Eq.refl ...)")
    result = reconstruct(stdlib_env, cert, forall_nat_eq_self())
    assert result.ok is False
    assert result.proof_term is None


# ---------------------------------------------------------------------------
# validate_reconstructed: independent kernel checking
# ---------------------------------------------------------------------------

def test_validate_accepts_a_real_proof(stdlib_env):
    assert validate_reconstructed(stdlib_env, forall_nat_eq_self(),
                                  nat_eq_refl_proof()) is True


def test_validate_accepts_trivial_true_intro(stdlib_env):
    assert validate_reconstructed(stdlib_env, Const("True"),
                                  Const("True.intro")) is True


def test_validate_rejects_a_wrong_proof(stdlib_env):
    """``Eq.refl (succ n)`` does not prove ``n = n``."""
    bad = Lam("n", Nat,
              App(App(Const("Eq.refl", U1), Nat),
                  App(Const("Nat.succ"), Var(0))))
    assert validate_reconstructed(stdlib_env, forall_nat_eq_self(),
                                  bad) is False


def test_validate_rejects_proof_of_a_different_statement(stdlib_env):
    """A proof of ``True`` does not prove ``False``."""
    assert validate_reconstructed(stdlib_env, Const("False"),
                                  Const("True.intro")) is False


def test_validate_rejects_a_non_proof_term(stdlib_env):
    """``Nat.zero`` is a term of type Nat, not a proof of a proposition."""
    assert validate_reconstructed(stdlib_env, forall_nat_eq_self(),
                                  Const("Nat.zero")) is False


def test_validate_rejects_garbage_term(stdlib_env):
    assert validate_reconstructed(stdlib_env, Const("True"),
                                  Const("no_such_constant")) is False


def test_reconstruction_then_validation_round_trip(stdlib_env):
    """The documented workflow: reconstruct (fails) then validate would
    be the gate before admitting anything as a theorem."""
    cert = SolverCertificate(backend="z3", kind="unsat-core", payload="")
    rebuilt = reconstruct(stdlib_env, cert, forall_nat_eq_self())
    assert not rebuilt.ok
    # even if a caller had some proof term lying around, validation is
    # the independent kernel gate
    assert validate_reconstructed(stdlib_env, forall_nat_eq_self(),
                                  nat_eq_refl_proof()) is True
