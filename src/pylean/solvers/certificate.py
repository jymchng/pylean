"""Certificate handling for solver results.

Per the trust policy, a solver answer is only usable when it is
reconstructed as a proof in PyLean's logic.  This module defines the
certificate interface and the (currently always-failing) reconstruction
step, so that the *absence* of certificate support is explicit and
auditable rather than silently treating solver output as fact.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Optional

from pylean.kernel import Environment, Expr, TypeChecker, KernelError


@dataclass
class SolverCertificate:
    """A solver-produced artifact (model, proof object, trace...)."""

    backend: str
    kind: str            # "unsat-core" | "model" | "proof-object" | ...
    payload: str
    proposition: Optional[Expr] = None


@dataclass
class ReconstructionResult:
    ok: bool
    proof_term: Optional[Expr] = None
    message: str = ""


def reconstruct(env: Environment, cert: SolverCertificate,
                statement: Expr) -> ReconstructionResult:
    """Attempt to rebuild a kernel proof from a solver certificate.

    **Not implemented for any backend** -- by design the function fails
    closed and the caller must report the solver result as an unverified
    result, not a theorem.
    """
    return ReconstructionResult(
        ok=False,
        message="certificate reconstruction is not available for backend "
                "'%s' (kind %s); the solver result remains an unverified "
                "result, not a theorem" % (cert.backend, cert.kind))


def validate_reconstructed(env: Environment, statement: Expr,
                           proof: Expr) -> bool:
    """Independent kernel validation of a reconstructed proof."""
    try:
        TypeChecker(env).check_proof(proof, statement)
        return True
    except KernelError:
        return False
