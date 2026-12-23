"""Proof certificates.

A :class:`ProofCertificate` records a verified theorem together with its
proof term, its axiom footprint and the kernel version that validated it.
Certificates can be re-checked independently by
:func:`check_certificate`; a certificate whose axiom list does not exactly
match the kernel-computed footprint, or whose kernel version differs, is
rejected (fail closed) -- cached results can never bypass verification.

The serialised form carries a schema tag (:data:`CERTIFICATE_SCHEMA`) as
well: the document is read back field by field, so an old or foreign format
is rejected by the loader instead of being misread.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List, Optional, Tuple

from pylean.kernel.environment import Environment, AxiomDecl
from pylean.kernel.expressions import Expr
from pylean.kernel.typecheck import TypeChecker, KernelError
from pylean.version import KERNEL_VERSION

# The schema of the serialised certificate document.  The verifier reads the
# document's fields by name, so a document written by a different format is
# rejected by name instead of being silently misread: the loader compares this
# value before it looks at any field (pylean.cli.certificate).
CERTIFICATE_SCHEMA = "pylean-certificate-1"


@dataclass
class ProofCertificate:
    """A kernel-checked proof, serialisable and independently re-checkable."""

    name: str
    statement: Expr                 # the proposition
    proof_term: Expr                # the full proof term
    axioms: List[str] = field(default_factory=list)
    kernel_version: str = KERNEL_VERSION
    dependencies: List[str] = field(default_factory=list)
    check_steps: int = 0
    check_time_ms: float = 0.0

    def to_dict(self) -> dict:
        return {
            "schema": CERTIFICATE_SCHEMA,
            "name": self.name,
            "statement": self.statement.to_string(),
            "proof_term": self.proof_term.to_string(),
            "axioms": list(self.axioms),
            "kernel_version": self.kernel_version,
            "dependencies": list(self.dependencies),
        }


@dataclass
class CertificateReport:
    """The outcome of an independent certificate check."""

    ok: bool
    name: str
    message: str
    axioms: List[str] = field(default_factory=list)

    def __str__(self) -> str:
        status = "VERIFIED" if self.ok else "REJECTED"
        lines = ["certificate %s: %s" % (self.name, status),
                 "  " + self.message]
        if self.axioms:
            lines.append("  axioms: " + ", ".join(self.axioms))
        return "\n".join(lines)


def _term_footprint(env: Environment,
                    proof_term: Expr) -> Tuple[List[str], List[str]]:
    """Transitive ``(axioms, dependencies)`` of the constants a proof term
    uses, following each constant's type and value into the environment."""
    axioms: List[str] = []
    deps: List[str] = []
    stack: List[str] = list(env.collect_consts(proof_term))
    seen = set()
    while stack:
        cur = stack.pop()
        if cur in seen:
            continue
        seen.add(cur)
        decl = env.find(cur)
        if decl is None:
            continue
        deps.append(cur)
        if isinstance(decl, AxiomDecl):
            axioms.append(cur)
            continue
        stack.extend(env.collect_consts(decl.type))
        value = getattr(decl, "value", None)
        if value is not None:
            stack.extend(env.collect_consts(value))
    return axioms, deps


def make_certificate(env: Environment, name: str, statement: Expr,
                     proof_term: Expr,
                     check_time_ms: float = 0.0) -> ProofCertificate:
    """Kernel-check ``proof_term : statement`` and produce a certificate.

    The axiom footprint and the dependency set are computed from the proof
    term itself, so a certificate can be produced for a theorem that has
    not (yet) been admitted to the environment.

    Raises :class:`KernelError` when the proof does not check.
    """
    checker = TypeChecker(env)
    checker.check_proof(proof_term, statement)
    axioms, deps = _term_footprint(env, proof_term)
    return ProofCertificate(
        name=name,
        statement=statement,
        proof_term=proof_term,
        axioms=sorted(axioms),
        dependencies=sorted(deps),
        check_time_ms=check_time_ms,
    )


def check_certificate(env: Environment, cert: ProofCertificate,
                      ) -> CertificateReport:
    """Independently re-validate a certificate against ``env``.

    Checks, in order:

    1. the recorded kernel version matches the running kernel;
    2. the proof term type-checks against the recorded statement;
    3. the recorded axiom footprint equals the kernel-computed footprint.

    Any mismatch rejects the certificate (fail closed).
    """
    if cert.kernel_version != KERNEL_VERSION:
        return CertificateReport(
            ok=False, name=cert.name,
            message="kernel version mismatch: certificate was produced by %s, "
                    "running kernel is %s; re-validation required"
                    % (cert.kernel_version, KERNEL_VERSION))

    checker = TypeChecker(env)
    try:
        checker.check_proof(cert.proof_term, cert.statement)
    except KernelError as err:
        return CertificateReport(ok=False, name=cert.name,
                                 message="kernel rejected the proof term: "
                                         + err.message)

    if env.has(cert.name):
        actual_axioms = sorted(env.transitive_axioms(cert.name))
    else:
        # the certificate names a theorem that is not (yet) in the
        # environment: compute the footprint from the proof term itself
        axioms, _deps = _term_footprint(env, cert.proof_term)
        actual_axioms = sorted(axioms)
    recorded = sorted(cert.axioms)
    if actual_axioms != recorded:
        return CertificateReport(
            ok=False, name=cert.name,
            message="axiom footprint mismatch: recorded %s, computed %s"
                    % (recorded, actual_axioms),
            axioms=actual_axioms)

    return CertificateReport(ok=True, name=cert.name,
                             message="proof term independently verified by "
                                     "the kernel",
                             axioms=actual_axioms)
