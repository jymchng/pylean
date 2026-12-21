"""Proof certificates: serialise a checked proof and re-validate it.

What it demonstrates
--------------------
* ``make_certificate`` kernel-checks a proof term and records the statement,
  the proof term, the transitive axiom footprint and the kernel version.
* ``check_certificate`` independently re-type-checks the proof against the
  statement and recomputes the footprint; a certificate with a tampered
  axiom list or a foreign kernel version is rejected (fail closed).
* Axioms are explicit declarations, so a theorem that uses one carries it in
  its footprint -- there are no hidden assumptions.

Expected outcome
----------------
The honest certificate is VERIFIED; the two tampered certificates are
REJECTED; exits 0.
"""

import json

from pylean.kernel import (App, AxiomDecl, Const, Lam, Pi, ProofCertificate,
                           TheoremDecl, TypeChecker, Var, check_certificate,
                           level_one, make_certificate)
from pylean.stdlib import build_stdlib
from pylean.tactics import ProofRunner, intro, rfl

env = build_stdlib()
NAT = Const("Nat")


def eq_nat(a, b):
    return App(App(App(Const("Eq", (level_one(),)), NAT), a), b)


# ---------------------------------------------------------------------------
# 1. An honest certificate: forall n : Nat, n = n
# ---------------------------------------------------------------------------
stmt = Pi("n", NAT, eq_nat(Var(0), Var(0)))
proof = ProofRunner(env).run("nat_refl", stmt, lambda: (intro("n"), rfl()))

cert = make_certificate(env, "nat_refl", stmt, proof)
print("certificate fields:", sorted(cert.to_dict()))
print("axiom footprint:   ", cert.axioms)
print("kernel version:    ", cert.kernel_version)
print("serialised:        ", json.dumps(cert.to_dict(), indent=None)[:110], "...")
print(check_certificate(env, cert))
print()

# ---------------------------------------------------------------------------
# 2. A certificate for a theorem that really uses an axiom
# ---------------------------------------------------------------------------
axiom_decl = AxiomDecl("mystery", (), Pi("x", NAT, NAT),
                      "an explicit, unproved assumption")
TypeChecker(env).check_declaration(axiom_decl)
env.add(axiom_decl)

thm_stmt = Pi("x", NAT, NAT)
thm_proof = Lam("x", NAT, App(Const("mystery"), Var(0)))
thm_decl = TheoremDecl("uses_mystery", (), thm_stmt, thm_proof)
TypeChecker(env).check_declaration(thm_decl)
env.add(thm_decl)

cert_ax = make_certificate(env, "uses_mystery", thm_stmt, thm_proof)
print("uses_mystery axioms:", cert_ax.axioms)
print(check_certificate(env, cert_ax))
print()

# ---------------------------------------------------------------------------
# 3. Tampering is rejected
# ---------------------------------------------------------------------------
tampered = ProofCertificate(name=cert.name, statement=cert.statement,
                            proof_term=cert.proof_term,
                            axioms=["phantom_axiom"])
print(check_certificate(env, tampered))
print()

stale = ProofCertificate(name=cert.name, statement=cert.statement,
                         proof_term=cert.proof_term,
                         kernel_version="pylean-kernel-0")
print(check_certificate(env, stale))

assert check_certificate(env, cert).ok
assert check_certificate(env, cert_ax).ok
assert not check_certificate(env, tampered).ok
assert not check_certificate(env, stale).ok
print("all certificate examples checked by the kernel")
