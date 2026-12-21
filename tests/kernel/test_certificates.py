import pytest
from pylean.stdlib import build_stdlib
from pylean.kernel import (
    Const, App, Lam, Var, Pi, level_one, TheoremDecl, make_certificate,
    check_certificate, ProofCertificate, CertificateReport,
)
from pylean.version import KERNEL_VERSION


def _nat_eq_refl_proof():
    Nat = Const("Nat")
    return Lam("n", Nat,
               App(App(Const("Eq.refl", (level_one(),)), Nat), Var(0)))


def _statement():
    Nat = Const("Nat")
    return Pi("n", Nat,
              App(App(App(Const("Eq", (level_one(),)), Nat), Var(0)), Var(0)))


def test_make_and_check_certificate(stdlib_env):
    env = stdlib_env
    cert = make_certificate(env, "my_refl", _statement(),
                            _nat_eq_refl_proof())
    env.add(TheoremDecl("my_refl", (), _statement(), _nat_eq_refl_proof()))
    report = check_certificate(env, cert)
    assert report.ok
    assert "VERIFIED" in str(report)
    assert report.axioms == []


def test_certificate_rejects_bad_proof(stdlib_env):
    Nat = Const("Nat")
    bad = Lam("n", Nat, App(App(Const("Eq.refl", (level_one(),)), Nat),
                            App(Const("Nat.succ"), Var(0))))
    cert = ProofCertificate(name="bad", statement=_statement(),
                            proof_term=bad)
    report = check_certificate(stdlib_env, cert)
    assert not report.ok


def test_certificate_rejects_version_mismatch(stdlib_env):
    cert = ProofCertificate(name="x", statement=_statement(),
                            proof_term=_nat_eq_refl_proof(),
                            kernel_version="pylean-kernel-999")
    report = check_certificate(stdlib_env, cert)
    assert not report.ok
    assert "kernel version mismatch" in report.message


def test_certificate_axiom_footprint_mismatch(stdlib_env):
    cert = ProofCertificate(name="my_refl", statement=_statement(),
                            proof_term=_nat_eq_refl_proof(),
                            axioms=["phantom_axiom"])
    stdlib_env.add(TheoremDecl("my_refl", (), _statement(),
                               _nat_eq_refl_proof()))
    report = check_certificate(stdlib_env, cert)
    assert not report.ok
    assert "footprint mismatch" in report.message


def test_axiom_footprint_visible(stdlib_env):
    env = stdlib_env
    from pylean.kernel import AxiomDecl
    if not env.has("choice_test"):
        Nat = Const("Nat")
        env.add(AxiomDecl("choice_test", (), Pi("x", Nat, Nat),
                          "test axiom"))
    thm = Pi("x", Nat, Nat)
    # the proof must actually USE the axiom for it to appear in the
    # theorem's logical footprint
    lam = Lam("x", Nat, App(Const("choice_test"), Var(0)))
    decl = TheoremDecl("uses_choice", (), thm, lam)
    env.add(decl)
    assert env.transitive_axioms("uses_choice") == ["choice_test"]
