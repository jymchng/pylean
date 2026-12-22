"""Every stdlib theorem's certificate round-trips through JSON and re-validates.

``ProofCertificate.to_dict`` is the serialised form a cached proof travels
in, and ``pylean certificate-verify`` reads it back with
``pylean.cli.certificate.load_certificate`` before ``check_certificate``
re-checks it independently.  Nothing pinned that the two halves agree for the
whole standard library: a rendering ``load_certificate`` could not parse, or
one that parsed into a different term, would only surface when someone
happened to verify that theorem's certificate.

This test walks every ``TheoremDecl`` in ``build_stdlib()``:

1. build its certificate (statement, proof term, transitive axiom footprint),
2. render it with ``to_dict`` and ``json.dumps``, parse the text back,
3. load it with ``load_certificate`` and require ``check_certificate`` to
   accept it with the same axiom footprint.

It also corrupts one document per field class -- the proof term, the axiom
list and the kernel version -- and requires each to be *rejected*, so the
success path above cannot pass because everything is accepted.
"""

import json

from pylean.cli.certificate import CertificateError, load_certificate
from pylean.kernel.certificates import ProofCertificate, check_certificate
from pylean.kernel.environment import TheoremDecl
from pylean.stdlib import build_stdlib
from pylean.version import KERNEL_VERSION

# The stdlib is the corpus; every theorem in it is one round-trip.
_env = None
_theorems = None


def _stdlib():
    global _env, _theorems
    if _env is None:
        _env = build_stdlib()
        _theorems = [n for n in _env.decl_names()
                     if isinstance(_env.find(n), TheoremDecl)]
    return _env, _theorems


def _certificate(env, name):
    decl = env.find(name)
    return ProofCertificate(name=name, statement=decl.type,
                            proof_term=decl.value,
                            axioms=sorted(env.transitive_axioms(name)))


def _roundtrip(cert):
    """to_dict -> JSON text -> parse -> load_certificate."""
    text = json.dumps(cert.to_dict())
    assert isinstance(text, str)
    return load_certificate(text)


def _document(env, name="add_zero"):
    return _certificate(env, name).to_dict()


def test_every_stdlib_theorem_roundtrips():
    env, theorems = _stdlib()
    # A floor, not a remembered count: the sweep must not pass vacuously if the
    # stdlib stops declaring theorems.
    assert len(theorems) >= 20, "only %d theorems in the stdlib" % len(theorems)

    for name in theorems:
        cert = _certificate(env, name)
        back = _roundtrip(cert)
        assert back.name == cert.name
        # The printed form is what the document carries; binder info is not in
        # it (to_string does not render it), so the round-trip is compared as
        # text and the kernel check below is what validates the term.
        assert back.statement.to_string() == cert.statement.to_string(), name
        assert back.proof_term.to_string() == cert.proof_term.to_string(), name
        assert back.kernel_version == cert.kernel_version, name

        report = check_certificate(env, back)
        assert report.ok, "%s: %s" % (name, report.message)
        assert sorted(back.axioms) == sorted(cert.axioms), name
        assert report.axioms == sorted(cert.axioms), name


def test_a_corrupted_proof_term_is_rejected():
    env, _ = _stdlib()
    doc = _document(env)
    # The statement is a well-formed term, so this parses -- and is not a proof
    # of the statement.  The rejection therefore comes from the kernel check,
    # not from the loader.
    doc["proof_term"] = doc["statement"]
    report = check_certificate(env, load_certificate(json.dumps(doc)))
    assert not report.ok
    assert "kernel rejected the proof term" in report.message


def test_a_corrupted_axiom_footprint_is_rejected():
    env, _ = _stdlib()
    doc = _document(env)
    doc["axioms"] = list(doc["axioms"]) + ["phantom_axiom"]
    report = check_certificate(env, load_certificate(json.dumps(doc)))
    assert not report.ok
    assert "axiom footprint mismatch" in report.message


def test_a_corrupted_kernel_version_is_rejected():
    env, _ = _stdlib()
    doc = _document(env)
    doc["kernel_version"] = "pylean-kernel-0.0.0"
    report = check_certificate(env, load_certificate(json.dumps(doc)))
    assert not report.ok
    assert "kernel version mismatch" in report.message
    assert KERNEL_VERSION != "pylean-kernel-0.0.0"


def test_an_unreadable_document_is_an_error_not_a_certificate():
    """A document that is not a certificate raises; it is never half-built."""
    for text in ("not json", "[]", '{"name": "x"}'):
        try:
            load_certificate(text)
        except CertificateError:
            continue
        raise AssertionError("load_certificate accepted %r" % text)
