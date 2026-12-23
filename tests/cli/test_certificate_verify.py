"""Tests for ``pylean certificate-verify`` (pylean.cli.main).

A certificate document is produced by the API (``make_certificate`` then
``ProofCertificate.to_dict``), written to a JSON file, and fed back to the
command.  The valid one must verify; any tampering -- the proof term, the
recorded axiom footprint, the kernel version -- or a malformed document
must be rejected with exit status 1.
"""
import json

import pytest

from pylean.cli.main import main
from pylean.cli.certificate import parse_term
from pylean.kernel import (
    App,
    Const,
    DeclarationKind,
    Lam,
    Pi,
    Var,
    level_one,
    make_certificate,
)
from pylean.stdlib import build_stdlib
from pylean.version import KERNEL_VERSION


def _statement():
    Nat = Const("Nat")
    return Pi("n", Nat,
              App(App(App(Const("Eq", (level_one(),)), Nat), Var(0)), Var(0)))


def _proof():
    Nat = Const("Nat")
    return Lam("n", Nat,
               App(App(Const("Eq.refl", (level_one(),)), Nat), Var(0)))


@pytest.fixture()
def certificate(tmp_path):
    """The API's own document for ``forall n : Nat, n = n``."""
    cert = make_certificate(build_stdlib(), "my_refl", _statement(), _proof())
    path = tmp_path / "certificate.json"
    path.write_text(json.dumps(cert.to_dict()), encoding="utf-8")
    return path


def _tampered(certificate, tmp_path, **changes):
    doc = json.loads(certificate.read_text(encoding="utf-8"))
    doc.update(changes)
    path = tmp_path / "tampered.json"
    path.write_text(json.dumps(doc), encoding="utf-8")
    return path


def test_certificate_verify_accepts_a_valid_certificate(certificate, capsys):
    """A document straight from the API is independently re-validated."""
    assert main(["certificate-verify", str(certificate)]) == 0
    captured = capsys.readouterr()
    assert "certificate: my_refl" in captured.out
    assert "axioms: none" in captured.out
    assert "kernel version: " + KERNEL_VERSION in captured.out
    assert "result: VERIFIED" in captured.out
    assert captured.err == ""


def test_certificate_verify_rejects_a_changed_term(certificate, tmp_path,
                                                   capsys):
    """A proof term that no longer proves the statement is rejected."""
    path = _tampered(certificate, tmp_path, proof_term="Nat.zero")
    assert main(["certificate-verify", str(path)]) == 1
    out = capsys.readouterr().out
    assert "result: REJECTED" in out
    assert "kernel rejected the proof term" in out


def test_certificate_verify_rejects_a_free_variable(certificate, tmp_path,
                                                    capsys):
    """A term with a de Bruijn index past the context is a kernel rejection,
    reported like any other - not a traceback."""
    path = _tampered(certificate, tmp_path, proof_term="#0")
    assert main(["certificate-verify", str(path)]) == 1
    captured = capsys.readouterr()
    assert "result: REJECTED" in captured.out
    assert "kernel rejected the proof term: " \
           "free variable Var(0) outside the local context (0 entries)" \
           in captured.out
    assert "Traceback" not in captured.out + captured.err


def test_certificate_verify_rejects_a_changed_footprint(certificate, tmp_path,
                                                         capsys):
    """A recorded axiom the kernel does not compute is rejected."""
    path = _tampered(certificate, tmp_path, axioms=["phantom_axiom"])
    assert main(["certificate-verify", str(path)]) == 1
    out = capsys.readouterr().out
    assert "result: REJECTED" in out
    assert "axiom footprint mismatch" in out


def test_certificate_verify_rejects_a_changed_kernel_version(certificate,
                                                              tmp_path,
                                                              capsys):
    """A certificate from another kernel version is not trusted."""
    path = _tampered(certificate, tmp_path,
                     kernel_version="pylean-kernel-999")
    assert main(["certificate-verify", str(path)]) == 1
    out = capsys.readouterr().out
    assert "result: REJECTED" in out
    assert "kernel version mismatch" in out


def test_certificate_verify_rejects_malformed_documents(tmp_path, capsys):
    """Broken JSON and a document missing its terms are clear errors."""
    broken = tmp_path / "broken.json"
    broken.write_text("{ not json", encoding="utf-8")
    assert main(["certificate-verify", str(broken)]) == 1
    err = capsys.readouterr().err
    assert err.startswith("CERTIFICATE ERROR:")
    assert "not valid JSON" in err

    incomplete = tmp_path / "incomplete.json"
    incomplete.write_text(
        json.dumps({"schema": "pylean-certificate-1", "name": "x"}),
        encoding="utf-8")
    assert main(["certificate-verify", str(incomplete)]) == 1
    err = capsys.readouterr().err
    assert "no 'statement' field" in err


def test_certificate_verify_rejects_a_missing_schema(certificate, tmp_path,
                                                     capsys):
    """A document without a schema field is rejected by name."""
    doc = json.loads(certificate.read_text(encoding="utf-8"))
    del doc["schema"]
    path = tmp_path / "no_schema.json"
    path.write_text(json.dumps(doc), encoding="utf-8")
    assert main(["certificate-verify", str(path)]) == 1
    err = capsys.readouterr().err
    assert err.startswith("CERTIFICATE ERROR:")
    assert "no 'schema' field" in err


def test_certificate_verify_rejects_an_unknown_schema(certificate, tmp_path,
                                                      capsys):
    """A document from another format is rejected by name, not misread."""
    path = _tampered(certificate, tmp_path, schema="pylean-certificate-999")
    assert main(["certificate-verify", str(path)]) == 1
    err = capsys.readouterr().err
    assert err.startswith("CERTIFICATE ERROR:")
    assert "unknown certificate schema" in err
    assert "pylean-certificate-999" in err


def test_certificate_verify_json_is_one_object(certificate, capsys):
    """--json prints exactly one object with the documented fields."""
    assert main(["certificate-verify", str(certificate), "--json"]) == 0
    captured = capsys.readouterr()
    assert captured.err == ""
    payload = json.loads(captured.out)
    assert payload == {
        "file": str(certificate),
        "ok": True,
        "name": "my_refl",
        "axioms": [],
        "kernel_version": KERNEL_VERSION,
        "error": None,
    }


def test_certificate_verify_json_rejection(certificate, tmp_path, capsys):
    """A rejected certificate is ok=false in JSON, with the reason."""
    path = _tampered(certificate, tmp_path, axioms=["phantom_axiom"])
    assert main(["certificate-verify", str(path), "--json"]) == 1
    payload = json.loads(capsys.readouterr().out)
    assert payload["ok"] is False
    assert payload["name"] == "my_refl"
    assert payload["axioms"] == ["phantom_axiom"]
    assert "axiom footprint mismatch" in payload["error"]


# ---------------------------------------------------------------------------
# --statement NAME: the certificate must be about that declaration
# ---------------------------------------------------------------------------


def _declaration_certificate(tmp_path, name):
    """A certificate for a stdlib declaration's own statement and proof."""
    env = build_stdlib()
    decl = env.get(name)
    cert = make_certificate(env, name, decl.type, decl.value)
    path = tmp_path / (name + ".json")
    path.write_text(json.dumps(cert.to_dict()), encoding="utf-8")
    return path


def test_certificate_verify_statement_matches_the_declaration(tmp_path,
                                                              capsys):
    """--statement NAME accepts a certificate that proves NAME's statement."""
    path = _declaration_certificate(tmp_path, "add_zero")
    assert main(["certificate-verify", str(path),
                 "--statement", "add_zero"]) == 0
    captured = capsys.readouterr()
    assert "certificate: add_zero" in captured.out
    assert "result: VERIFIED" in captured.out
    assert captured.err == ""


def test_certificate_verify_statement_mismatch_is_rejected(certificate,
                                                           capsys):
    """The my_refl certificate is not the declaration of add_zero."""
    assert main(["certificate-verify", str(certificate),
                 "--statement", "add_zero"]) == 1
    captured = capsys.readouterr()
    assert captured.err.startswith("CERTIFICATE ERROR: statement mismatch:")
    assert "add_zero" in captured.err
    assert "result: VERIFIED" not in captured.out


def test_certificate_verify_statement_mismatch_json(certificate, capsys):
    """The mismatch is a rejection in the JSON payload too."""
    assert main(["certificate-verify", str(certificate),
                 "--statement", "add_zero", "--json"]) == 1
    payload = json.loads(capsys.readouterr().out)
    assert payload["ok"] is False
    assert payload["name"] == "my_refl"
    assert "statement mismatch" in payload["error"]


def test_certificate_verify_statement_unknown_name(certificate, capsys):
    """A NAME the standard library does not declare is an error of its own."""
    assert main(["certificate-verify", str(certificate),
                 "--statement", "no_such_decl_xyz"]) == 1
    err = capsys.readouterr().err
    assert err.startswith("CERTIFICATE ERROR:")
    assert "unknown declaration: no_such_decl_xyz" in err


# ---------------------------------------------------------------------------
# --emit NAME: the producing half
# ---------------------------------------------------------------------------


def test_emit_prints_the_certificate_document(capsys):
    """--emit writes the same schema the verifier reads, and exits 0."""
    from pylean.cli.certificate import load_certificate
    from pylean.kernel.certificates import CERTIFICATE_SCHEMA

    assert main(["certificate-verify", "--emit", "add_zero"]) == 0
    captured = capsys.readouterr()
    assert captured.err == ""
    doc = json.loads(captured.out)
    assert doc["schema"] == CERTIFICATE_SCHEMA
    assert doc["name"] == "add_zero"
    assert doc["kernel_version"] == KERNEL_VERSION
    # The loader the verifier uses accepts the document unchanged.
    cert = load_certificate(captured.out)
    assert cert.name == "add_zero"


def test_emit_round_trips_through_the_verifier(tmp_path, capsys):
    """--emit X > c.json, then certificate-verify c.json [--statement X]."""
    assert main(["certificate-verify", "--emit", "add_zero"]) == 0
    document = capsys.readouterr().out
    path = tmp_path / "emitted.json"
    path.write_text(document, encoding="utf-8")

    assert main(["certificate-verify", str(path)]) == 0
    out = capsys.readouterr().out
    assert "certificate: add_zero" in out
    assert "result: VERIFIED" in out

    # The statement the document records is the declaration's own type, and
    # --statement is the flag that says so out loud.
    assert main(["certificate-verify", str(path), "--statement",
                 "add_zero"]) == 0


def test_emit_unknown_name_is_an_error(capsys):
    assert main(["certificate-verify", "--emit", "no_such_decl_xyz"]) == 1
    err = capsys.readouterr().err
    assert err.startswith("CERTIFICATE ERROR:")
    assert "unknown declaration: no_such_decl_xyz" in err


def test_certificate_verify_without_statement_is_unchanged(certificate,
                                                           capsys):
    """No flag: the statement is not compared with anything (the default)."""
    assert main(["certificate-verify", str(certificate)]) == 0
    out = capsys.readouterr().out
    assert "result: VERIFIED" in out


def test_emit_a_declaration_without_a_proof_term(capsys):
    """An inductive has a type but no value: there is no proof to certify."""
    assert main(["certificate-verify", "--emit", "Nat"]) == 1
    err = capsys.readouterr().err
    assert "has no proof term to certify" in err


def test_emit_together_with_a_file_is_a_usage_error(certificate):
    """FILE and --emit are exclusive: argparse rejects the pair with exit 2."""
    with pytest.raises(SystemExit) as exc:
        main(["certificate-verify", str(certificate), "--emit", "add_zero"])
    assert exc.value.code == 2


def test_certificate_verify_needs_a_file_or_emit():
    with pytest.raises(SystemExit) as exc:
        main(["certificate-verify"])
    assert exc.value.code == 2


def test_terms_round_trip_through_the_text_rendering():
    """Every stdlib statement and proof survives to_string -> parse_term.

    The document only carries text, so the reader must reproduce exactly
    the rendering it was given for every node shape the library uses.
    """
    env = build_stdlib()
    for decl in env.of_kind(DeclarationKind.THEOREM):
        for term in (decl.type, decl.value):
            text = term.to_string()
            assert parse_term(text).to_string() == text, decl.name


# ---------------------------------------------------------------------------
# several documents, or a directory
# ---------------------------------------------------------------------------

def _copy(path, tmp_path, name):
    import shutil
    out = tmp_path / name
    shutil.copy(path, out)
    return str(out)


def test_several_certificates_are_each_verified(certificate, tmp_path, capsys):
    """Two documents, one per path: both verified, exit 0, one summary."""
    second = _copy(certificate, tmp_path, "second.json")
    assert main(["certificate-verify", str(certificate), second]) == 0
    captured = capsys.readouterr()
    assert captured.out.count("result: VERIFIED") == 2
    assert captured.out.count("== ") == 2
    assert "SUMMARY: 2 certificate(s): 2 verified, 0 rejected" in captured.err


def test_a_directory_is_expanded_recursively_and_sorted(certificate, tmp_path,
                                                       capsys):
    """A directory argument becomes its sorted, recursive *.json documents."""
    sub = tmp_path / "certs" / "sub"
    sub.mkdir(parents=True)
    import shutil
    shutil.copy(certificate, sub / "b.json")
    shutil.copy(certificate, tmp_path / "certs" / "a.json")
    assert main(["certificate-verify", str(tmp_path / "certs")]) == 0
    out = capsys.readouterr().out
    assert out.index("a.json") < out.index("b.json")
    assert out.count("result: VERIFIED") == 2


def test_a_rejected_document_does_not_stop_the_others(certificate, tmp_path,
                                                      capsys):
    """Every document is attempted, and any rejection fails the run."""
    good = _copy(certificate, tmp_path, "good.json")
    bad = _tampered(certificate, tmp_path, proof_term="Nat.zero")
    assert main(["certificate-verify", str(bad), good]) == 1
    captured = capsys.readouterr()
    assert "result: REJECTED" in captured.out
    assert "result: VERIFIED" in captured.out
    assert "SUMMARY: 2 certificate(s): 1 verified, 1 rejected" in captured.err


def test_several_certificates_json_emits_one_document_each(certificate,
                                                          tmp_path, capsys):
    """--json stays one document per certificate on stdout."""
    import json
    second = _copy(certificate, tmp_path, "second.json")
    assert main(["certificate-verify", str(certificate), second,
                 "--json"]) == 0
    captured = capsys.readouterr()
    decoder = json.JSONDecoder()
    docs, i = [], 0
    while i < len(captured.out):
        while i < len(captured.out) and captured.out[i].isspace():
            i += 1
        if i >= len(captured.out):
            break
        doc, i = decoder.raw_decode(captured.out, i)
        docs.append(doc)
    assert len(docs) == 2
    assert all(d["ok"] for d in docs)
    assert "SUMMARY: 2 certificate(s): 2 verified, 0 rejected" in captured.err


def test_emit_with_several_files_is_a_usage_error(certificate, tmp_path):
    """--emit writes one document, so it takes no certificate files."""
    second = _copy(certificate, tmp_path, "second.json")
    with pytest.raises(SystemExit) as exc:
        main(["certificate-verify", str(certificate), second,
              "--emit", "add_zero"])
    assert exc.value.code == 2


def test_a_single_certificate_prints_no_summary(certificate, capsys):
    """One document keeps the output it had before the summary existed."""
    assert main(["certificate-verify", str(certificate)]) == 0
    captured = capsys.readouterr()
    assert "SUMMARY:" not in captured.err
    assert "== " not in captured.out
