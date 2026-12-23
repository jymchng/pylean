"""Tests for the PyLean command-line interface (pylean.cli.main).

All commands are driven in-process via ``main(argv)`` and the return code
is asserted.  ``capsys`` captures stdout/stderr and ``tmp_path`` provides
throwaway module files.
"""
import json
import sys

import pytest

from tests.helpers import census

import pylean.cli.main  # noqa: F401  (loads the module; the package attr
# ``pylean.cli.main`` is shadowed by the re-exported ``main`` function)
from pylean.cli.main import (
    build_parser,
    cmd_check,
    cmd_inspect,
    cmd_inspect_axioms,
    cmd_interactive,
    cmd_normalize,
    cmd_prove,
    cmd_report,
    cmd_search,
    cmd_verify_program,
    cmd_version,
    main,
)
from pylean.version import __version__

GOOD_MODULE = '''\
from __future__ import annotations
from pylean.api import theorem, prove
from pylean.tactics import intro, rfl


@theorem
def my_refl(n: Nat):
    return n == n


@prove(my_refl)
def my_refl_proof():
    intro("n")
    rfl()
'''

KERNEL_ERROR_MODULE = '''\
from __future__ import annotations
from pylean.api import theorem


@theorem
def bad_thm(n: Nat):
    return n + 1
'''

PROOF_ERROR_MODULE = '''\
from __future__ import annotations
from pylean.api import theorem, prove
from pylean.tactics import intro


@theorem
def unfinished(n: Nat):
    return n == n


@prove(unfinished)
def unfinished_proof():
    intro("n")
'''

STATEMENT_BEFORE_PROOF_MODULE = '''\
from __future__ import annotations
from pylean.api import theorem, prove
from pylean.tactics import intro


@theorem
def good_one(n: Nat):
    return n == n


@prove(good_one)
def good_one_proof():
    intro("n")


@theorem
def bad_statement(n: Nat):
    return n + 1
'''

SYNTAX_ERROR_MODULE = '''\
def broken(:
    pass
'''

NO_DECL_MODULE = 'from pylean.api import theorem\n'

FAILING_PROOF_MODULE = '''\
from __future__ import annotations
from pylean.api import theorem, prove
from pylean.tactics import intro


@theorem
def incomplete(n: Nat):
    return n == n


@prove(incomplete)
def incomplete_proof():
    intro("n")
'''

GOOD_CONTRACT_MODULE = '''\
from pylean.verification import contract, requires, ensures


@contract
@requires(lambda x: x >= 0)
@ensures(lambda x, result: result == x + 1)
def increment(x):
    return x + 1


def plain_helper(x):
    return x
'''

LOOP_CONTRACT_MODULE = '''\
from pylean.verification import contract, requires, ensures


@contract
@requires(lambda n: n >= 0)
@ensures(lambda n, result: result >= 0)
def count(n):
    i = 0
    # invariant: i >= 0
    while i < n:
        i = i + 1
    return i
'''

FAILING_CONTRACT_MODULE = '''\
from pylean.verification import contract, requires, ensures


@contract
@requires(lambda x: x >= 0)
@ensures(lambda x, result: result == x + 2)
def increment(x):
    return x + 1
'''


FAILING_LOOP_MODULE = '''\
from pylean.verification import contract, requires, ensures


@contract
@requires(lambda n: n >= 0)
@ensures(lambda result: result == 0)
def bad_loop(n):
    i = 0
    # invariant: i >= 0
    while i < n:
        if i == 1:
            break
        i = i + 1
    return i
'''

BROKEN_CONTRACT_MODULE = '''\
from pylean.verification import contract


@contract
def loopy(x):
    while x > 0:
        x = x - 1
    return x
'''

MIXED_CONTRACT_MODULE = '''\
from pylean.verification import contract, requires, ensures


@contract
@requires(lambda x: x >= 0)
@ensures(lambda x, result: result == x + 1)
def increment(x):
    return x + 1


@contract
@requires(lambda x: x >= 0)
@ensures(lambda x, result: result == x + 2)
def wrong_increment(x):
    return x + 1
'''


def _write(tmp_path, name, text):
    path = tmp_path / name
    path.write_text(text, encoding="utf-8")
    return str(path)


# ---------------------------------------------------------------------------
# build_parser
# ---------------------------------------------------------------------------


def test_build_parser_accepts_every_subcommand():
    """Every documented subcommand parses and wires the right handler."""
    parser = build_parser()

    cases = [
        (["check", "f.pylean"], "check", cmd_check),
        (["prove", "f.pylean"], "prove", cmd_prove),
        (["interactive"], "interactive", cmd_interactive),
        (["interactive", "f.pylean"], "interactive", cmd_interactive),
        (["inspect", "Nat.zero"], "inspect", cmd_inspect),
        (["inspect-axioms", "add_zero"], "inspect-axioms", cmd_inspect_axioms),
        (["search", "nat"], "search", cmd_search),
        (["normalize", "2 + 3"], "normalize", cmd_normalize),
        (["verify-program", "f.py"], "verify-program", cmd_verify_program),
        (["report", "f.py"], "report", cmd_report),
        (["report", "f.py", "--json"], "report", cmd_report),
        (["version"], "version", cmd_version),
    ]
    for argv, command, fn in cases:
        args = parser.parse_args(argv)
        assert args.command == command
        assert args.fn is fn

    assert parser.parse_args(["interactive"]).file is None
    assert parser.parse_args(["interactive", "f.pylean"]).file == "f.pylean"
    assert parser.parse_args(["report", "f.py"]).json is False
    assert parser.parse_args(["report", "f.py", "--json"]).json is True
    assert parser.parse_args(["normalize", "1*2"]).expression == "1*2"


def test_build_parser_program_name_and_description(capsys):
    """The parser describes itself as the pylean program."""
    parser = build_parser()
    assert parser.prog == "pylean"
    assert "theorem prover" in parser.description


def test_version_command_output(capsys):
    """``pylean version`` prints the package version and succeeds."""
    assert main(["version"]) == 0
    assert capsys.readouterr().out == "PyLean " + __version__ + "\n"


def test_version_subcommand_handler(capsys):
    """cmd_version prints the same banner directly."""
    assert cmd_version(None) == 0
    assert "PyLean" in capsys.readouterr().out


# ---------------------------------------------------------------------------
# main dispatch
# ---------------------------------------------------------------------------


def test_main_without_command_prints_help(capsys):
    """No subcommand at all: print help, exit 0."""
    assert main([]) == 0
    out = capsys.readouterr().out
    assert "usage: pylean" in out
    assert "PyLean: a Python-native theorem prover" in out
    assert "check" in out and "inspect-axioms" in out


def test_main_unknown_subcommand_exits_with_argparse_error(capsys):
    """An invalid choice is rejected by argparse with exit code 2."""
    with pytest.raises(SystemExit) as exc:
        main(["frobnicate"])
    assert exc.value.code == 2
    assert "invalid choice" in capsys.readouterr().err


def test_main_missing_required_argument_exits(capsys):
    """Subcommands with required positional args reject empty argv."""
    for argv in (["check"], ["inspect"], ["normalize"], ["verify-program"]):
        with pytest.raises(SystemExit) as exc:
            main(argv)
        assert exc.value.code == 2


def test_main_help_flag_exits_zero(capsys):
    """``--help`` exits 0 after printing the usage."""
    with pytest.raises(SystemExit) as exc:
        main(["--help"])
    assert exc.value.code == 0
    assert "usage: pylean" in capsys.readouterr().out


def test_main_dispatches_to_subcommand_handler(monkeypatch, capsys):
    """main() runs the handler stored on the parsed args and returns its code.

    The version banner is produced by ``cmd_version`` reading the module
    global ``__version__``; patching that global through the module object
    (kept in ``sys.modules``) proves the dispatch happened.
    """
    module = sys.modules["pylean.cli.main"]
    monkeypatch.setattr(module, "__version__", "999.999")
    assert main(["version"]) == 0
    assert capsys.readouterr().out == "PyLean 999.999\n"


# ---------------------------------------------------------------------------
# check / prove
# ---------------------------------------------------------------------------


def test_check_valid_module(tmp_path, capsys):
    """A file with a proven theorem is checked successfully."""
    path = _write(tmp_path, "good_mod.py", GOOD_MODULE)
    assert main(["check", path]) == 0
    out = capsys.readouterr().out
    assert "checked 1 declaration(s):" in out
    assert "  my_refl" in out


def test_check_module_without_declarations(tmp_path, capsys):
    """A module that adds nothing still reports zero declarations."""
    path = _write(tmp_path, "empty_mod.py", NO_DECL_MODULE)
    assert main(["check", path]) == 0
    assert "checked 0 declaration(s):" in capsys.readouterr().out


def test_check_nonexistent_file(tmp_path, capsys):
    """A missing file is a generic error, exit code 1."""
    missing = str(tmp_path / "does_not_exist.py")
    assert main(["check", missing]) == 1
    err = capsys.readouterr().err
    assert err.startswith("ERROR:")
    assert "No such file" in err


def test_check_syntax_error_file(tmp_path, capsys):
    """A file Python cannot parse reports a generic error."""
    path = _write(tmp_path, "broken_mod.py", SYNTAX_ERROR_MODULE)
    assert main(["check", path]) == 1
    assert "ERROR:" in capsys.readouterr().err


def test_check_kernel_error_file(tmp_path, capsys):
    """An ill-typed theorem statement produces the KERNEL ERROR banner."""
    path = _write(tmp_path, "kernel_err_mod.py", KERNEL_ERROR_MODULE)
    assert main(["check", path]) == 1
    err = capsys.readouterr().err
    assert err.startswith("KERNEL ERROR:")
    assert "bad_thm" in err or "not-a-type" in err


def test_prove_checks_statements_then_proofs(tmp_path, capsys):
    """``prove`` reports checked statements and then proved theorems."""
    good = _write(tmp_path, "prove_good.py", GOOD_MODULE)
    assert main(["prove", good]) == 0
    out = capsys.readouterr().out
    assert "checked 1 statement(s)" in out
    assert "proved 1 theorem(s):" in out
    assert "  my_refl" in out


def test_prove_statement_error_is_reported_without_running_proof(tmp_path,
                                                                capsys):
    """A statement that does not type-check stops before any proof runs.

    ``good_one``'s proof is itself incomplete: if proofs ran first this file
    would report a proof error.  Instead the statement error for the later
    theorem is reported.
    """
    path = _write(tmp_path, "prove_stmt_bad.py", STATEMENT_BEFORE_PROOF_MODULE)
    assert main(["prove", path]) == 1
    err = capsys.readouterr().err
    assert err.startswith("STATEMENT ERROR:")
    assert "PROOF ERROR" not in err


def test_prove_proof_error_after_statement_checks(tmp_path, capsys):
    """A well-typed statement with a failing proof exits non-zero.

    The failure is reported as a proof error, not a statement error.
    """
    path = _write(tmp_path, "prove_proof_bad.py", PROOF_ERROR_MODULE)
    assert main(["prove", path]) == 1
    captured = capsys.readouterr()
    assert "checked 1 statement(s)" in captured.out
    assert captured.err.startswith("PROOF ERROR (unfinished):")
    assert "STATEMENT ERROR" not in captured.err


# ---------------------------------------------------------------------------
# check --json
# ---------------------------------------------------------------------------


def test_build_parser_check_json_flag():
    """``--json`` is optional and defaults to off for check."""
    parser = build_parser()
    assert parser.parse_args(["check", "f.py"]).json is False
    assert parser.parse_args(["check", "f.py", "--json"]).json is True


def test_check_json_success(tmp_path, capsys):
    """A checked file emits one JSON object with per-theorem status."""
    path = _write(tmp_path, "good_json.py", GOOD_MODULE)
    assert main(["check", path, "--json"]) == 0
    captured = capsys.readouterr()
    assert captured.err == ""
    payload = json.loads(captured.out)
    assert payload["file"] == path
    assert payload["ok"] is True
    assert payload["theorems_checked"] == 1
    assert payload["theorems"] == [{"name": "my_refl", "status": "ok"}]
    assert payload["error"] is None


def test_check_json_failing_proof(tmp_path, capsys):
    """A rejected proof is reported as failed, with its error message."""
    path = _write(tmp_path, "bad_proof.py", FAILING_PROOF_MODULE)
    assert main(["check", path, "--json"]) == 1
    captured = capsys.readouterr()
    assert captured.err == ""
    payload = json.loads(captured.out)
    assert payload["ok"] is False
    assert payload["theorems_checked"] == 0
    assert payload["theorems"] == [{"name": "incomplete",
                                    "status": "failed"}]
    assert "incomplete" in payload["error"]


def test_check_json_kernel_error(tmp_path, capsys):
    """An ill-typed statement keeps the KERNEL ERROR text in the JSON."""
    path = _write(tmp_path, "kernel_json.py", KERNEL_ERROR_MODULE)
    assert main(["check", path, "--json"]) == 1
    payload = json.loads(capsys.readouterr().out)
    assert payload["ok"] is False
    assert payload["theorems"] == []
    assert payload["error"].startswith("KERNEL ERROR:")


def test_check_json_malformed_input(tmp_path, capsys):
    """A file Python cannot parse yields ok=false and a generic error."""
    path = _write(tmp_path, "broken_json.py", SYNTAX_ERROR_MODULE)
    assert main(["check", path, "--json"]) == 1
    captured = capsys.readouterr()
    assert captured.err == ""
    payload = json.loads(captured.out)
    assert payload["ok"] is False
    assert payload["theorems_checked"] == 0
    assert payload["theorems"] == []
    assert payload["error"].startswith("ERROR: ")


def test_check_json_nonexistent_file(tmp_path, capsys):
    """A missing file is a failure object, not a crash or human text."""
    missing = str(tmp_path / "does_not_exist.py")
    assert main(["check", missing, "--json"]) == 1
    payload = json.loads(capsys.readouterr().out)
    assert payload["ok"] is False
    assert payload["theorems"] == []
    assert "No such file" in payload["error"]


def test_check_json_does_not_change_exit_code(tmp_path, capsys):
    """--json leaves the exit status exactly as the human mode has it."""
    good = _write(tmp_path, "exit_good.py", GOOD_MODULE)
    bad = _write(tmp_path, "exit_bad.py", KERNEL_ERROR_MODULE)
    assert main(["check", good]) == 0
    capsys.readouterr()
    assert main(["check", good, "--json"]) == 0
    capsys.readouterr()
    assert main(["check", bad]) == 1
    capsys.readouterr()
    assert main(["check", bad, "--json"]) == 1


def test_check_human_output_unchanged_without_json(tmp_path, capsys):
    """Without --json the output is exactly the original human text."""
    path = _write(tmp_path, "human.py", GOOD_MODULE)
    assert main(["check", path]) == 0
    captured = capsys.readouterr()
    assert captured.out == "checked 1 declaration(s):\n  my_refl\n"
    assert captured.err == ""


# ---------------------------------------------------------------------------
# check over several files and directories
# ---------------------------------------------------------------------------


def _json_documents(text):
    """Split concatenated JSON documents (``--json`` prints one per file)."""
    decoder = json.JSONDecoder()
    docs = []
    i = 0
    while i < len(text):
        while i < len(text) and text[i].isspace():
            i += 1
        if i >= len(text):
            break
        doc, end = decoder.raw_decode(text, i)
        docs.append(doc)
        i = end
    return docs


def test_check_accepts_several_files(tmp_path, capsys):
    """``check a.py b.py`` checks both, in the order given."""
    a = _write(tmp_path, "multi_a.py", GOOD_MODULE)
    b = _write(tmp_path, "multi_b.py", NO_DECL_MODULE)
    assert main(["check", a, b]) == 0
    out = capsys.readouterr().out
    assert out.count("== ") == 2
    assert out.index("== " + a) < out.index("== " + b)
    assert "checked 1 declaration(s):" in out
    assert "checked 0 declaration(s):" in out


def test_check_multiple_files_fails_when_any_fails(tmp_path, capsys):
    """A failure in one file makes the run exit 1, after checking the rest."""
    good = _write(tmp_path, "multi_good.py", GOOD_MODULE)
    bad = _write(tmp_path, "multi_bad.py", KERNEL_ERROR_MODULE)
    assert main(["check", good, bad]) == 1
    captured = capsys.readouterr()
    # Both were attempted; the good one still reported its declaration.
    assert captured.out.count("== ") == 2
    assert "  my_refl" in captured.out
    # The error is attributed to the file that produced it.
    assert captured.err.startswith(bad + ": KERNEL ERROR:")


def test_check_a_failure_does_not_stop_the_remaining_files(tmp_path, capsys):
    """Order does not matter: a bad first file still checks the second."""
    bad = _write(tmp_path, "first_bad.py", KERNEL_ERROR_MODULE)
    good = _write(tmp_path, "second_good.py", GOOD_MODULE)
    assert main(["check", bad, good]) == 1
    out = capsys.readouterr().out
    assert "== " + good in out
    assert "  my_refl" in out


def test_check_directory_is_recursive_and_sorted(tmp_path, capsys):
    """A directory is expanded to every ``*.py`` below it, in sorted order."""
    pkg = tmp_path / "pkg"
    (pkg / "sub").mkdir(parents=True)
    a = pkg / "a.py"
    b = pkg / "b.py"
    c = pkg / "sub" / "c.py"
    a.write_text(GOOD_MODULE, encoding="utf-8")
    b.write_text(NO_DECL_MODULE, encoding="utf-8")
    c.write_text(NO_DECL_MODULE, encoding="utf-8")
    (pkg / "notes.txt").write_text("not python", encoding="utf-8")
    assert main(["check", str(pkg)]) == 0
    out = capsys.readouterr().out
    positions = [out.index(str(p)) for p in (a, b, c)]
    assert positions == sorted(positions)
    assert out.count("checked ") == 3
    assert "notes.txt" not in out


def test_check_directory_mixed_pass_fail(tmp_path, capsys):
    """One bad module under a directory fails the whole run, exit 1."""
    pkg = tmp_path / "mixed"
    pkg.mkdir()
    (pkg / "good.py").write_text(GOOD_MODULE, encoding="utf-8")
    (pkg / "bad.py").write_text(KERNEL_ERROR_MODULE, encoding="utf-8")
    assert main(["check", str(pkg)]) == 1
    captured = capsys.readouterr()
    assert "  my_refl" in captured.out
    assert "KERNEL ERROR:" in captured.err


def test_check_empty_directory_is_an_error(tmp_path, capsys):
    """A directory with no Python files checked nothing; say so, exit 1."""
    empty = tmp_path / "empty"
    empty.mkdir()
    assert main(["check", str(empty)]) == 1
    err = capsys.readouterr().err
    assert err.startswith("ERROR: no .py files under ")


def test_check_json_multiple_files_emits_one_document_each(tmp_path, capsys):
    """--json keeps its per-file document; several files concatenate them."""
    good = _write(tmp_path, "json_good.py", GOOD_MODULE)
    bad = _write(tmp_path, "json_bad.py", KERNEL_ERROR_MODULE)
    assert main(["check", good, bad, "--json"]) == 1
    captured = capsys.readouterr()
    # the batch summary goes to stderr, so stdout stays one document per file
    assert "SUMMARY: 2 file(s): 1 passed, 1 failed, 0 timed out" in captured.err
    docs = _json_documents(captured.out)
    assert [d["file"] for d in docs] == [good, bad]
    assert [d["ok"] for d in docs] == [True, False]
    assert docs[0]["theorems"] == [{"name": "my_refl", "status": "ok"}]
    assert docs[1]["error"].startswith("KERNEL ERROR:")


def test_check_json_missing_path_is_a_document(tmp_path, capsys):
    """A missing path under --json stays a failure document, no traceback."""
    missing = str(tmp_path / "nope.py")
    assert main(["check", missing, "--json"]) == 1
    docs = _json_documents(capsys.readouterr().out)
    assert len(docs) == 1
    assert docs[0]["ok"] is False
    assert "No such file" in docs[0]["error"]

# prove --json
# ---------------------------------------------------------------------------


def test_build_parser_prove_json_flag():
    """``--json`` is optional and defaults to off for prove."""
    parser = build_parser()
    assert parser.parse_args(["prove", "f.py"]).json is False
    assert parser.parse_args(["prove", "f.py", "--json"]).json is True


def test_prove_json_success(tmp_path, capsys):
    """A proven file emits one object with statement and proof status."""
    path = _write(tmp_path, "prove_good_json.py", GOOD_MODULE)
    assert main(["prove", path, "--json"]) == 0
    captured = capsys.readouterr()
    assert captured.err == ""
    payload = json.loads(captured.out)
    assert payload["file"] == path
    assert payload["ok"] is True
    assert payload["statements_checked"] == 1
    assert payload["theorems"] == [{"name": "my_refl",
                                    "statement": "ok",
                                    "proof": "ok"}]
    assert payload["error"] is None


def test_prove_json_statement_error(tmp_path, capsys):
    """A bad statement is reported in the object, with no proof run."""
    path = _write(tmp_path, "prove_stmt_bad_json.py",
                  STATEMENT_BEFORE_PROOF_MODULE)
    assert main(["prove", path, "--json"]) == 1
    captured = capsys.readouterr()
    assert captured.err == ""
    payload = json.loads(captured.out)
    assert payload["ok"] is False
    # good_one's statement elaborated before bad_statement failed; its proof
    # never ran.
    assert payload["statements_checked"] == 1
    assert payload["theorems"] == [{"name": "good_one",
                                    "statement": "ok",
                                    "proof": "not_run"}]
    assert payload["error"].startswith("STATEMENT ERROR:")
    assert "not-a-type" in payload["error"]


def test_prove_json_proof_error(tmp_path, capsys):
    """A rejected proof is ``failed``, with the proof error as the message."""
    path = _write(tmp_path, "prove_proof_bad_json.py", PROOF_ERROR_MODULE)
    assert main(["prove", path, "--json"]) == 1
    captured = capsys.readouterr()
    assert captured.err == ""
    payload = json.loads(captured.out)
    assert payload["ok"] is False
    assert payload["statements_checked"] == 1
    assert payload["theorems"] == [{"name": "unfinished",
                                    "statement": "ok",
                                    "proof": "failed"}]
    assert payload["error"].startswith("PROOF ERROR (unfinished):")
    assert "1 goal(s) remain" in payload["error"]


def test_prove_json_does_not_change_exit_code(tmp_path, capsys):
    """--json leaves the exit status exactly as the human mode has it."""
    good = _write(tmp_path, "prove_exit_good.py", GOOD_MODULE)
    bad = _write(tmp_path, "prove_exit_bad.py", PROOF_ERROR_MODULE)
    assert main(["prove", good]) == 0
    capsys.readouterr()
    assert main(["prove", good, "--json"]) == 0
    capsys.readouterr()
    assert main(["prove", bad]) == 1
    capsys.readouterr()
    assert main(["prove", bad, "--json"]) == 1


def test_prove_human_output_unchanged_without_json(tmp_path, capsys):
    """Without --json the output is exactly the original human text."""
    path = _write(tmp_path, "prove_human.py", GOOD_MODULE)
    assert main(["prove", path]) == 0
    captured = capsys.readouterr()
    assert captured.out == ("checked 1 statement(s)\n"
                            "proved 1 theorem(s):\n"
                            "  my_refl\n")
    assert captured.err == ""


# ---------------------------------------------------------------------------
# inspect / inspect-axioms
# ---------------------------------------------------------------------------


def test_inspect_constructor_declaration(capsys):
    """inspect prints name, kind, type and dependencies."""
    assert main(["inspect", "Nat.zero"]) == 0
    out = capsys.readouterr().out
    assert "name:      Nat.zero" in out
    assert "kind:      constructor" in out
    assert "type:      Nat" in out
    assert "depends on: Nat" in out


def test_inspect_theorem_with_value(capsys):
    """Theorems show their proof term (truncated) and dependencies."""
    assert main(["inspect", "add_zero"]) == 0
    out = capsys.readouterr().out
    assert "name:      add_zero" in out
    assert "kind:      theorem" in out
    assert "value:     fun (n : Nat)" in out
    assert "depends on:" in out
    assert "Nat.add" in out


def test_inspect_inductive_with_universe_levels(capsys):
    """Universe-polymorphic declarations show their level parameters."""
    assert main(["inspect", "Eq"]) == 0
    out = capsys.readouterr().out
    assert "levels:    u" in out
    assert "type:      Sort u" in out


def test_inspect_unknown_declaration(capsys):
    """Unknown names exit 1 with a message on stderr."""
    assert main(["inspect", "no_such_decl_xyz"]) == 1
    assert "unknown declaration: no_such_decl_xyz" in capsys.readouterr().err


def test_build_parser_inspect_json_flags():
    """``--json`` is optional and defaults to off for both inspect commands."""
    parser = build_parser()
    assert parser.parse_args(["inspect", "Nat.zero"]).json is False
    assert parser.parse_args(["inspect", "Nat.zero", "--json"]).json is True
    assert parser.parse_args(["inspect-axioms", "add_zero"]).json is False
    assert parser.parse_args(["inspect-axioms", "add_zero", "--json"]).json is True


def test_inspect_human_output_is_unchanged(capsys):
    """Without --json the text is exactly what it always was."""
    assert main(["inspect", "Nat.zero"]) == 0
    captured = capsys.readouterr()
    assert captured.out == ("name:      Nat.zero\n"
                            "kind:      constructor\n"
                            "type:      Nat\n"
                            "depends on: Nat\n")
    assert captured.err == ""


def test_inspect_json_constructor(capsys):
    """--json emits one object with name, kind, type and dependencies."""
    assert main(["inspect", "Nat.zero", "--json"]) == 0
    captured = capsys.readouterr()
    assert captured.err == ""
    assert json.loads(captured.out) == {
        "name": "Nat.zero",
        "kind": "constructor",
        "type": "Nat",
        "dependencies": ["Nat"],
    }


def test_inspect_json_theorem_reports_dependencies(capsys):
    assert main(["inspect", "add_zero", "--json"]) == 0
    payload = json.loads(capsys.readouterr().out)
    assert payload["name"] == "add_zero"
    assert payload["kind"] == "theorem"
    assert payload["type"].startswith("Nat ->")
    assert "Nat.add" in payload["dependencies"]


def test_inspect_json_unknown_declaration(capsys):
    """An unknown name is a clear error and exit 1, not a traceback."""
    assert main(["inspect", "no_such_decl_xyz", "--json"]) == 1
    captured = capsys.readouterr()
    assert captured.out == ""
    assert "unknown declaration: no_such_decl_xyz" in captured.err


def _module_env(monkeypatch, name="mymod", decls=("Nat.zero", "add_zero")):
    """Register a module in the default environment, as the module system does."""
    from pylean import api
    env = api.reset_environment()
    env.add_module(name, list(decls))
    monkeypatch.setattr(api, "_DEFAULT_ENV", env)
    return env


def test_inspect_module_lists_declarations(monkeypatch, capsys):
    """A module name lists its declarations, sorted, as name/kind/type."""
    _module_env(monkeypatch)
    assert main(["inspect", "mymod"]) == 0
    captured = capsys.readouterr()
    assert captured.err == ""
    lines = captured.out.splitlines()
    assert lines[0] == "module: mymod"
    # sorted by name: "Nat.zero" sorts before "add_zero" (uppercase first).
    assert lines[1].startswith("  Nat.zero")
    assert "constructor" in lines[1]
    assert "Nat" in lines[1]
    assert lines[2].startswith("  add_zero")
    assert "theorem" in lines[2]


def test_inspect_module_json_is_an_array(monkeypatch, capsys):
    """--json emits the same objects as an array."""
    _module_env(monkeypatch)
    assert main(["inspect", "mymod", "--json"]) == 0
    captured = capsys.readouterr()
    assert captured.err == ""
    payload = json.loads(captured.out)
    assert [e["name"] for e in payload] == ["Nat.zero", "add_zero"]
    assert payload[0]["kind"] == "constructor"
    assert payload[1]["kind"] == "theorem"
    assert all(set(e) == {"name", "kind", "type"} for e in payload)


def test_inspect_unknown_module_keeps_the_clear_error(monkeypatch, capsys):
    """A name that is neither a declaration nor a module is the old error."""
    _module_env(monkeypatch)
    assert main(["inspect", "othermod"]) == 1
    captured = capsys.readouterr()
    assert captured.out == ""
    assert captured.err == "unknown declaration: othermod\n"


def test_inspect_axioms_human_output_is_unchanged(capsys):
    assert main(["inspect-axioms", "add_zero"]) == 0
    assert capsys.readouterr().out == "add_zero depends on no axioms\n"


def test_inspect_axioms_json_without_axioms(capsys):
    assert main(["inspect-axioms", "add_zero", "--json"]) == 0
    captured = capsys.readouterr()
    assert captured.err == ""
    assert json.loads(captured.out) == {
        "name": "add_zero",
        "axioms": [],
        "transitive": True,
    }


def test_inspect_axioms_json_reports_the_footprint(monkeypatch, capsys):
    from pylean import api
    from pylean.kernel import AxiomDecl, Sort, TypeChecker, level_zero

    env = api.reset_environment()
    axiom = AxiomDecl("some_axiom", (), Sort(level_zero()), "for tests")
    TypeChecker(env).check_declaration(axiom)
    env.add(axiom)
    monkeypatch.setattr(api, "_DEFAULT_ENV", env)

    assert main(["inspect-axioms", "some_axiom", "--json"]) == 0
    assert json.loads(capsys.readouterr().out) == {
        "name": "some_axiom",
        "axioms": ["some_axiom"],
        "transitive": True,
    }


def test_inspect_axioms_json_unknown_declaration(capsys):
    assert main(["inspect-axioms", "no_such_decl_xyz", "--json"]) == 1
    captured = capsys.readouterr()
    assert captured.out == ""
    assert "unknown declaration: no_such_decl_xyz" in captured.err


def test_inspect_axioms_without_axioms(capsys):
    """A kernel-proven theorem has an empty axiom footprint."""
    assert main(["inspect-axioms", "add_zero"]) == 0
    assert "add_zero depends on no axioms" in capsys.readouterr().out


def test_inspect_axioms_unknown_declaration(capsys):
    assert main(["inspect-axioms", "no_such_decl_xyz"]) == 1
    assert "unknown declaration: no_such_decl_xyz" in capsys.readouterr().err


def test_inspect_axioms_with_axiom_in_environment(monkeypatch, capsys):
    """An axiom-bearing declaration reports the axiom footprint."""
    from pylean import api
    from pylean.kernel import AxiomDecl, Sort, TypeChecker, level_zero

    env = api.reset_environment()
    axiom = AxiomDecl("some_axiom", (), Sort(level_zero()), "for tests")
    TypeChecker(env).check_declaration(axiom)
    env.add(axiom)
    monkeypatch.setattr(api, "_DEFAULT_ENV", env)

    assert main(["inspect-axioms", "some_axiom"]) == 0
    out = capsys.readouterr().out
    assert "axiom footprint of some_axiom:" in out
    assert "  some_axiom" in out


# ---------------------------------------------------------------------------
# search
# ---------------------------------------------------------------------------


def test_search_finds_single_match(capsys):
    assert main(["search", "add_zero"]) == 0
    assert capsys.readouterr().out == "add_zero\n(1 match(es))\n"


def test_search_is_case_insensitive(capsys):
    assert main(["search", "ADD_ZERO"]) == 0
    assert capsys.readouterr().out == "add_zero\n(1 match(es))\n"


def test_search_without_match(capsys):
    assert main(["search", "zzz_definitely_absent"]) == 0
    assert capsys.readouterr().out == "(0 match(es))\n"


def test_search_lists_all_matches(capsys):
    """The substring search matches anywhere in the declaration name."""
    assert main(["search", "mul"]) == 0
    out = capsys.readouterr().out
    for expected in ("Nat.mul", "mul_assoc", "mul_zero", "mul_succ",
                     "zero_mul", "succ_mul", "mul_comm", "mul_one",
                     "one_mul"):
        assert expected in out
    lines = out.strip().splitlines()
    # the count line agrees with the names listed above it, and the list is a
    # floor (tests/helpers/census.py): a new `mul` declaration needs no edit
    assert lines[-1] == "(%d match(es))" % (len(lines) - 1)
    assert len(lines) - 1 >= census.MIN_SEARCH_MUL


def test_search_takes_a_regex_wildcard(capsys):
    """``Nat.*`` is a regular expression: every ``Nat``-prefixed name matches."""
    import re
    assert main(["search", "Nat.*"]) == 0
    lines = capsys.readouterr().out.strip().splitlines()
    names = lines[:-1]
    assert "Nat" in names and "Nat.add" in names
    assert all(re.search("Nat.*", n) for n in names)
    assert lines[-1] == "(%d match(es))" % len(names)


def test_search_takes_a_character_class(capsys):
    """``[a-z]+_assoc`` matches each ``*_assoc`` lemma, and nothing else."""
    import re
    assert main(["search", "[a-z]+_assoc"]) == 0
    lines = capsys.readouterr().out.strip().splitlines()
    names = lines[:-1]
    for expected in ("add_assoc", "mul_assoc"):
        assert expected in names
    assert all(re.fullmatch("[a-z]+_assoc", n) for n in names)
    assert lines[-1] == "(%d match(es))" % len(names)


def test_search_invalid_pattern_is_a_clear_error(capsys):
    """An invalid regex is one error line naming it, exit 1, no traceback."""
    assert main(["search", "("]) == 1
    captured = capsys.readouterr()
    assert captured.out == ""
    assert "invalid search pattern" in captured.err
    assert "'('" in captured.err
    assert "unterminated subpattern" in captured.err
    assert "Traceback" not in captured.err


def test_search_json_keeps_the_human_order_for_a_regex(capsys):
    """--json stays one array, in the order the human output lists."""
    assert main(["search", "mul_[a-z]+", "--json"]) == 0
    payload = json.loads(capsys.readouterr().out)
    assert isinstance(payload, list) and payload
    assert main(["search", "mul_[a-z]+"]) == 0
    human = capsys.readouterr().out.splitlines()
    assert [entry["name"] for entry in payload] == human[:-1]
    assert human[-1] == "(%d match(es))" % len(payload)


def test_build_parser_search_json_flag():
    """``--json`` is optional and defaults to off for search."""
    parser = build_parser()
    assert parser.parse_args(["search", "nat"]).json is False
    assert parser.parse_args(["search", "nat", "--json"]).json is True


def test_search_json_one_match(capsys):
    assert main(["search", "add_zero", "--json"]) == 0
    captured = capsys.readouterr()
    assert captured.err == ""
    payload = json.loads(captured.out)
    assert payload == [{"name": "add_zero", "kind": "theorem",
                        "type": "Nat -> (Eq.{1} Nat (Nat.add n Nat.zero) n)"}]


def test_search_json_without_match_prints_an_empty_array(capsys):
    assert main(["search", "zzz_definitely_absent", "--json"]) == 0
    assert capsys.readouterr().out == "[]\n"


def test_search_json_many_matches_keep_the_human_order(capsys):
    """One {name, kind, type} entry per match, in the order the text prints."""
    assert main(["search", "mul", "--json"]) == 0
    payload = json.loads(capsys.readouterr().out)
    assert main(["search", "mul"]) == 0
    human = capsys.readouterr().out.splitlines()
    assert [entry["name"] for entry in payload] == human[:-1]
    assert human[-1] == "(%d match(es))" % len(payload)
    assert len(payload) >= census.MIN_SEARCH_MUL
    for entry in payload:
        assert set(entry) == {"name", "kind", "type"}
        assert entry["kind"] in ("def", "theorem", "axiom", "inductive",
                                 "constructor", "recursor")


def test_search_human_output_is_unchanged(capsys):
    assert main(["search", "add_zero"]) == 0
    assert capsys.readouterr().out == "add_zero\n(1 match(es))\n"


# ---------------------------------------------------------------------------
# normalize
# ---------------------------------------------------------------------------


def test_normalize_addition(capsys):
    """2 + 3 normalises to five nested successors."""
    assert main(["normalize", "2 + 3"]) == 0
    assert capsys.readouterr().out.strip() == (
        "(Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ Nat.zero)))))"
    )


def test_normalize_multiplication(capsys):
    assert main(["normalize", "2 * 3"]) == 0
    out = capsys.readouterr().out.strip()
    assert out.count("Nat.succ") == 6
    assert out.endswith("Nat.zero)" * 1) or "Nat.zero" in out


def test_normalize_zero_and_nat_zero_token(capsys):
    assert main(["normalize", "0"]) == 0
    assert capsys.readouterr().out.strip() == "Nat.zero"
    assert main(["normalize", "Nat.zero"]) == 0
    assert capsys.readouterr().out.strip() == "Nat.zero"


def test_normalize_mixed_tokens(capsys):
    """Nat.zero tokens mix freely with numerals and operators."""
    assert main(["normalize", "Nat.zero + 2"]) == 0
    out = capsys.readouterr().out.strip()
    assert out == "(Nat.succ (Nat.succ Nat.zero))"


def test_normalize_unparsable_expression(capsys):
    """Expressions with no recognisable terms are rejected."""
    for expression in ("hello", "+", "* *", ""):
        assert main(["normalize", expression]) == 1
        assert "could not parse the expression" in capsys.readouterr().err


# ---------------------------------------------------------------------------
# verify-program / report
# ---------------------------------------------------------------------------


def test_verify_program_verified_contract(tmp_path, capsys):
    path = _write(tmp_path, "good_contract.py", GOOD_CONTRACT_MODULE)
    assert main(["verify-program", path]) == 0
    out = capsys.readouterr().out
    assert "Verification Report" in out
    assert "Function: increment" in out
    assert "[VERIFIED]" in out
    assert "Result:  VERIFIED" in out


def test_verify_program_failed_contract(tmp_path, capsys):
    path = _write(tmp_path, "bad_contract.py", FAILING_CONTRACT_MODULE)
    assert main(["verify-program", path]) == 1
    out = capsys.readouterr().out
    assert "[FAILED]" in out
    assert "Result:  FAILED" in out


def test_verify_program_without_contracts(tmp_path, capsys):
    path = _write(tmp_path, "no_contracts.py", GOOD_MODULE)
    assert main(["verify-program", path]) == 0
    assert "no @contract functions found" in capsys.readouterr().out


def test_verify_program_load_error(tmp_path, capsys):
    missing = str(tmp_path / "missing_contract.py")
    assert main(["verify-program", missing]) == 1
    err = capsys.readouterr().err
    assert "ERROR loading" in err


def test_verify_program_verification_error(tmp_path, capsys):
    """A contract whose body cannot be translated reports the failure."""
    path = _write(tmp_path, "broken_contract.py", BROKEN_CONTRACT_MODULE)
    assert main(["verify-program", path]) == 1
    err = capsys.readouterr().err
    assert err.startswith("ERROR verifying loopy: ")


def test_report_json_output(tmp_path, capsys):
    path = _write(tmp_path, "json_contract.py", GOOD_CONTRACT_MODULE)
    assert main(["report", "--json", path]) == 0
    payload = json.loads(capsys.readouterr().out)
    assert len(payload) == 1
    entry = payload[0]
    assert entry["function"] == "increment"
    assert entry["verified"] is True
    assert entry["obligations"][0]["kind"] == "postcondition"
    assert entry["obligations"][0]["status"] == "VERIFIED"
    assert "Implies" in entry["obligations"][0]["formula"]


def test_report_json_failed_contract(tmp_path, capsys):
    path = _write(tmp_path, "json_bad_contract.py", FAILING_CONTRACT_MODULE)
    assert main(["report", "--json", path]) == 1
    payload = json.loads(capsys.readouterr().out)
    assert payload[0]["verified"] is False
    assert payload[0]["obligations"][0]["status"] == "FAILED"


def test_report_text_mode_renders_report(tmp_path, capsys):
    """Without --json the report command renders the human-readable form."""
    path = _write(tmp_path, "text_contract.py", GOOD_CONTRACT_MODULE)
    assert main(["report", path]) == 0
    out = capsys.readouterr().out
    assert "Verification Report" in out
    assert "Result:  VERIFIED" in out


def test_report_without_contracts(tmp_path, capsys):
    path = _write(tmp_path, "report_no_contracts.py", NO_DECL_MODULE)
    assert main(["report", path]) == 0
    assert "no @contract functions found" in capsys.readouterr().out


# ---------------------------------------------------------------------------
# verify-program --json
# ---------------------------------------------------------------------------


def test_build_parser_verify_program_json_flag():
    """``--json`` is optional and defaults to off for verify-program."""
    parser = build_parser()
    assert parser.parse_args(["verify-program", "f.py"]).json is False
    assert parser.parse_args(["verify-program", "f.py", "--json"]).json is True
    assert parser.parse_args(["verify-program", "--json", "f.py"]).json is True


def test_verify_program_json_verified(tmp_path, capsys):
    """An all-VERIFIED file emits one object per function, nothing on stderr."""
    path = _write(tmp_path, "vp_json_good.py", GOOD_CONTRACT_MODULE)
    assert main(["verify-program", path, "--json"]) == 0
    captured = capsys.readouterr()
    assert captured.err == ""
    payload = json.loads(captured.out)
    assert len(payload) == 1
    entry = payload[0]
    assert entry["function"] == "increment"
    assert entry["verified"] is True
    assert entry["obligations"][0]["kind"] == "postcondition"
    assert entry["obligations"][0]["status"] == "VERIFIED"
    assert "Implies" in entry["obligations"][0]["formula"]


def test_verify_program_json_failed_contract(tmp_path, capsys):
    """A FAILED obligation is in the object and the exit status is 1."""
    path = _write(tmp_path, "vp_json_bad.py", FAILING_CONTRACT_MODULE)
    assert main(["verify-program", path, "--json"]) == 1
    captured = capsys.readouterr()
    assert captured.err == ""
    payload = json.loads(captured.out)
    assert payload[0]["function"] == "increment"
    assert payload[0]["verified"] is False
    assert payload[0]["obligations"][0]["status"] == "FAILED"


def test_verify_program_json_mixed_reports_each_function(tmp_path, capsys):
    """One entry per function: a verified one and a failed one side by side."""
    path = _write(tmp_path, "vp_json_mixed.py", MIXED_CONTRACT_MODULE)
    assert main(["verify-program", path, "--json"]) == 1
    payload = json.loads(capsys.readouterr().out)
    by_name = {e["function"]: e for e in payload}
    assert set(by_name) == {"increment", "wrong_increment"}
    assert by_name["increment"]["verified"] is True
    assert by_name["increment"]["obligations"][0]["status"] == "VERIFIED"
    assert by_name["wrong_increment"]["verified"] is False
    assert by_name["wrong_increment"]["obligations"][0]["status"] == "FAILED"


def test_verify_program_json_malformed_input(tmp_path, capsys):
    """A file that cannot be loaded fails the same way in both modes.

    ``--json`` changes the rendering of a verification *result*, not the
    handling of a load error: the message still goes to standard error and
    the exit status is 1, with no JSON document on standard output (the
    same contract ``report --json`` has).
    """
    path = _write(tmp_path, "vp_json_broken.py", SYNTAX_ERROR_MODULE)
    for argv in (["verify-program", path],
                 ["verify-program", path, "--json"]):
        assert main(argv) == 1
        captured = capsys.readouterr()
        assert captured.out == ""
        assert captured.err.startswith("ERROR loading ")


def test_verify_program_json_does_not_change_exit_code(tmp_path, capsys):
    """--json leaves the exit status exactly as the human mode has it."""
    good = _write(tmp_path, "vp_exit_good.py", GOOD_CONTRACT_MODULE)
    bad = _write(tmp_path, "vp_exit_bad.py", FAILING_CONTRACT_MODULE)
    assert main(["verify-program", good]) == 0
    capsys.readouterr()
    assert main(["verify-program", good, "--json"]) == 0
    capsys.readouterr()
    assert main(["verify-program", bad]) == 1
    capsys.readouterr()
    assert main(["verify-program", bad, "--json"]) == 1


def test_verify_program_human_output_unchanged_without_json(tmp_path, capsys):
    """Without --json the output is exactly the original human text."""
    path = _write(tmp_path, "vp_human.py", GOOD_CONTRACT_MODULE)
    assert main(["verify-program", path]) == 0
    captured = capsys.readouterr()
    assert captured.out.startswith("Verification Report\n")
    assert "Result:  VERIFIED" in captured.out
    assert not captured.out.lstrip().startswith("[")
    assert captured.err == ""


# ---------------------------------------------------------------------------
# interactive
# ---------------------------------------------------------------------------


def _feed_input(monkeypatch, *lines):
    """Replace builtins.input with a scripted source of lines."""
    feed = iter(lines)

    def fake_input(prompt=""):
        return next(feed)

    monkeypatch.setattr("builtins.input", fake_input)


def _feed_eof(monkeypatch):
    def fake_input(prompt=""):
        raise EOFError

    monkeypatch.setattr("builtins.input", fake_input)


def test_interactive_eof_exits_zero(monkeypatch, capsys):
    _feed_eof(monkeypatch)
    assert main(["interactive"]) == 0
    out = capsys.readouterr().out
    assert "PyLean Interactive Theorem Prover" in out
    assert "Goal 1:" in out


def test_interactive_quit_aborts(monkeypatch, capsys):
    _feed_input(monkeypatch, "q")
    assert main(["interactive"]) == 1
    out = capsys.readouterr().out
    assert "Session aborted." in out


def test_interactive_completes_default_theorem(monkeypatch, capsys):
    """The default add_zero statement is provable through the CLI."""
    _feed_input(monkeypatch, "intro n", "induction n", "simp")
    assert main(["interactive"]) == 0
    out = capsys.readouterr().out
    assert "theorem add_zero:" in out
    assert "Kernel verification: SUCCESS." in out


def test_interactive_continues_after_failing_tactic(monkeypatch, capsys):
    """A failed tactic prints an error and the session keeps going."""
    _feed_input(monkeypatch, "intro n", "intro n", "rfl", "q")
    assert main(["interactive"]) == 1
    out = capsys.readouterr().out
    assert "error:" in out
    assert "Kernel verification: FAILED" not in out
    assert "Session aborted." in out


def test_interactive_with_file_continues_last_theorem(monkeypatch, tmp_path,
                                                      capsys):
    """With a file argument the session resumes the last proven theorem."""
    path = _write(tmp_path, "resume_mod.py", GOOD_MODULE)
    _feed_input(monkeypatch, "intro n", "rfl")
    assert main(["interactive", path]) == 0
    out = capsys.readouterr().out
    assert "theorem my_refl:" in out
    assert "Kernel verification: SUCCESS." in out


# ---------------------------------------------------------------------------
# --json obligation attribution
# ---------------------------------------------------------------------------


def test_json_obligations_carry_kind_and_loop_line(tmp_path, capsys):
    """A loop obligation's label becomes data: base kind plus loop_line.

    The human report keeps the joined label, so the two spellings are
    asserted against each other on the same file: the JSON's loop_line is the
    number the human line carries.  Both are lines of the file (the verifier
    records them relative to the function's source block, and the CLI maps
    them back - see _line_offset), which is what makes them usable to a reader.
    """
    import re

    path = _write(tmp_path, "loop_contract.py", LOOP_CONTRACT_MODULE)

    assert main(["verify-program", path]) == 0
    human = capsys.readouterr().out
    m = re.search(r"loop invariant preservation \(line (\d+)\)", human)
    assert m, human
    line = int(m.group(1))

    assert main(["verify-program", path, "--json"]) == 0
    captured = capsys.readouterr()
    assert captured.err == ""
    payload = json.loads(captured.out)
    obligations = payload[0]["obligations"]

    loop = [o for o in obligations
            if o["kind"] == "loop invariant preservation"]
    assert len(loop) == 1
    assert loop[0]["loop_line"] == line
    assert isinstance(loop[0]["loop_line"], int)

    post = [o for o in obligations if o["kind"] == "postcondition"]
    assert len(post) == 1
    assert post[0]["loop_line"] is None

    for o in obligations:
        assert set(o) == {"kind", "loop_line", "status", "backend", "reason",
                          "formula"}


def test_failed_loop_obligation_shows_its_source_line(tmp_path, capsys):
    """A FAILED obligation attributed to a line prints that line's text.

    The break path leaves the loop with `i == 1` while the postcondition asks
    for 0, so the preservation obligation is FAILED; the line is the `while`
    statement the analyzer attributed it to, and the text is read from the
    file the CLI loaded.
    """
    path = _write(tmp_path, "bad_loop.py", FAILING_LOOP_MODULE)
    assert main(["verify-program", path]) == 1
    out = capsys.readouterr().out
    assert "[FAILED] loop invariant preservation (line 10)" in out
    assert "         line 10: while i < n:" in out


def test_verified_loop_obligation_shows_no_source_line(tmp_path, capsys):
    """Only FAILED obligations are annotated: a VERIFIED loop prints none."""
    import re

    path = _write(tmp_path, "loop_contract.py", LOOP_CONTRACT_MODULE)
    assert main(["verify-program", path]) == 0
    out = capsys.readouterr().out
    assert "loop invariant preservation (line" in out
    assert not re.search(r"^\s+line \d+: ", out, re.M), out


def test_failed_contract_obligation_has_no_line_to_show(tmp_path, capsys):
    """The postcondition carries no source line, so nothing is added under it."""
    import re

    path = _write(tmp_path, "bad_contract.py", FAILING_CONTRACT_MODULE)
    assert main(["verify-program", path]) == 1
    out = capsys.readouterr().out
    assert "[FAILED] postcondition" in out
    assert not re.search(r"^\s+line \d+: ", out, re.M), out


def test_json_failed_loop_carries_the_line_but_no_source_text(tmp_path,
                                                              capsys):
    """--json carries the line number as data, never the source text."""
    path = _write(tmp_path, "bad_loop.py", FAILING_LOOP_MODULE)
    assert main(["verify-program", path, "--json"]) == 1
    payload = json.loads(capsys.readouterr().out)
    loop = [o for o in payload[0]["obligations"]
            if o["kind"] == "loop invariant preservation"]
    assert len(loop) == 1
    assert loop[0]["loop_line"] == 10
    assert "while i < n" not in json.dumps(payload)


def test_json_obligations_of_a_non_loop_function_have_no_line(tmp_path, capsys):
    path = _write(tmp_path, "plain_contract.py", GOOD_CONTRACT_MODULE)
    assert main(["report", path, "--json"]) == 0
    obligations = json.loads(capsys.readouterr().out)[0]["obligations"]
    assert obligations
    assert all(o["loop_line"] is None for o in obligations)


def test_search_results_are_sorted_by_name(capsys):
    """The names come out in sorted order, in both modes."""
    assert main(["search", "mul"]) == 0
    human = capsys.readouterr().out.splitlines()[:-1]
    assert human == sorted(human)

    assert main(["search", "mul", "--json"]) == 0
    payload = json.loads(capsys.readouterr().out)
    names = [entry["name"] for entry in payload]
    assert names == sorted(names)
    assert names == human


def _env_declaring(order):
    """A fresh environment declaring ``order`` (an AxiomDecl per name)."""
    from pylean.kernel import AxiomDecl, Environment, Sort, level_zero
    env = Environment()
    for name in order:
        env.add(AxiomDecl(name, (), Sort(level_zero()), ""))
    return env


def test_search_order_does_not_depend_on_insertion_order(monkeypatch, capsys):
    """Two environments holding the same names, built in opposite orders,
    print the same. The canonical order comes from the environment's sorted
    name list, not from the dict's insertion order."""
    from pylean import api

    orders = (["beta", "alpha", "gamma"], ["gamma", "beta", "alpha"])
    outputs = []
    for order in orders:
        monkeypatch.setattr(api, "_DEFAULT_ENV", _env_declaring(order))
        assert main(["search", "a"]) == 0
        outputs.append(capsys.readouterr().out)
    assert outputs[0] == outputs[1]
    assert outputs[0] == "alpha\nbeta\ngamma\n(3 match(es))\n"

    json_outputs = []
    for order in orders:
        monkeypatch.setattr(api, "_DEFAULT_ENV", _env_declaring(order))
        assert main(["search", "a", "--json"]) == 0
        json_outputs.append(capsys.readouterr().out)
    assert json_outputs[0] == json_outputs[1]
    assert [e["name"] for e in json.loads(json_outputs[0])] == \
        ["alpha", "beta", "gamma"]
