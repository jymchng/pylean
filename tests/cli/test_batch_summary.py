"""The batch summary line of a multi-file ``check`` / ``verify-program`` run.

A batch run prints per-file blocks, so a reader has to count failures by eye;
one ``SUMMARY: N file(s): P passed, F failed, T timed out`` line closes the run.
It goes to standard error, so ``--json``'s documents on standard output stay
machine-readable, and a single-file run keeps its output byte for byte.
"""

import json
import time

import pylean.cli.main  # noqa: F401  (loads the module; the package attribute
# ``pylean.cli.main`` is shadowed by the re-exported ``main`` function)
from pylean.cli.main import main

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

BAD_MODULE = '''\
from __future__ import annotations
from pylean.api import theorem


@theorem
def bad_thm(n: Nat):
    return n + 1
'''

GOOD_CONTRACT = '''\
from pylean.verification import contract, requires, ensures


@contract
@requires(lambda x: x >= 0)
@ensures(lambda x, result: result == x + 1)
def increment(x):
    return x + 1
'''

BAD_CONTRACT = '''\
from pylean.verification import contract, requires, ensures


@contract
@requires(lambda x: x >= 0)
@ensures(lambda x, result: result == x + 2)
def increment(x):
    return x + 1
'''


def _write(directory, name, text):
    path = directory / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    return str(path)


# ---------------------------------------------------------------------------
# check
# ---------------------------------------------------------------------------

def test_check_batch_summary_all_passing(tmp_path, capsys):
    a = _write(tmp_path, "a.py", GOOD_MODULE)
    b = _write(tmp_path, "b.py", GOOD_MODULE)
    assert main(["check", a, b]) == 0
    err = capsys.readouterr().err
    assert "SUMMARY: 2 file(s): 2 passed, 0 failed, 0 timed out" in err


def test_check_batch_summary_counts_a_failure(tmp_path, capsys):
    good = _write(tmp_path, "good.py", GOOD_MODULE)
    bad = _write(tmp_path, "bad.py", BAD_MODULE)
    assert main(["check", good, bad]) == 1
    err = capsys.readouterr().err
    assert "SUMMARY: 2 file(s): 1 passed, 1 failed, 0 timed out" in err


def test_check_batch_summary_counts_a_timeout(tmp_path, capsys,
                                             monkeypatch):
    """A timed-out file is counted on its own, not as an ordinary failure."""
    import importlib
    # ``pylean.cli`` re-exports ``main``, which shadows the module of the same
    # name as a package attribute; import_module returns the module.
    cli = importlib.import_module("pylean.cli.main")

    good = _write(tmp_path, "good.py", GOOD_MODULE)
    slow = _write(tmp_path, "slow.py", "x = 1\n")

    def load(env, path):
        if path.endswith("slow.py"):
            time.sleep(5)
        return []

    monkeypatch.setattr(cli, "_load_user_module", load)
    assert main(["check", good, slow, "--timeout", "0.2"]) == 1
    err = capsys.readouterr().err
    assert "TIMEOUT: checking stopped after 0.2s" in err
    assert "SUMMARY: 2 file(s): 1 passed, 0 failed, 1 timed out" in err


def test_check_single_file_has_no_summary(tmp_path, capsys):
    """One file: the output is the same bytes it was before the summary."""
    path = _write(tmp_path, "one.py", GOOD_MODULE)
    assert main(["check", path]) == 0
    captured = capsys.readouterr()
    assert captured.out == "checked 1 declaration(s):\n  my_refl\n"
    assert captured.err == ""


def test_check_directory_prints_the_summary(tmp_path, capsys):
    """A directory is a batch even when it expands to one file."""
    _write(tmp_path / "pkg", "a.py", GOOD_MODULE)
    assert main(["check", str(tmp_path / "pkg")]) == 0
    err = capsys.readouterr().err
    assert "SUMMARY: 1 file(s): 1 passed, 0 failed, 0 timed out" in err


def test_check_json_batch_keeps_stdout_machine_readable(tmp_path, capsys):
    """--json documents stay on stdout; the summary is on stderr."""
    a = _write(tmp_path, "a.py", GOOD_MODULE)
    b = _write(tmp_path, "b.py", BAD_MODULE)
    assert main(["check", a, b, "--json"]) == 1
    captured = capsys.readouterr()
    docs = []
    decoder = json.JSONDecoder()
    i = 0
    while i < len(captured.out):
        while i < len(captured.out) and captured.out[i].isspace():
            i += 1
        if i >= len(captured.out):
            break
        doc, i = decoder.raw_decode(captured.out, i)
        docs.append(doc)
    assert [d["ok"] for d in docs] == [True, False]
    assert "SUMMARY: 2 file(s): 1 passed, 1 failed, 0 timed out" in captured.err


# ---------------------------------------------------------------------------
# verify-program
# ---------------------------------------------------------------------------

def test_verify_program_batch_summary(tmp_path, capsys):
    good = _write(tmp_path, "good_contract.py", GOOD_CONTRACT)
    bad = _write(tmp_path, "bad_contract.py", BAD_CONTRACT)
    assert main(["verify-program", good, bad]) == 1
    err = capsys.readouterr().err
    assert "SUMMARY: 2 file(s): 1 passed, 1 failed, 0 timed out" in err


def test_verify_program_single_file_has_no_summary(tmp_path, capsys):
    path = _write(tmp_path, "one_contract.py", GOOD_CONTRACT)
    assert main(["verify-program", path]) == 0
    captured = capsys.readouterr()
    assert "SUMMARY:" not in captured.err
    assert "Result:  VERIFIED" in captured.out
