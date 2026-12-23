"""Tests for the `-` (standard input) argument of `check` and `prove`.

The program is read from stdin, materialised as a module in the current
directory (so the module's own directory is the working directory) and
reported as ``<stdin>`` in both the human output and ``--json``.
"""
import io
import json
import os

import pytest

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


@pytest.fixture()
def at_tmp(tmp_path, monkeypatch):
    """Run in an empty directory: the stdin module is created there."""
    monkeypatch.chdir(tmp_path)
    return tmp_path


def _feed(monkeypatch, source):
    """Replace the process's stdin with a scripted source."""
    monkeypatch.setattr("sys.stdin", io.StringIO(source))


# ---------------------------------------------------------------------------
# check -
# ---------------------------------------------------------------------------

def test_check_stdin_ok(at_tmp, monkeypatch, capsys):
    """A piped program is checked and reported as <stdin>."""
    _feed(monkeypatch, GOOD_MODULE)
    assert main(["check", "-"]) == 0
    out = capsys.readouterr().out
    assert "== <stdin>" in out
    assert "checked 1 declaration(s)" in out
    assert "my_refl" in out


def test_check_stdin_json(at_tmp, monkeypatch, capsys):
    """--json names the file <stdin> and reports the result."""
    _feed(monkeypatch, GOOD_MODULE)
    assert main(["check", "-", "--json"]) == 0
    payload = json.loads(capsys.readouterr().out)
    assert payload["file"] == "<stdin>"
    assert payload["ok"] is True
    assert payload["theorems"] == [{"name": "my_refl", "status": "ok"}]


def test_check_stdin_failing(at_tmp, monkeypatch, capsys):
    """A kernel rejection is prefixed with <stdin> and exits 1."""
    _feed(monkeypatch, BAD_MODULE)
    assert main(["check", "-"]) == 1
    cap = capsys.readouterr()
    assert cap.out.strip() == "== <stdin>"
    assert "<stdin>: KERNEL ERROR" in cap.err


def test_check_stdin_empty(at_tmp, monkeypatch, capsys):
    """An empty stream is one clear error line, not a traceback."""
    _feed(monkeypatch, "")
    assert main(["check", "-"]) == 1
    cap = capsys.readouterr()
    assert cap.out == ""
    assert "ERROR: no program on standard input" in cap.err


def test_check_stdin_leaves_no_module(at_tmp, monkeypatch):
    """The temporary module is removed after the check."""
    _feed(monkeypatch, GOOD_MODULE)
    assert main(["check", "-"]) == 0
    leftovers = [n for n in os.listdir(str(at_tmp))
                 if n.startswith(".pylean-stdin-")]
    assert leftovers == []


# ---------------------------------------------------------------------------
# prove -
# ---------------------------------------------------------------------------

def test_prove_stdin_ok(at_tmp, monkeypatch, capsys):
    """prove - runs the deferred proof of a piped program."""
    _feed(monkeypatch, GOOD_MODULE)
    assert main(["prove", "-"]) == 0
    out = capsys.readouterr().out
    assert "checked 1 statement(s)" in out
    assert "proved 1 theorem(s)" in out


def test_prove_stdin_json(at_tmp, monkeypatch, capsys):
    """prove --json names the file <stdin> too."""
    _feed(monkeypatch, GOOD_MODULE)
    assert main(["prove", "-", "--json"]) == 0
    payload = json.loads(capsys.readouterr().out)
    assert payload["file"] == "<stdin>"
    assert payload["ok"] is True


def test_prove_stdin_empty(at_tmp, monkeypatch, capsys):
    """prove - reports an empty stream the same way check - does."""
    _feed(monkeypatch, "")
    assert main(["prove", "-"]) == 1
    assert "ERROR: no program on standard input" in capsys.readouterr().err


def test_prove_stdin_leaves_no_module(at_tmp, monkeypatch):
    """prove - removes its temporary module as well."""
    _feed(monkeypatch, GOOD_MODULE)
    assert main(["prove", "-"]) == 0
    leftovers = [n for n in os.listdir(str(at_tmp))
                 if n.startswith(".pylean-stdin-")]
    assert leftovers == []
