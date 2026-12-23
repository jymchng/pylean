"""``pylean prove --timeout``: a bounded prove reports a status.

``prove`` runs statement checking and then every proof, so an unbounded
hanging proof hangs the batch. The bound is the same ``SIGALRM`` mechanism as
``check --timeout``; these tests use a slow *stub* proof checker
(monkeypatched)
instead of a real pathological proof, so the alarm interrupts it in a fraction
of a second and the assertions are about the reported status.
"""

import importlib
import json
import time

# ``pylean.cli`` re-exports the ``main`` function, which shadows the module of
# the same name as a package attribute; import_module returns the module.
cli = importlib.import_module("pylean.cli.main")
main = cli.main

TWO_THEOREMS = '''\
from __future__ import annotations
from pylean.api import theorem, prove
from pylean.tactics import intro, rfl


@theorem
def first(n: Nat):
    return n == n


@prove(first)
def first_proof():
    intro("n")
    rfl()


@theorem
def second(n: Nat):
    return n == n


@prove(second)
def second_proof():
    intro("n")
    rfl()
'''


def _write(tmp_path, name, code):
    path = tmp_path / name
    path.write_text(code, encoding="utf-8")
    return str(path)


def _slow_second_proof(monkeypatch, seconds=30):
    """Let ``first`` prove normally and make ``second`` outlast any bound."""
    from pylean import api
    real = api._check_proof

    def check(env, name, statement, proof_fn):
        if name == "second":
            time.sleep(seconds)
        return real(env, name, statement, proof_fn)

    monkeypatch.setattr(api, "_check_proof", check)


def _slow_loader(seconds):
    def load(env, path):
        time.sleep(seconds)
        return []
    return load


def test_prove_timeout_reports_a_status_and_lists_proved(tmp_path, capsys,
                                                         monkeypatch):
    """The hanging proof stops at the bound; the ones before it are listed."""
    path = _write(tmp_path, "two_thms.py", TWO_THEOREMS)
    _slow_second_proof(monkeypatch)

    started = time.monotonic()
    assert main(["prove", path, "--timeout", "0.2"]) == 1
    elapsed = time.monotonic() - started

    assert elapsed < 10           # the bound, not the stub, ended the run
    captured = capsys.readouterr()
    assert "checked 2 statement(s)" in captured.out
    assert "TIMEOUT: proving stopped after 0.2s" in captured.err
    assert "proved 1 theorem(s) before the timeout:" in captured.out
    assert "  first" in captured.out
    assert "  second" not in captured.out
    assert "Traceback" not in captured.err


def test_prove_timeout_json_names_the_timeout(tmp_path, capsys, monkeypatch):
    """--json keeps one object: ok=false, the timeout in `error`, and the
    already-proved theorem marked ok while the timed-out one is failed."""
    path = _write(tmp_path, "two_thms_json.py", TWO_THEOREMS)
    _slow_second_proof(monkeypatch)

    assert main(["prove", path, "--timeout", "0.2", "--json"]) == 1

    captured = capsys.readouterr()
    assert captured.err == ""
    payload = json.loads(captured.out)
    assert payload["file"] == path
    assert payload["ok"] is False
    assert "TIMEOUT" in payload["error"]
    assert "0.2s" in payload["error"]
    assert payload["statements_checked"] == 2
    assert payload["theorems"] == [
        {"name": "first", "statement": "ok", "proof": "ok"},
        {"name": "second", "statement": "ok", "proof": "failed"},
    ]


def test_prove_timeout_bounds_statement_checking(tmp_path, capsys,
                                                monkeypatch):
    """The load is bounded too: a hanging statement check reports TIMEOUT."""
    path = _write(tmp_path, "slow_load.py", "x = 1\n")
    monkeypatch.setattr(cli, "_load_user_module", _slow_loader(30))

    assert main(["prove", path, "--timeout", "0.2"]) == 1

    err = capsys.readouterr().err
    assert "TIMEOUT: checking stopped after 0.2s" in err
    assert "Traceback" not in err


def test_prove_without_timeout_is_unbounded(tmp_path, capsys):
    """No flag: the default is unchanged and every proof runs."""
    path = _write(tmp_path, "two_thms_default.py", TWO_THEOREMS)
    assert main(["prove", path]) == 0
    out = capsys.readouterr().out
    assert "proved 2 theorem(s):" in out
    assert "  first" in out and "  second" in out
