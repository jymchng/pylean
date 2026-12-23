"""``pylean check --timeout``: a bounded check reports a status.

A pathological proof can keep the kernel checking for minutes. The bound is
implemented as a ``SIGALRM`` around the in-process load, so these tests use a
deliberately slow *stub* loader (monkeypatched) instead of a real pathological
proof: the alarm interrupts it in a fraction of a second, and the assertions
are about the reported status, not about waiting.
"""

import importlib
import json
import signal
import time

# ``pylean.cli`` re-exports the ``main`` function, which shadows the module of
# the same name as a package attribute; import_module returns the module.
cli = importlib.import_module("pylean.cli.main")
main = cli.main


def _write(tmp_path, name, code):
    path = tmp_path / name
    path.write_text(code, encoding="utf-8")
    return str(path)


def _slow_loader(seconds):
    """A stand-in for the module loader that takes ``seconds`` to return."""
    def load(env, path):
        time.sleep(seconds)
        return []
    return load


def test_check_timeout_reports_a_status(tmp_path, capsys, monkeypatch):
    """The file is stopped at the bound and reported as TIMEOUT, exit 1."""
    path = _write(tmp_path, "slow_mod.py", "x = 1\n")
    monkeypatch.setattr(cli, "_load_user_module", _slow_loader(30))
    before = signal.getsignal(signal.SIGALRM)

    started = time.monotonic()
    assert main(["check", path, "--timeout", "0.2"]) == 1
    elapsed = time.monotonic() - started

    # the bound, not the stub, decided when the check ended
    assert elapsed < 10
    err = capsys.readouterr().err
    assert "TIMEOUT: checking stopped after 0.2s" in err
    assert "Traceback" not in err
    # the alarm was cancelled and the previous handler restored
    assert signal.getsignal(signal.SIGALRM) is before


def test_check_timeout_json_names_the_timeout(tmp_path, capsys, monkeypatch):
    """With --json the document is ok=false and its error names the timeout."""
    path = _write(tmp_path, "slow_json.py", "x = 1\n")
    monkeypatch.setattr(cli, "_load_user_module", _slow_loader(30))

    assert main(["check", path, "--timeout", "0.2", "--json"]) == 1

    captured = capsys.readouterr()
    assert captured.err == ""
    payload = json.loads(captured.out)
    assert payload["file"] == path
    assert payload["ok"] is False
    assert "TIMEOUT" in payload["error"]
    assert "0.2s" in payload["error"]


def test_check_timeout_leaves_a_normal_file_alone(tmp_path, capsys):
    """A file that finishes well inside the bound checks as before."""
    path = _write(tmp_path, "fast_mod.py", "x = 1\n")
    assert main(["check", path, "--timeout", "30"]) == 0
    assert "checked 0 declaration(s):" in capsys.readouterr().out


def test_check_without_timeout_is_unbounded(tmp_path, capsys, monkeypatch):
    """No flag: the loader runs to completion, however long it takes."""
    path = _write(tmp_path, "slow_default.py", "x = 1\n")
    monkeypatch.setattr(cli, "_load_user_module", _slow_loader(0.05))
    assert main(["check", path]) == 0


def test_check_timeout_must_be_positive(tmp_path):
    """A zero or negative bound is an argparse error, not a silent no-op."""
    path = _write(tmp_path, "any_mod.py", "x = 1\n")
    for bad in ("0", "-1"):
        try:
            main(["check", path, "--timeout", bad])
        except SystemExit as exc:
            assert exc.code == 2
        else:  # pragma: no cover - the assertion below is the real check
            raise AssertionError("--timeout " + bad + " was accepted")
