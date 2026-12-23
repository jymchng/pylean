"""Exit codes for every verification status, as one table.

A verification report has several outcomes -- VERIFIED, PARTIALLY
VERIFIED (some obligation FAILED, or only a solver answered), FAILED --
and scripts branch on the process exit code.  Nothing pinned that mapping,
and a PARTIAL result could easily start exiting 0.  The table below runs
``verify-program`` and ``report`` over one example per status, in both the
human and the ``--json`` mode, and asserts the code for each.
"""

import json

import pytest

from pylean.cli.main import main
from pylean.verification.semantics import BoolVal
from pylean.verification.vc_generator import Obligation, VerificationReport

VERIFIED_MODULE = """\
from pylean.verification import contract, requires, ensures


@contract
@requires(lambda x: x >= 0)
@ensures(lambda x, result: result == x + 1)
def increment(x: int) -> int:
    y = x + 1
    return y
"""

# The postcondition is an identity (VERIFIED) while the divisor is unguarded,
# so the division-safety obligation stays FAILED: the report is PARTIALLY
# VERIFIED, not VERIFIED. (It used to be `safe_div` with `@requires(b != 0)`;
# once the safety walk started assuming the precondition, that program became
# fully VERIFIED, and a PARTIAL example has to stay partial for a real reason.)
PARTIAL_MODULE = """\
from pylean.verification import contract, ensures


@contract
@ensures(lambda a, b, result: result == a // b)
def unguarded_div(a: int, b: int) -> int:
    return a // b
"""

FAILED_MODULE = """\
from pylean.verification import contract, ensures


@contract
@ensures(lambda x, result: result == 42)
def wrong(x: int) -> int:
    return x
"""


def _write(tmp_path, name, text):
    path = tmp_path / name
    path.write_text(text, encoding="utf-8")
    return str(path)


def _obligation_statuses(capsys, argv, code):
    assert main(argv) == code
    payload = json.loads(capsys.readouterr().out)
    return [o["status"] for entry in payload for o in entry["obligations"]]


# label, module source, exit code
TABLE = [
    ("VERIFIED", VERIFIED_MODULE, 0),
    ("PARTIALLY VERIFIED", PARTIAL_MODULE, 1),
    ("FAILED", FAILED_MODULE, 1),
]


@pytest.mark.parametrize("label,source,code", TABLE,
                         ids=[row[0] for row in TABLE])
def test_exit_code_for_each_status(tmp_path, capsys, label, source, code):
    """Both commands and both modes agree on the code for one status."""
    path = _write(tmp_path, "case.py", source)
    for command in ("verify-program", "report"):
        for extra in ([], ["--json"]):
            assert main([command, path, *extra]) == code, (label, command, extra)
            capsys.readouterr()


@pytest.mark.parametrize("label,source,code", TABLE,
                         ids=[row[0] for row in TABLE])
def test_the_example_really_has_that_status(tmp_path, capsys, label, source,
                                           code):
    """The table is not just three files that fail: each one is classified."""
    path = _write(tmp_path, "case.py", source)
    statuses = _obligation_statuses(capsys, ["verify-program", path, "--json"], code)
    assert statuses
    if label == "VERIFIED":
        assert all(s == "VERIFIED" for s in statuses)
    elif label == "PARTIALLY VERIFIED":
        # a mix is what makes it partial, and it must still exit non-zero
        assert "FAILED" in statuses and "VERIFIED" in statuses
        assert code != 0
    else:
        assert all(s == "FAILED" for s in statuses)


def test_solver_only_answer_is_not_success(monkeypatch, tmp_path, capsys):
    """A report whose only evidence is a solver answer is UNVERIFIED and
    exits non-zero: a solver answer is never a theorem."""
    import pylean.verification as verification

    def solver_only(fn):
        return VerificationReport(fn.__name__, [
            Obligation("postcondition", BoolVal(True), "UNVERIFIED (solver)")])

    monkeypatch.setattr(verification, "verify_program", solver_only)
    path = _write(tmp_path, "solver.py", VERIFIED_MODULE)
    for command in ("verify-program", "report"):
        for extra in ([], ["--json"]):
            assert main([command, path, *extra]) == 1, (command, extra)
            out = capsys.readouterr().out
            assert "VERIFIED" in out or "verified" in out


def test_solver_obligation_json_names_backend_and_reason(monkeypatch, tmp_path,
                                                        capsys):
    """--json carries the backend and the reason beside the canonical status,
    and the human report names the backend in the status."""
    import pylean.verification as verification

    def solver_only(fn):
        return VerificationReport(fn.__name__, [
            Obligation("postcondition", BoolVal(True), "UNVERIFIED (solver)",
                       detail="no certificate reconstruction",
                       backend="stub",
                       reason="no certificate reconstruction")])

    monkeypatch.setattr(verification, "verify_program", solver_only)
    path = _write(tmp_path, "solver_named.py", VERIFIED_MODULE)

    assert main(["verify-program", path]) == 1
    out = capsys.readouterr().out
    assert "[UNVERIFIED (solver: stub)]" in out
    assert "no certificate reconstruction" in out

    assert main(["verify-program", path, "--json"]) == 1
    payload = json.loads(capsys.readouterr().out)
    obligation = payload[0]["obligations"][0]
    assert obligation["status"] == "UNVERIFIED (solver)"
    assert obligation["backend"] == "stub"
    assert obligation["reason"] == "no certificate reconstruction"


def test_no_contract_functions_is_not_a_failure(tmp_path, capsys):
    """Nothing to verify is exit 0, as documented."""
    path = _write(tmp_path, "plain.py", "def f(x: int) -> int:\n    return x\n")
    assert main(["verify-program", path]) == 0
    assert "no @contract functions found" in capsys.readouterr().out
