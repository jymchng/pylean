"""The human verification report is pinned by a golden.

``VerificationReport.render()`` is what a person reads, and its shape has
changed repeatedly - line attribution, solver reasons, source lines, the
stable obligation order - with nothing holding the exact text. A change was
therefore only noticed when somebody complained about it.

Each case below is a report built from the dataclasses (no solver, no
analyzer, no file I/O beyond the fixture) and rendered, and the result is
compared with a committed fixture byte for byte. That comparison is the whole
test: one changed word - in the header, in an indentation, in a status label -
makes the two texts differ.

Regenerating a golden is deliberate and never silent: run

    PYLEAN_UPDATE_GOLDEN=1 PYTHONPATH=src python -m pytest tests/cli/test_report_golden.py

which rewrites every fixture from the current renderer and then *skips* each
case, so the run reports that it rewrote them instead of passing quietly.
Review the diff (``git diff tests/cli/golden``), then re-run without the
variable to check it.
"""

import os
from pathlib import Path

import pytest

from pylean.verification.semantics import (
    And,
    BoolVal,
    Eq,
    Implies,
    IntVal,
    Le,
    Lt,
    Var,
)
from pylean.verification.vc_generator import Obligation, VerificationReport

GOLDEN_DIR = Path(__file__).resolve().parent / "golden"

# Setting this to a non-empty value rewrites the fixtures instead of comparing.
UPDATE_ENV = "PYLEAN_UPDATE_GOLDEN"

# The file the partial case is rendered against: render(source) prints the
# text of a FAILED obligation's line, and line 3 is the `while`.
PARTIAL_SOURCE = [
    "fn bad_loop(n: i32) -> i32 {",
    "    let mut i = 0",
    "    while i < n {",
    "        if i == 1 { break }",
    "        i = i + 1",
    "    }",
    "    return i",
    "}",
]


def _verified_report() -> VerificationReport:
    return VerificationReport(
        function="increment",
        obligations=[
            Obligation(
                kind="postcondition",
                formula=Implies(Le(IntVal(0), Var("x")),
                                Eq(Var("x") + IntVal(1), Var("x") + IntVal(1))),
                status="VERIFIED",
                detail="linear identity over Nat (kernel-checked)",
            ),
        ],
    )


def _partial_loop_report() -> VerificationReport:
    """One FAILED loop obligation (with its source line) and one VERIFIED one."""
    return VerificationReport(
        function="bad_loop",
        obligations=[
            Obligation(
                kind="loop invariant initialization (line 3)",
                formula=Implies(Le(IntVal(0), Var("n")), BoolVal(True)),
                status="VERIFIED",
                detail="linear identity over Nat (kernel-checked)",
            ),
            Obligation(
                kind="loop invariant preservation (line 3)",
                formula=Implies(And(Le(IntVal(0), Var("i!1")),
                                    Lt(Var("i!1"), Var("n"))),
                                Le(IntVal(0), Var("i!1"))),
                status="FAILED",
                detail="not discharged automatically (a manual proof or a "
                       "trusted certificate is required)",
            ),
            Obligation(
                kind="postcondition",
                formula=Implies(Le(IntVal(0), Var("n")),
                                Implies(Eq(Var("i!1"), IntVal(0)),
                                        Eq(Var("i!1"), IntVal(0)))),
                status="VERIFIED",
                detail="linear identity over Nat (kernel-checked)",
            ),
        ],
    )


def _solver_report() -> VerificationReport:
    """Solver answers are never theorems: both obligations are solver-only."""
    return VerificationReport(
        function="count",
        obligations=[
            Obligation(
                kind="loop exit (line 7)",
                formula=Implies(And(Le(IntVal(0), Var("i!1")),
                                    Lt(Var("n"), Var("i!1"))),
                                Eq(Var("i!1"), Var("n"))),
                status="UNVERIFIED (solver)",
                backend="z3",
                reason="a solver answer is not a proof",
            ),
            Obligation(
                kind="postcondition",
                formula=Implies(Le(IntVal(0), Var("n")),
                                Le(IntVal(0), Var("n"))),
                status="UNVERIFIED (solver)",
                backend="sympy",
                reason="a solver answer is not a proof",
            ),
        ],
    )


CASES = [
    ("report_verified.txt", _verified_report, None),
    ("report_partial_loop.txt", _partial_loop_report, PARTIAL_SOURCE),
    ("report_solver.txt", _solver_report, None),
]


@pytest.mark.parametrize("name,build,source", CASES,
                         ids=[name[:-4] for name, _, _ in CASES])
def test_render_matches_the_golden(name, build, source):
    """The rendered report is the committed text, byte for byte."""
    text = build().render(source) + "\n"
    path = GOLDEN_DIR / name
    if os.environ.get(UPDATE_ENV):
        GOLDEN_DIR.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        pytest.skip("rewrote %s from the current renderer; unset %s and re-run"
                    % (path, UPDATE_ENV))
    if not path.is_file():
        pytest.fail("the golden %s is missing; regenerate it with %s=1"
                    % (path, UPDATE_ENV))
    want = path.read_text(encoding="utf-8")
    assert text == want, (
        "the rendered report changed.\n--- golden\n%s--- rendered\n%s"
        % (want, text))


def test_the_partial_message_names_which_kind_is_partial():
    """A FAILED obligation and a solver-only one are different kinds of
    partial, and the message must not describe one as the other."""
    true = BoolVal(True)

    def report(*statuses):
        return VerificationReport(
            function="f",
            obligations=[Obligation(kind="postcondition", formula=true,
                                    status=st) for st in statuses])

    failed = report("VERIFIED", "FAILED").render().splitlines()[-1]
    assert failed == "Result:  PARTIALLY VERIFIED (1 failed)"
    assert "solver" not in failed

    solver = report("UNVERIFIED (solver)",
                    "UNVERIFIED (solver)").render().splitlines()[-1]
    assert solver == ("Result:  PARTIALLY VERIFIED "
                      "(2 solver-only (not theorems))")

    both = report("UNVERIFIED (solver)", "FAILED").render().splitlines()[-1]
    assert both == ("Result:  PARTIALLY VERIFIED "
                    "(1 failed, 1 solver-only (not theorems))")

    # Nothing solver-checked and nothing discharged: not a partial report at
    # all, so the FAILED wording is the one printed.
    all_failed = report("FAILED", "FAILED").render().splitlines()[-1]
    assert all_failed == "Result:  FAILED (obligations remain unresolved)"
