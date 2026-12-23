"""``VerificationReport.verified`` is exactly "every obligation is a theorem".

``verified`` decides the CLI exit code and the ``Result:`` line, and several
cards have touched it (partial reports, solver-only evidence, FAILED
obligations), so its meaning is stated here once as an invariant and checked
over every combination of obligation statuses rather than on three examples:

    verified == bool(obligations) and all(o.status == "VERIFIED" for o in obligations)

An empty obligation list is **not** verified: a report with nothing in it
contains no theorem, so there is nothing to have proved. (It renders as
``FAILED (obligations remain unresolved)``, which is the same verdict in the
other words: neither verified nor partially verified.)

The same test checks the rendered ``Result:`` line against both ``verified``
and the counts, because the line is what a reader and a script actually see:

* verified -> ``Result:  VERIFIED``;
* partial -> ``PARTIALLY VERIFIED (<F> failed, <S> solver-only (not theorems))``
  with a zero count omitted, so a FAILED-only partial never mentions a solver
  and a solver-only one always carries the "not theorems" warning;
* otherwise -> ``FAILED (obligations remain unresolved)``.
"""

import itertools

from pylean.verification.semantics import BoolVal
from pylean.verification.vc_generator import Obligation, VerificationReport

STATUSES = ["VERIFIED", "FAILED", "UNVERIFIED (solver)"]

# Every list of up to four obligations over the three statuses: the empty one,
# the three singletons, then every mixture that can make a report partial.
COMBINATIONS = [combo
                for length in range(0, 5)
                for combo in itertools.product(STATUSES, repeat=length)]


def _report(statuses):
    return VerificationReport(
        function="f",
        obligations=[Obligation(kind="postcondition", formula=BoolVal(True),
                                status=status)
                     for status in statuses])


def _result_line(report):
    """The Result line: the last line of a report with no axioms."""
    return report.render().splitlines()[-1]


def test_the_combination_set_is_the_whole_grid():
    # 1 empty + 3 + 9 + 27 + 81.
    assert len(COMBINATIONS) == 121


def test_verified_is_every_obligation_a_theorem():
    for combo in COMBINATIONS:
        report = _report(combo)
        want = len(combo) > 0 and all(s == "VERIFIED" for s in combo)
        assert report.verified is want, combo


def test_the_result_line_agrees_with_verified_and_the_counts():
    for combo in COMBINATIONS:
        report = _report(combo)
        line = _result_line(report)
        failed = combo.count("FAILED")
        solver = combo.count("UNVERIFIED (solver)")

        if report.verified:
            assert line == "Result:  VERIFIED", combo
            continue
        if report.partially_verified:
            assert line.startswith("Result:  PARTIALLY VERIFIED ("), combo
            if failed:
                assert "%d failed" % failed in line, combo
            else:
                assert "failed" not in line, combo
            if solver:
                assert "%d solver-only (not theorems)" % solver in line, combo
            else:
                assert "solver" not in line, combo
            continue
        assert line == "Result:  FAILED (obligations remain unresolved)", combo


def test_a_failed_obligation_is_never_reported_as_verified():
    """The one direction that must never break, named on its own."""
    for combo in COMBINATIONS:
        if "FAILED" in combo:
            assert not _report(combo).verified, combo
