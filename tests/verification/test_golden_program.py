"""The golden example: every modelled statement form, in one function.

``golden_program.golden`` composes every statement form
``verification/vc_generator.py`` translates - if/else, while (+else), for
range, break/continue, match, try/except, assert, augmented assignment - with
a true contract, and verifies completely.  ``companion`` changes one line so
exactly one obligation fails.

Two checks keep it a golden:

* the example's statement forms are compared with the front end's own set,
  read from ``_BodyTranslator.translate_stmt``'s source, so adding a modelled
  form without extending the example fails here (and ``MODELLED_STATEMENTS``
  is the one list both checks go through);
* the obligation kinds of both programs are pinned, so a new obligation kind
  appearing in the example is a visible change, not a silent extra.
"""

import ast
import inspect
import re

import pytest

from pylean.verification import verify_program
from pylean.verification.vc_generator import _BodyTranslator

from golden_program import companion, golden

# Every statement form the front end models.  It is compared with the forms
# `translate_stmt` actually names, so it cannot go stale quietly.
MODELLED_STATEMENTS = (
    "Assign",
    "AugAssign",
    "If",
    "Assert",
    "Break",
    "Continue",
    "While",
    "For",
    "Match",
    "Try",
    "Expr",
    "Raise",
    "Return",
)

GOLDEN_OBLIGATIONS = [
    "loop invariant initialization (line 10)",
    "loop invariant preservation (line 10)",
    "loop exit (line 10)",
    "loop invariant initialization (line 21)",
    "loop invariant preservation (line 21)",
    "loop exit (line 21)",
    "division safety",
    "postcondition",
    "exception path (ValueError)",
]


def _front_end_statement_forms():
    """The ``pyast.<Name>`` statement classes ``translate_stmt`` checks."""
    source = inspect.getsource(_BodyTranslator.translate_stmt)
    return set(re.findall(r"isinstance\(s, pyast\.([A-Z][A-Za-z]*)", source))


def _used_statement_forms(fn):
    """The Python statement classes a function's source uses."""
    tree = ast.parse(inspect.getsource(fn))
    return {type(node).__name__ for node in ast.walk(tree)
            if isinstance(node, ast.stmt)}


def test_the_list_is_the_front_ends():
    """MODELLED_STATEMENTS is exactly what translate_stmt handles."""
    assert _front_end_statement_forms() == set(MODELLED_STATEMENTS)


def test_the_golden_example_uses_every_form():
    """The example is the integration test: no modelled form is missing."""
    missing = set(MODELLED_STATEMENTS) - _used_statement_forms(golden)
    assert missing == set()


def test_the_golden_program_verifies():
    """Every obligation of the golden program is VERIFIED."""
    report = verify_program(golden)
    assert report.verified is True
    assert [o.kind for o in report.obligations] == GOLDEN_OBLIGATIONS
    assert all(o.status == "VERIFIED" for o in report.obligations)


def test_the_companion_fails_attributably():
    """One line changed (`@requires d > 0` -> `d >= 0`): the obligations that
    read the weakened fact fail, and they are named.

    The postcondition is the deliberate one. The two loop exits fail with it
    because a loop's exit obligation is stated over the continuation
    (`I and not C -> wp(rest)`), so anything the rest of the function cannot
    prove shows up there too - a "exactly one" assertion is not attainable for
    a change after the loops, and pretending otherwise would mean dropping the
    exit obligations from the report.
    """
    report = verify_program(companion)
    assert report.verified is False
    failed = [o.kind for o in report.obligations if o.status != "VERIFIED"]
    assert failed == ["loop exit (line 10)", "loop exit (line 21)",
                      "postcondition"]
    # every other obligation is still proved
    assert len(report.obligations) == len(GOLDEN_OBLIGATIONS)
