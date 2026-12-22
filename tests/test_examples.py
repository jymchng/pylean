"""The examples suite, run by pytest instead of only by CI.

``examples/run_examples.py`` is a CI step of its own, so a broken example used
to be caught only after the test suite - and never locally, because ``pytest``
did not run it. This test calls the runner's own entry point over every
example, so the same check happens in the suite a developer runs.

It carries the ``examples`` marker so it can be skipped while iterating
(``pytest -m 'not examples'``); it runs by default because no marker
expression is applied unless one is given on the command line.
"""

import importlib.util
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]


def _runner():
    """Import examples/run_examples.py by path (examples/ is not a package)."""
    path = ROOT / "examples" / "run_examples.py"
    spec = importlib.util.spec_from_file_location("run_examples", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@pytest.mark.examples
def test_every_example_passes(capsys):
    """Every example exits 0, as the CI step requires."""
    runner = _runner()
    assert runner.main(["--quiet"]) == 0, (
        "examples/run_examples.py reported a failure:\n"
        + "".join(capsys.readouterr()))
    assert "0 failure(s)" in capsys.readouterr().out


@pytest.mark.examples
def test_the_runner_collects_both_tracks():
    """The sweep above cannot pass vacuously over an empty example list."""
    runner = _runner()
    files = [p.relative_to(runner.ROOT).as_posix() for p in runner.collect()]
    assert len(files) >= 17
    for expected in ("examples/theorems/04_induction.py",
                     "examples/engineering/01_basic_contract.py"):
        assert expected in files
