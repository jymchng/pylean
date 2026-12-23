# Contributing

Thanks for helping PyLean. This is a proof assistant, so a change is
judged by more than "the tests pass": it must preserve the trust
boundary.

## Ground rules

1. **Only the kernel decides what is a theorem.** New tactics,
   automation or solvers must produce proof terms that
   `TypeChecker.check_proof` accepts. Never add a shortcut that admits a
   declaration without a kernel check.
2. **Keep the kernel small and dependency-free.** `src/pylean/kernel/`
   may use the Python standard library and kernel modules only. Do not
   import tactics, automation, solvers or the CLI into it.
3. **Fail closed.** A timeout, exhausted budget or missing certificate is
   a rejection, not an acceptance. Do not weaken a check to make a test
   pass.
4. **No new runtime dependencies.** Optional extras belong behind guarded
   imports and must never affect soundness.
5. **Tests and docs come with the change.** A new tactic needs tests; a
   changed behaviour needs a doc update.

## Setup

Python 3.12 or newer is required.

```bash
git clone https://github.com/jymchng/pylean
cd pylean

# with uv (used in this project's own checks)
uv venv .venv --python 3.12
uv pip install --python .venv/bin/python -e ".[dev]"

# or with pip
python -m venv .venv
. .venv/bin/activate
pip install -e ".[dev]"
```

`.[dev]` installs `pytest`, `pytest-cov` and `ruff`. `sympy` is optional
but enables the solver tests that need it.

## Running tests

```bash
pytest                                  # whole suite
pytest tests/kernel                     # the trusted core only
pytest tests/soundness                  # adversarial / rejection tests
pytest --cov=pylean --cov-report=term    # coverage
```

The examples under `examples/` are part of the suite: `tests/test_examples.py`
runs every example through `examples/run_examples.py`'s own runner, the same
check CI makes in its separate "Examples" step. Run just that file with

```bash
pytest tests/test_examples.py
```

and, while iterating, skip it with `pytest -m 'not examples'` (the marker is
registered in `pyproject.toml`; without `-m` it runs by default).

Without `sympy` installed, six solver tests fail (they import it
directly); the rest of the suite passes. Install it with
`pip install sympy` if you are touching the solver backends.

CI runs the suite on Python 3.12 and 3.13 (see
`.github/workflows/ci.yml`).

### The standard-library census

A few tests read the shape of the standard library - the printer round-trip
covers every declaration and term, the fuzz sweep mutates the theorem proof
terms, and the CLI's `search` counts its matches. Those numbers are **floors**
in one place, `tests/helpers/census.py`, not exact counts inside each test:
adding a theorem keeps every test green without an edit, and removing one
drops below a floor and fails. Raise a floor (with the measured value) when a
landing really grows the library:

```bash
PYTHONPATH=src python -c "from tests.helpers.census import report; report()"
```

## Style

- Follow the surrounding code: PEP 8, 4-space indentation, 79-column
  lines, type hints on public functions and docstrings explaining *why*.
- Keep kernel code total: prefer explicit errors to silent fallbacks.
- No formatter is enforced; `ruff` is available for linting.

## Where things go

| Change | Location |
| --- | --- |
| Term representation, reduction, conversion, typing | `src/pylean/kernel/` |
| New tactic | `src/pylean/tactics/engine.py`, export in `tactics/__init__.py`, tests in `tests/tactics/` |
| Automation (simp, tauto, arithmetic, search) | `src/pylean/automation/` |
| Standard-library lemmas | `src/pylean/stdlib/`, `src/pylean/logic/` |
| Verification of Python programs | `src/pylean/verification/` |
| CLI behaviour | `src/pylean/cli/main.py` |
| Documentation | `docs/`, `README.md` |

## Pull requests

- Keep the change focused and describe what it changes.
- Say explicitly whether the change touches the trusted kernel. Kernel
  changes get a slower review.
- Add or update tests; run the suite locally.
- Update documentation and, for user-visible changes,
  `docs/ROADMAP.md` if it affects a listed gap.
- Use the pull request template.

## Reporting

- Bugs and feature ideas: `.github/ISSUE_TEMPLATE/`.
- Security: [SECURITY.md](SECURITY.md).
- Conduct: [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md).
- Questions: [SUPPORT.md](SUPPORT.md).
