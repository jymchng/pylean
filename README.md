<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/logo-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/logo-light.svg">
    <img src="docs/assets/logo-light.svg" alt="PyLean logo" width="128" height="128">
  </picture>
</p>

<h1 align="center">PyLean</h1>

<p align="center">
  <a href="https://github.com/jymchng/pylean/actions/workflows/ci.yml"><img alt="CI" src="https://github.com/jymchng/pylean/actions/workflows/ci.yml/badge.svg"></a>
  <a href="https://github.com/jymchng/pylean/releases"><img alt="Release" src="https://img.shields.io/github/v/release/jymchng/pylean?style=flat-square"></a>
  <a href="LICENSE"><img alt="License: MIT" src="https://img.shields.io/badge/license-MIT-3DA639?style=flat-square"></a>
  <a href="pyproject.toml"><img alt="Python 3.12+" src="https://img.shields.io/badge/python-3.12%2B-3776AB?style=flat-square"></a>
  <a href="pyproject.toml"><img alt="Zero runtime dependencies" src="https://img.shields.io/badge/runtime%20dependencies-0-16A34A?style=flat-square"></a>
  <a href="docs/ARCHITECTURE.md"><img alt="Documentation" src="https://img.shields.io/badge/docs-handbook-4F46E5?style=flat-square"></a>
  <br>
  <a href="docs/ARCHITECTURE.md"><img alt="Trusted kernel" src="https://img.shields.io/badge/kernel-trusted-4F46E5?style=flat-square"></a>
  <a href="docs/DESIGN.md"><img alt="Tactics" src="https://img.shields.io/badge/tactics-proof--producing-4F46E5?style=flat-square"></a>
  <a href="docs/DESIGN.md"><img alt="Program verification" src="https://img.shields.io/badge/verification-contracts%20%2B%20WP-4F46E5?style=flat-square"></a>
  <br>
  <a href="https://github.com/jymchng/pylean/stargazers"><img alt="GitHub stars" src="https://img.shields.io/github/stars/jymchng/pylean?style=flat-square"></a>
  <a href="https://github.com/jymchng/pylean/forks"><img alt="GitHub forks" src="https://img.shields.io/github/forks/jymchng/pylean?style=flat-square"></a>
  <a href="https://github.com/jymchng/pylean/issues"><img alt="Open issues" src="https://img.shields.io/github/issues/jymchng/pylean?style=flat-square"></a>
  <a href="https://github.com/jymchng/pylean/pulls"><img alt="Open pull requests" src="https://img.shields.io/github/issues-pr/jymchng/pylean?style=flat-square"></a>
  <a href="https://github.com/jymchng/pylean/graphs/contributors"><img alt="Contributors" src="https://img.shields.io/github/contributors/jymchng/pylean?style=flat-square"></a>
  <a href="https://github.com/jymchng/pylean/commits/main"><img alt="Last commit" src="https://img.shields.io/github/last-commit/jymchng/pylean?style=flat-square"></a>
  <a href="https://github.com/jymchng/pylean/graphs/commit-activity"><img alt="Commit activity" src="https://img.shields.io/github/commit-activity/m/jymchng/pylean?style=flat-square"></a>
  <a href="https://github.com/jymchng/pylean"><img alt="Repository size" src="https://img.shields.io/github/repo-size/jymchng/pylean?style=flat-square"></a>
</p>

**A Python-native theorem prover, dependent type system, and program verification framework.**

PyLean brings the proof style of Lean 4 into pure Python: a small trusted
kernel that checks every proof, an untrusted layer of tactics and
automation on top, and a verification front end that proves properties of
Python programs. The kernel depends on nothing but the Python standard
library; every tactic, simplifier and solver is fail-closed — a bug in the
automation can only produce a kernel error, never an invalid theorem.

## Features

- **Trusted kernel** — dependent type theory (CIC subset): sorts and
  impredicative `Prop`, universe levels (`max`/`imax` with parameters),
  de Bruijn terms, beta/delta/iota/zeta/eta reduction, definitional
  equality with metavariable support, structural recursion via recursors.
- **Inductive types** — declaration validation, strict-positivity checking
  (negative and nested occurrences rejected), the Coq/Lean singleton rule
  for large elimination, and automatic recursor generation (including
  induction hypotheses for function-typed recursive fields).
- **Proof certificates** — every accepted theorem can be serialised with
  its axiom footprint and kernel version, and re-validated independently;
  version or footprint mismatches are rejected (fail closed).
- **Tactics** — `intro`, `exact`, `assumption`, `apply`, `rfl`,
  `constructor`, `cases`, `induction`, `rewrite`, `have`, `show`,
  `contradiction`, `exfalso`, `trivial`, `split`, `left`, `right`,
  `simp`, `tauto`, `norm_num`.
- **Automation** — theorem-driven simplifier, propositional `tauto`,
  arithmetic normalisation, and bounded proof search (depth-first,
  breadth-first, iterative deepening) that only reports kernel-checked
  proofs.
- **Program verification** — decorate Python functions with
  `@requires` / `@ensures` / `@invariant` contracts, translate their bodies
  to symbolic statements, compute weakest preconditions with loop
  invariants (`# invariant:` comments) and termination variants, and
  discharge the obligations with a pluggable solver registry.
- **Interactive tools** — a REPL with goal rendering, a pretty printer,
  and a CLI (`pylean check`, `prove`, `inspect`, `search`, `normalize`,
  `verify-program`, `report`).

## Installation

PyLean has no runtime dependencies and supports Python 3.12+.

```bash
pip install .            # from a checkout
# or, for development
pip install -e ".[dev]"
```

## Quick start

### The kernel and tactics

```python
from pylean.kernel import Const, Pi, Var, App, level_one
from pylean.stdlib import build_stdlib
from pylean.tactics import ProofRunner, intro, rfl

Nat = Const("Nat")

def eq(a, b):                       # Eq Nat a b  (a propositional equality)
    return App(App(App(Const("Eq", (level_one(),)), Nat), a), b)

stmt = Pi("n", Nat, eq(Var(0), Var(0)))          # forall n : Nat, n = n
runner = ProofRunner(build_stdlib())
term = runner.run("eq_refl", stmt, lambda: (intro(), rfl()))
print(term)                                       # kernel-checked proof term
```

### Command line

```bash
pylean version
pylean normalize "2 + 3 * 4"
pylean check my_theorems.py
pylean verify-program my_module.py --json
pylean interactive
```

### Program verification

```python
from pylean.verification.vc_generator import contract, requires, ensures, verify_program

@contract
@requires(lambda x: x >= 0)
@ensures(lambda x, result: result == x + 1)
def increment(x: int) -> int:
    y = x + 1
    return y

report = verify_program(increment)
print(report.render())          # Result: VERIFIED
```

Loops require an explicit invariant and optionally a termination variant:

```python
from pylean.verification.vc_generator import contract

@contract
def count(n: int) -> int:
    i = 0
    # invariant: i >= 0
    while i < n:  # variant: n - i
        i = i + 1
    return i
```

## Architecture

```
src/pylean/
├── kernel/          trusted core (never trusts any tactic)
│   ├── expressions.py    de Bruijn terms
│   ├── universes.py      level algebra
│   ├── typecheck.py      bidirectional checking
│   ├── conversion.py     definitional equality
│   ├── reduction.py      whnf / normal forms with fuel
│   ├── inductives.py     inductive declarations & recursors
│   ├── recursion.py      structural recursion helpers
│   ├── environment.py    declarations & modules
│   └── certificates.py   proof certificates
├── logic/           builders for the standard logical library
├── stdlib/          Nat, arithmetic, List, propositional connectives
├── tactics/         the interactive proof engine
├── automation/      simp, tauto, arithmetic, proof search, matching
├── elaboration/     metavariables and unification
├── solvers/         pluggable SMT/algebra backends with certificates
├── verification/    contracts, WP calculus, VC generation, discharge
├── frontend/        Python AST translation and diagnostics
├── interactive/     REPL and pretty printing
├── cli/             the pylean command line
└── modules/         module system for environments
```

The trusted/untrusted split is the central design rule: only
`pylean.kernel` decides what is a theorem, and `check_proof` is the final
gate for every tactic, search result and solver answer.

## Testing

```bash
pytest                        # 762 tests
pytest --cov=pylean --cov-report=term   # ~90% line coverage
```

The test suite includes adversarial/fuzz soundness tests (malformed terms
are always rejected with a structured error, never a crash) and
fail-closed tests for certificates, budget-limited search and solver
reconstruction.

## License

MIT — see [LICENSE](LICENSE).
