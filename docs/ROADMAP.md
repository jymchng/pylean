# Roadmap

No dates: this is a small project and the list below records what exists
and what does not, not a schedule. Items marked **delivered** can be
checked against the code in this repository.

## Delivered in 0.9.0

- **Kernel** -- dependent type theory with sorts and impredicative
  `Prop`, universe levels (`max`/`imax` with parameters), de Bruijn
  terms, beta/delta/iota/zeta reduction (eta in conversion), definitional
  equality with metavariables, bidirectional type checking
  (`src/pylean/kernel/`).
- **Inductive types** -- declaration validation, strict-positivity
  checking, the singleton rule for large elimination, automatic recursor
  generation (`kernel/inductives.py`).
- **Termination by construction** -- no general fixpoint; direct
  self-reference is rejected and recursion goes through recursors
  (`kernel/recursion.py`).
- **Proof certificates** -- serialisable certificates with axiom
  footprint and kernel version, independently re-checkable
  (`kernel/certificates.py`).
- **Standard library** -- `Nat`, arithmetic and order, `Bool`, equality,
  logic, lists (`src/pylean/stdlib/`, `src/pylean/logic/`).
- **Tactics** -- 22 tactic entry points (`intro` through `right`, including `intros` and `refl`) in
  `src/pylean/tactics/engine.py`.
- **Automation** -- theorem-driven `simp`, propositional `tauto`,
  arithmetic `norm_num`, and bounded proof search with DFS/BFS/iterative
  deepening (`src/pylean/automation/`).
- **Elaboration** -- metavariables with occurs check and first-order /
  Miller-pattern unification (`src/pylean/elaboration/`).
- **Program verification** -- contracts, symbolic semantics, weakest
  preconditions, loop invariants and variants, safety obligations, and a
  discharger that only labels kernel-backed results `VERIFIED`
  (`src/pylean/verification/`).
- **Tools** -- Python AST front end with diagnostics, module manager,
  REPL, pretty printer and the `pylean` CLI with ten subcommands
  (`src/pylean/frontend/`, `modules/`, `interactive/`, `cli/`).
- **Tests** -- 762 tests across kernel, soundness, tactics, automation,
  elaboration, frontend, verification, solvers, modules, interactive and
  CLI. Measured coverage of the suite excluding the solver tests is 87%
  (5398 statements, 677 missed).
- **Docs and CI** -- this documentation set, issue/PR templates and a
  GitHub Actions workflow for Python 3.12 and 3.13.

## Known gaps

These are limitations visible in the code today, not promises.

- **Solver certificate reconstruction is only the reflexivity slice.**
  A `z3` or `sympy` answer is `UNVERIFIED (solver)` unless the kernel can
  close the goal itself: an `unsat` answer triggers a `Nat`-fragment
  translation proved by `Eq.refl` and checked with
  `TypeChecker.check_proof`, which is what makes that one case
  `VERIFIED` (`src/pylean/verification/discharge.py`). No backend
  produces a certificate of its own yet
  (`src/pylean/solvers/certificate.py`), so a goal the kernel cannot
  decide stays unverified however sure the solver is.
- **No general recursion.** Only structural recursion through recursors is
  expressible (`kernel/recursion.py`).
- **Unification is limited to the pattern fragment** and first-order
  spines; other higher-order problems fail rather than guess
  (`elaboration/unification.py`).
- **Optional backends are not bundled.** `z3` and `sympy` must be
  installed separately; the solver tests that exercise `sympy` skip when
  it is missing. PyLean itself has zero runtime dependencies.
- **The verification front end covers a Python subset.** Obligations
  outside closed arithmetic and linear `Nat` reasoning stay `FAILED`
  unless an external solver answers -- and solver answers are not
  proofs.
- **No hosted documentation site or editor/LSP integration.** Docs live in
  the repository and the REPL is a terminal interface.
- **CI is Linux-only** (GitHub Actions, Python 3.12 and 3.13).
- **Performance has a baseline, not a target.** Pure-Python checking is
  governed by fuel and budget limits. `scripts/bench.py` measures kernel
  type checking of the standard-library proofs and of a generated proof;
  the recorded baseline (4-vCPU shared Linux box, Python 3.12,
  `--repeats 9`) is a median of **8.1 ms** for the 24 stdlib proof terms
  (min 7.5, max 9.4) and **3.6 ms** for an 80-step generated `eq_trans`
  chain (min 3.6, max 4.3). Reproduce with `python scripts/bench.py`;
  `--ceiling-ms N` makes it exit non-zero above a ceiling so CI can gate
  on it.

## Possible next steps (unscheduled)

- Certificate reconstruction for at least one solver backend, so a
  solver answer can become a kernel proof.
- More automation lemmas and a larger `simp` set in the standard library.
- Machine-readable output for `check` and `prove`.
- More verified-Python constructs in the verification front end
  (additional statement forms and richer arithmetic discharge).
- Packaging and release automation, including a documentation site.
- Broader platform testing if contributors want it.

## Getting involved

Issues and pull requests are welcome. See
[../CONTRIBUTING.md](../CONTRIBUTING.md) for setup, the trust-boundary
rules and what a good change looks like.
