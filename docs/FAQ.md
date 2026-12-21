# FAQ

## What is PyLean?

A theorem prover, dependent type system and program-verification
framework written in Python. It has a small trusted kernel implementing a
subset of the Calculus of Inductive Constructions, tactic-based proving, a
standard library of `Nat`, lists and logic, and a front end that verifies
contract-annotated Python functions.

## Is PyLean a port of Lean 4?

No. It borrows Lean's *proof style* -- dependent types, tactics,
recursors, `simp` -- but it is an independent Python implementation. Do
not expect Lean 4 source compatibility or the same feature set.

## What Python version do I need?

Python 3.12 or newer (`requires-python = ">=3.12"` in `pyproject.toml`).
The kernel uses only the standard library.

## Does PyLean have runtime dependencies?

No. `dependencies = []`. The optional solver backends import `z3` or
`sympy` only if they are installed, and PyLean works without them. The
test extra is `pytest` and `pytest-cov`.

## How do I install it?

From a checkout:

```bash
pip install .
# development
pip install -e ".[dev]"
```

There is no package-index publishing workflow in the repository for
0.9.0; install from the checkout.

## Is the kernel really trusted?

`pylean.kernel` is the trusted computing base. It uses the standard
library and the kernel's own modules; the one cross-package import is
`MetaContext`, so conversion can assign elaboration metavariables. A
proof term with an unassigned metavariable is rejected. See
[trusted_computing_base.md](trusted_computing_base.md).

## Can a buggy tactic prove something false?

A tactic can fail or produce a bad term, but it cannot create a theorem:
`ProofRunner` hands the final term to `TypeChecker.check_proof`. A bug
therefore shows up as a `TacticError` or a `KernelError`, never as an
accepted invalid proof.

## What is a proof certificate?

A serialisable record of a checked theorem: statement, proof term, axiom
footprint, dependencies and the kernel version. `check_certificate`
re-type-checks the term, compares the recorded footprint with the
recomputed one, and rejects certificates from another kernel version.

## Does PyLean use axioms?

The bundled standard library declares none -- for example,
`pylean inspect-axioms Nat.add` prints `Nat.add depends on no axioms`.
The `axiom()` API (and `LogicBuilder.add_axiom`) exists for developments
that need one, and any axiom used by a proof appears in its footprint.

## Does it support general recursion?

No. A definition may not reference itself; recursion must go through a
recursor of an inductive type. The kernel rejects direct self-reference,
which keeps normalisation terminating.

## Is `Prop` impredicative? Are there universe levels?

Yes. Levels are `zero`, `succ`, `max`, `imax` and parameters; Pi
formation uses `imax`, so `Prop` is impredicative. Declarations can be
universe-polymorphic through level parameters.

## What tactics are available?

`intro`, `intros`, `exact`, `assumption`, `apply`, `rfl` (and `refl`),
`constructor`, `exfalso`, `contradiction`, `have`, `show`, `cases`,
`induction`, `rewrite`, `trivial`, `simp`, `tauto`, `norm_num`, `split`,
`left` and `right`.

## What is the difference between `simp`, `tauto` and `norm_num`?

- `simp` rewrites with registered `@simp` lemmas and closes with
  reflexivity or assumption.
- `tauto` searches for an intuitionistic propositional proof, bounded in
  depth.
- `norm_num` evaluates closed natural-number subterms and proves the
  result by reflexivity.

All three produce terms that the kernel checks.

## How does program verification work?

Decorate functions with `@contract`, `@requires`, `@ensures` and
`@invariant`; use `# invariant:` and `# variant:` comments inside loops.
`verify_program` translates the body, computes weakest preconditions,
generates obligations and discharges them. A report is `VERIFIED` only
when every obligation was proved by constant evaluation or kernel-backed
linear `Nat` reasoning. See [DESIGN.md](DESIGN.md).

## Does `verify-program` execute my code?

It imports the target module to find decorated functions, so top-level
module code runs. Contract expressions are translated from their AST and
are not used as evidence by execution. Only point the command at files
you trust.

## Are solver results proofs?

No. A `z3` or `sympy` answer is reported as `UNVERIFIED (solver)` and is
never added to the environment: no backend implements certificate
reconstruction. Solver answers are hints, not theorems.

## Is PyLean production ready?

It is a 0.9.0 beta (the package classifier is *Development Status 4 -
Beta*). The kernel has an adversarial test suite, but the API and the
verification front end may change before 1.0. See
[ROADMAP.md](ROADMAP.md).

## How is it tested?

With `pytest` from the repository root. The suite has 762 tests covering
the kernel, soundness/rejection cases, tactics, automation, elaboration,
the front end, verification, solvers, modules, the REPL and the CLI. Six
solver tests exercise the optional `sympy` backend and need `sympy`
installed; some optional-dependency tests are skipped when it is absent.
See [../CONTRIBUTING.md](../CONTRIBUTING.md).

## Why is it called PyLean?

"Py" for Python, "Lean" for the Lean-style dependent type theory and
tactic workflow it brings to Python. It is not affiliated with the Lean
project.
