# Trusted computing base

PyLean's trusted computing base (TCB) is small on purpose: the kernel
package, the Python runtime it runs on, and the version constant used by
certificates. Everything else is untrusted glue.

## What is in the TCB

```
src/pylean/kernel/
├── expressions.py     term datatypes
├── universes.py       level algebra
├── substitution.py    de Bruijn lifting and substitution
├── context.py         local contexts
├── environment.py     declaration store
├── errors.py          KernelError and its structured data
├── reduction.py       beta/delta/iota/zeta
├── conversion.py      definitional equality
├── typecheck.py       bidirectional typing, final gate
├── inductives.py      inductive declarations and recursors
├── recursion.py       rejects direct self-reference
├── certificates.py    certificate re-validation
└── __init__.py        the public kernel surface
src/pylean/version.py  KERNEL_VERSION
```

The kernel imports the Python standard library and other kernel modules.
The only cross-package import is
`pylean.elaboration.metavariables.MetaContext`, which conversion and type
checking use to assign metavariables during elaboration. That module is data-only
(assignment tables and an occurs check) and is not able to declare a
theorem. A proof term containing an unassigned metavariable is rejected by
the kernel.

## What is not in the TCB

- `tactics/`, `automation/`, `elaboration/` (except the `MetaContext`
  data structure), `solvers/`, `verification/`, `frontend/`,
  `interactive/`, `modules/`, `cli/`, `api.py`, `logic/` and `stdlib/`
  are all untrusted. They may produce terms; they may not accept them.
- Optional solver backends (`z3`, `sympy`) are outside the TCB and their
  answers never become theorems.

## What the kernel checks

- every application: the function has a `Pi` type and the argument matches
  the domain;
- every lambda and `Pi`: the domain is a type and the body is checked under
  the extended context;
- constants: declared, with the right number of universe levels;
- recursors: the elimination universe is allowed by the inductive's sort
  and `large_elim` flag;
- inductive declarations: constructor types, strict positivity, `Prop`
  discipline, and that the generated recursor type is well typed;
- proof terms: `check_proof(term, proposition)` is the final gate;
- certificates: kernel version, proof term, and axiom footprint.

## Assumptions

The kernel is correct *relative to*:

1. the Python interpreter and standard library;
2. the mathematical consistency of the CIC subset it implements (as with
   any proof assistant, a kernel bug or a flawed theory rule would be a
   soundness bug);
3. the environment it is given: constants are trusted as declared, and an
   `AxiomDecl` is by construction unproved -- that is why axioms are
   explicit and tracked.

## Fail-closed mechanisms

- Reduction fuel (`DEFAULT_FUEL = 200_000`) and conversion budget
  (`DEFAULT_BUDGET = 100_000`) turn runaway work into errors or "not
  equal".
- Unassigned metavariables are rejected.
- `Prop` inductives without large elimination cannot eliminate into
  `Type`.
- Direct self-reference is rejected, so delta-unfolding cannot diverge.
- Certificates from another kernel version, or with a mismatched axiom
  footprint, are rejected.
- Solver answers are never admitted.

## Auditing

- Read `src/pylean/kernel/` -- it is intentionally the smallest part of the
  codebase.
- Check the import graph: `grep -rn "^from pylean" src/pylean/kernel/`.
- Run the soundness tests: `pytest tests/soundness`.
- Inspect a theorem's footprint: `pylean inspect-axioms NAME`.

## Reporting

If you believe you have found a soundness bug (a term the kernel accepts
that should be rejected), see [../SECURITY.md](../SECURITY.md).
