# PyLean examples

Runnable demonstrations of what PyLean actually does, in two clearly
separated tracks:

- **Theorem proving** (`theorems/`) -- statements, proofs and certificates
  checked by the trusted kernel.
- **Regular engineering** (`engineering/`) -- contracts and verification of
  ordinary Python functions, including the cases the verifier honestly
  cannot discharge.

Every example is a standalone Python file with a docstring describing what
it demonstrates and its expected outcome. All of them are deterministic (no
timing, randomness or network).

## Requirements

Python 3.12+ and PyLean itself:

```bash
pip install -e .          # from the repository root
```

No runtime dependencies are needed. One engineering example queries the
optional `sympy` solver backend when it is installed and falls back to the
default discharger when it is not.

Run everything at once:

```bash
python examples/run_examples.py
```

`run_examples.py` executes each file in its own subprocess and exits non-zero
if any example fails; CI runs it on every push.

---

## Track 1: theorem proving (`examples/theorems/`)

| Example | What it shows | Run |
| --- | --- | --- |
| `01_implication.py` | Reflexivity and transitivity of implication proved with `intro`, `assumption` and an `exact` proof term. | `python examples/theorems/01_implication.py` |
| `02_conjunction.py` | `And` introduction with `split`, elimination through `And.rec`-based lemmas, and commutativity as a hand-built term. | `python examples/theorems/02_conjunction.py` |
| `03_disjunction.py` | `Or` introduction with `left`/`right` and elimination with an `or_elim` term. | `python examples/theorems/03_disjunction.py` |
| `04_induction.py` | `induction` on `Nat` (the generated `Nat.rec`) closed by `simp`, twice. | `python examples/theorems/04_induction.py` |
| `05_rewrite.py` | `have` a lemma, then `rewrite` it into the goal left-to-right and right-to-left. | `python examples/theorems/05_rewrite.py` |
| `06_tauto.py` | The bounded `tauto` search proves two propositional tautologies. | `python examples/theorems/06_tauto.py` |
| `07_norm_num.py` | `norm_num` closes closed `Nat` arithmetic (`2 + 3 = 5`, `2 * 3 = 6`) by computation. | `python examples/theorems/07_norm_num.py` |
| `08_certificates.py` | Serialise a proof certificate with its axiom footprint, re-validate it, and watch tampered/stale certificates get rejected. | `python examples/theorems/08_certificates.py` |
| `09_custom_inductive.py` | Declare a custom inductive `Colour`, then define `Colour.to_nat` by its generated recursor and prove equations by `rfl`. | `python examples/theorems/09_custom_inductive.py` |
| `10_frontend_api.py` | The user-facing `@theorem` / `@prove` front end, checked through the CLI module loader. | `pylean check examples/theorems/10_frontend_api.py` |

## Track 2: regular engineering (`examples/engineering/`)

| Example | What it shows | Run |
| --- | --- | --- |
| `01_basic_contract.py` | `@requires` / `@ensures` on a function and a fully verified weakest-precondition obligation. | `python examples/engineering/01_basic_contract.py` |
| `02_contract_composition.py` | Stacked preconditions, SSA renaming in obligations, and a second contract function. | `python examples/engineering/02_contract_composition.py` |
| `03_honest_failure.py` | A partially verified function (division safety FAILED, postcondition VERIFIED) and a wrong postcondition that is rejected. | `python examples/engineering/03_honest_failure.py` |
| `04_loop_invariant.py` | A loop with `# invariant:` comments and a `# variant:`, the generated obligations, and the refusal to verify a loop without an invariant. | `python examples/engineering/04_loop_invariant.py` |
| `05_data_structure_invariant.py` | A bounded-buffer invariant: `@invariant` on verified push/pop/size contracts plus capacity loop-invariant obligations. | `python examples/engineering/05_data_structure_invariant.py` |
| `06_solver_vs_unproved.py` | The trust policy: a solver-backed obligation is UNVERIFIED (solver), never a theorem; an unprovable one stays FAILED. | `python examples/engineering/06_solver_vs_unproved.py` |
| `07_cli_end_to_end.py` | The real CLI on itself: `pylean verify-program` and `pylean report --json`, including exit codes. | `python examples/engineering/07_cli_end_to_end.py` |

---

## Reading the output

- A theorem example prints `proved NAME : <proof term>` only after the
  kernel has accepted the term; a rejection raises an exception and the
  process exits non-zero.
- A verification report lists one line per obligation with a status:
  `VERIFIED` (kernel-backed), `UNVERIFIED (solver)` (evidence only -- never
  a theorem) or `FAILED`. `Result:` summarises: `VERIFIED`,
  `PARTIALLY VERIFIED` or `FAILED`.
- `examples/theorems/10_frontend_api.py` starts with a `# RUN:` directive;
  `run_examples.py` uses it to invoke `pylean check` instead of `python`.
