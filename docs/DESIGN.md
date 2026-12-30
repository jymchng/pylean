# Design

This document explains *why* PyLean is built the way it is: the term
representation, the typing and reduction rules, inductive types, proof
certificates, the tactic engine, automation, and the program-verification
front end. The module-level map is in [ARCHITECTURE.md](ARCHITECTURE.md),
whose kernel section carries the capability table - what the kernel supports,
partially supports or rejects, each row pinned by a test; the rule listing is
in [type_theory.md](type_theory.md).

## Design goals

1. **One trusted decision point.** The kernel type checker is the only
   component allowed to accept a theorem. Tactics, search and solvers are
   conveniences that produce candidate proof terms.
2. **Fail closed.** Every bounded resource (fuel, conversion budget,
   search limits, solver answers) fails towards *rejection*, never
   towards acceptance.
3. **No hidden assumptions.** Axioms are explicit `AxiomDecl`s in the
   environment and are visible in a theorem's axiom footprint.
4. **Zero runtime dependencies.** The kernel and the whole package use
   only the Python standard library; optional solver backends are
   guarded imports.
5. **Proofs are data.** A checked theorem can be exported as a
   certificate and re-validated independently.

## Terms and binders

Kernel terms are an immutable algebraic datatype
(`kernel/expressions.py`):

```
e ::= Sort l | Var i | Const c ls | App f a | Lam x A b | Pi x A B | Let x A v b | Meta m
```

Bound variables use **de Bruijn indices**: `Var(0)` is the innermost
binder, `Var(1)` the next one out. Alpha-equivalence is therefore
structural equality, and substitution needs no name avoidance -- only
correct lifting. `LocalContext` is innermost-first; pushing a binder
lifts the types and values already in the context
(`kernel/context.py`), which is the classic de Bruijn pitfall handled in
one place.

`BinderInfo` (`DEFAULT`, `IMPLICIT`, `STRICT_IMPLICIT`, `INST_IMPLICIT`)
carries presentation information for the elaborator and pretty printer.
It does not affect typing.

`Meta` is an elaboration metavariable. The kernel rejects an unassigned
`Meta`; a metavariable-aware `MetaContext` may assign it during
conversion, but the final proof term must be meta-free.

## Universes

`Sort l` is a universe. Levels (`kernel/universes.py`) are built from:

- `zero` -- `Prop`, the impredicative universe of propositions;
- `succ l`;
- `max l1 l2`;
- `imax l1 l2` -- the dependent maximum, with `imax l zero = zero` and
  `imax l (succ m) = max l (succ m)`;
- `param name` -- a universe parameter bound by a declaration.

`Prop` is `Sort 0` and `Type` is `Sort 1`. Pi formation returns
`Sort (imax l1 l2)`, which is exactly what makes `Prop` impredicative:
a `Pi` whose codomain is a proposition is itself a proposition,
regardless of the domain's universe. Levels are normalised and compared
structurally; declarations may be universe-polymorphic through `param`.

## Typing

`TypeChecker` (`kernel/typecheck.py`) is bidirectional:

- `infer(e, ctx)` computes a type for `Sort`, `Var`, `Const`, `Lam`,
  `Pi`, `App`, `Let` and (assigned) `Meta`;
- `check(e, expected, ctx)` compares inferred and expected types up to
  definitional equality, with a special case for a lambda checked against
  a `Pi` (better errors, and the expected codomain is already in the
  lambda body's scope);
- `ensure_type(e, ctx)` checks that `e` is a type and returns its level;
- `check_proof(term, prop)` is the final gate;
- `check_declaration(decl)` validates definitions, theorems and axioms
  before they enter the environment.

A `KernelError` carries a kind (`type`, `application`, `scope`,
`universe`, `meta`, `unknown-constant`, ...), the offending expression,
expected and actual types, and the local context, so failures are
structured rather than stringly-typed.

## Reduction and definitional equality

`Reducer` (`kernel/reduction.py`) implements:

| Rule | Step |
| --- | --- |
| beta | `(fun x => b) a` -> `b[a/x]` |
| delta | a reducible constant unfolds to its definition |
| zeta | `let x := v in b` -> `b[v/x]` |
| iota | `rec ... (ctor ...)` -> the matching minor premise applied to the fields (recursive fields get recursive calls) |

Eta is handled by the converter, which extends definitional equality with
eta for lambdas, universe-aware comparison of sorts and constants,
metavariable assignment, and congruence for applications and Pis
(`kernel/conversion.py`).

Every reduction step consumes fuel (`DEFAULT_FUEL = 200_000`) and every
conversion step consumes budget (`DEFAULT_BUDGET = 100_000`). Exhaustion
raises `ReductionError` or reports "not equal". Both defaults can be
raised by callers, but never silently ignored.

## Inductive types

`declare_inductive` (`kernel/inductives.py`) validates a declaration and
generates its constructors and recursor:

- **Sort validation.** Parameters and indices are checked, and the
  inductive's sort is explicit (as in Lean/Coq).
- **Strict positivity.** The inductive may occur only in strictly
  positive positions of constructor fields. Negative occurrences are
  rejected, and nested occurrences (an inductive appearing as an argument
  to another type constructor in a field) are rejected too
  (`PositiveOccurrenceError`).
- **Prop discipline.** For a `Prop`-sorted inductive every constructor
  field must itself be a proof (live in `Prop`).
- **Singleton elimination / large elimination.** A proposition may
  eliminate into a larger sort only under the Coq/Lean singleton rule;
  data inductives may always eliminate into any universe.
- **Recursors.** The recursor type is generated from the constructor
  telescope, including induction hypotheses for function-typed recursive
  fields.

Termination is by construction. PyLean has no general fixpoint: a
definition may not reference its own name (`kernel/recursion.py` rejects
it), so recursion must be expressed through a recursor. The iota rule
only fires when the major premise is a constructor application, which
strictly decreases the term. This is why the normaliser terminates.

## Proof certificates

A `ProofCertificate` (`kernel/certificates.py`) records:

```
name, statement, proof_term, axioms, kernel_version,
dependencies, check_steps, check_time_ms
```

`make_certificate` kernel-checks the proof term and computes the
transitive axiom footprint and dependency set from the term itself --
not from what the caller claims. `check_certificate` independently:

1. rejects a certificate produced by a different `KERNEL_VERSION`;
2. re-type-checks the proof term against the statement;
3. recomputes the axiom footprint and rejects any mismatch.

Certificates are therefore safe to cache: a stale or tampered certificate
cannot bypass the kernel.

## Tactics

`tactics/engine.py` implements the proof engine:

- A `Goal` is a metavariable, a local context and a target type.
- `ProofState` holds the goal list and the `MetaContext`.
- Tactics assign metavariables by building terms; `intro` and `apply`
  create new goals for the remaining premises.
- `cases` and `induction` eliminate a hypothesis through the inductive's
  recursor.
- `rewrite` replaces a subterm using a proved equality.
- `ProofRunner.run` checks the completed proof term with the kernel.

No tactic is trusted. A tactic bug surfaces as a `TacticError` or a
kernel rejection; it cannot create a theorem.

## Automation

Automation is deliberately layered on top of the same proof-term
discipline:

- **`simp`** (`automation/simplifier.py`) applies registered `@simp`
  lemmas as proof-producing rewrites. Symmetric lemmas such as
  commutativity are only applied when they reduce the term order - compared
  on the *instantiated* equation, so `mul_comm` cannot rewrite `b * a` back
  to `a * b` forever - which prevents rewrite loops. A goal that is already
  reflexive (or a hypothesis) is closed before any lemma is tried, so a
  rewrite cannot move an answer away. The default lemma set is
  `SIMPLE_SIMP_LEMMAS` in that module: `add_zero`, `zero_add`, `mul_zero`,
  `zero_mul`, `mul_one`, `one_mul`, `mul_succ`, `add_succ`, `add_assoc`,
  `add_right_comm`, `mul_assoc`, `left_distrib`, `right_distrib`, and the
  ordered `add_comm` / `mul_comm`. Each is a kernel-checked, axiom-free
  theorem of the standard library (`stdlib/nat.py`). The list is put into a canonical priority order
  (`ordered_lemmas`) before it is applied, so the same lemma set hands the
  same normal form and the same closed/open verdict to the goal however it
  was assembled; `tests/automation/test_simp_determinism.py` pins that by
  simplifying each goal under the default order and a fixed-seed shuffle.
  The set also carries the order lemmas `le_refl`, `le_succ`, `zero_le`,
  `le_step`, `le_trans` and `le_antisymm`: `Nat.le` is its own inductive, so
  those are propositions rather than equations and are closing rules, not
  rewrites - `_try_close_lemma` matches a lemma's conclusion against the goal
  and fills the remaining arguments from the local hypotheses (`le_trans` is
  what closes a goal like `x <= y -> y <= z -> x <= z`). `le_antisymm`
  (`a <= b -> b <= a -> a = b`) is the one whose conclusion is an *equation*:
  it is what turns an order goal into an equality goal, the shape most loop
  invariants end in, and it closes `a = b` from the two order hypotheses.
  A goal that is not true stays open; `tests/automation/test_simp_order.py`
  pins each closure, the negative goals, and that the order lemmas are
  axiom-free, and `tests/automation/test_simp_antisymm.py` pins antisymmetry
  specifically - the goal closes with the lemma in the set and stays open
  without it, and a one-sided or unrelated pair of hypotheses stays open.
  The set also carries the `Nat.sub` lemmas `sub_zero`, `sub_succ` and
  `succ_sub_one` from the reconstruction. All three are `rfl` theorems and
  `Nat.sub` reduces on its second argument, so they add no power the
  kernel did not already have; they are registered for completeness, and
  `tests/automation/test_simp_sub.py` records that the two goals they name
  (`x - 0 = x`, `(x + 1) - 1 = x`) close with or without them while
  `x - 1 = x` stays open.
- **`tauto`** (`automation/tauto.py`) is a depth-limited intuitionistic
  propositional search built from ordinary tactics (`MAX_DEPTH = 12`).
- **`norm_num`** (`automation/arithmetic.py`) evaluates closed `Nat`
  subterms and proves the goal by reflexivity (`MAX_NUMERAL = 4096`).
  Conversion is the judge, not a syntactic match, so it also closes goals
  that normalise to the same term with the variables still in them:
  truncating subtraction (`Nat.sub`, `Nat.pred` in `stdlib/nat.py`)
  reduces on open terms, and `n - 0 = n` and `succ a - 1 = a` are
  reflexive. A goal whose sides do not convert -- `n - 1 = n`, `a - 0 = b`
  -- is left open; the tactic never reports a proof it does not have.
- **Proof search** (`automation/search.py`) explores tactic sequences
  with depth-first, breadth-first or iterative-deepening strategies and
  hard limits (`max_depth=12`, `max_states=5000`, `max_time_s=20.0`).
  A timeout is never a proof.

## Elaboration

`elaboration/metavariables.py` tracks each metavariable's expected type,
assignment and an occurs check. `elaboration/unification.py` supports
first-order unification of application spines, metavariable assignment,
Miller pattern unification (`?m x1 ... xk` with distinct bound
variables), and structural descent through lambdas and Pis; it falls back
to definitional equality. Higher-order unification outside the pattern
fragment is reported as failure rather than guessed.

## Program verification

The verification front end is a separate pipeline over a small imperative
language, not kernel terms:

1. **Contracts.** `@requires`, `@ensures` and `@invariant` store Python
   lambdas. Their ASTs -- never their runtime values -- are translated
   into the symbolic semantics. Loop invariants and variants come from
   `# invariant:` and `# variant:` comments.
2. **Symbolic semantics** (`verification/semantics.py`) models unbounded
   integers, mutable variables, floor division and modulo with Python's
   sign convention, and explicit error conditions.
   The forms are exercised together by `tests/verification/golden_program.py`:
   `golden` composes every statement form the front end models (if/else,
   while +else, for range, break/continue, match, try/except, assert,
   augmented assignment) with a true contract and verifies completely, and
   `tests/verification/test_golden_program.py` keeps it in step with the
   front end's supported set while a companion program names the obligations
   that fail when one line changes.
3. **Weakest precondition** (`verification/weakest_precondition.py`)
   computes `wp(stmt, Q)`. Loops require an explicit invariant; total
   correctness additionally requires a variant. Safety obligations are
   generated for division by zero and list bounds, stated under the
   function's `@requires`: the precondition is an entry fact the calculus
   already assumes, so `@requires(0 <= i)` makes `a[i]` safe without
   repeating the bound at the guard. It is only the entry fact -- the safety
   walk keeps updating its guard as it goes (a branch condition, a loop
   invariant, the left operand of a short-circuit `and`), and an assignment
   rebinds the name to a fresh SSA variable, so a fact about the old value is
   never read as a fact about the new one.
4. **Discharge** (`verification/discharge.py`) tries, in order:
   constant evaluation, kernel-backed linear `Nat` reasoning, then
   optional external solvers.
5. **Statuses.** `VERIFIED` only for the first two, plus one
   reconstructed solver case: when a backend answers `unsat`, the goal is
   first offered to the kernel as an equality of the faithful `Nat`
   fragment (non-negative numerals, variables, addition, multiplication
   and subtraction), and a reflexivity proof the kernel accepts makes the
   obligation `VERIFIED` - the solver's answer is what triggered the
   attempt, never the proof. Otherwise the solver answer is `UNVERIFIED
   (solver: <backend>)`: the backend that answered and a one-line reason
   (no certificate reconstruction) travel with it, in the rendered report
   and as the `--json` fields `backend` and `reason`, and it is never a
   theorem. A solver that finds a counterexample leaves the obligation
   `FAILED`. Everything else is `FAILED`, and
   `VerificationReport.render()` never claims more than was proved.
   A report is `verified` exactly when it holds at least one obligation and
   every one of them is `VERIFIED` - one `FAILED` or solver-only obligation is
   enough to make it not verified, and an empty report is not verified either,
   because it contains no theorem.

### Obligation kinds

Every obligation has one base kind, and `OBLIGATION_KINDS`
(`verification/vc_generator.py`) is the canonical list of them. This table is
the one place they are described together; `tests/verification/test_obligation_kinds.py`
fails when the table and the list disagree, so a new kind cannot land
undocumented.

| obligation kind | what it states | pinned by | `VERIFIED` automatically? |
| --- | --- | --- | --- |
| `unsupported construct` | a contract or statement the translator has no rule for; the formula is `False`, recorded at the body entry so the gap is an obligation rather than a silent pass | `tests/verification/test_wp.py::TestWpSimpleStatements::test_augassign_unmodelled_operator_is_an_unsupported_obligation` | no - the formula is `False` by construction |
| `loop invariant initialization` | the loop invariant holds on entry, under the function precondition (the prefix before the loop is pushed through it) | `tests/verification/test_wp.py::TestWpWhile::test_invariant_initialization_is_pushed_through_the_prefix` | yes, when the formula is in the kernel-checked fragment |
| `loop invariant preservation` | one loop iteration preserves the invariant: it holds after the body, given the invariant and the loop condition; a `break` path is folded in here, stated over the SSA names live at the break | `tests/verification/test_wp.py::TestWpWhile::test_invariant_preservation_obligation`, `tests/verification/test_wp.py::TestWpBreakContinue::test_break_reads_the_postcondition_in_the_ssa_names_at_the_break` | yes, same fragment |
| `loop invariant` | an invariant check of an unrolled `for` over a literal, emitted as `loop invariant (iteration N)` before each copy and `loop invariant (exit)` after the last executed one, each walked back to the states that really reach it (a `break` path does not reach a later iteration's check) | `tests/verification/test_vc_generator.py::TestVerifyProgram::test_for_literal_checks_are_separate_obligations` | yes, same fragment |
| `termination variant` | the variant stays non-negative and strictly decreases on each iteration (the post-body value is computed symbolically) | `tests/verification/test_wp.py::TestWpWhile::test_variant_obligation_uses_the_post_body_value` | yes, same fragment |
| `loop exit` | when the loop exits, the invariant and the negated condition establish the postcondition | `tests/verification/test_wp.py::TestWpWhile::test_exit_obligation_uses_the_invariant` | yes, same fragment |
| `division safety` | the divisor of a `//` or `%` is non-zero wherever it executes | `tests/verification/test_wp.py::TestSafetyObligations::test_floordiv_by_variable_needs_nonzero_guard` | yes, when the guard is in the fragment |
| `index bounds` | a subscript index satisfies `0 <= i < len(xs)` wherever it executes | `tests/verification/test_wp.py::TestSafetyObligations::test_index_bounds_obligation` | yes, when the bounds are in the fragment |
| `postcondition` | `@requires` implies the `@ensures` (and any function-level `@invariant`) at every return | `tests/verification/test_wp.py::TestWpSimpleStatements::test_empty_statement_list_returns_postcondition` | yes, when the formula is in the fragment |

"Kernel-checked fragment" is `discharge.default_discharger`'s: constant
arithmetic and linear `Nat` identities, one named step at a time (see "The
linear steps" below). Anything outside it stays `FAILED` (or `UNVERIFIED
(solver: ...)` through `solver_discharger`), and a kind that can sometimes be
verified is listed as such rather than as always provable.

A `break` is folded into `loop invariant preservation` rather than given its
own kind: leaving the loop means the code after it expects the loop's
postcondition, so the break path is one of the paths that obligation covers.
Its exit formula is the postcondition with every base name replaced by the SSA
name live at the break (`x!2` after `x = 1`), which is what lets the backward wp
substitute the assignments written before the break. A name with no single live
name after a branch (`if c: x = 1` with no `else`) makes the break's formula
`False`, so the obligation is FAILED rather than discharged on an
unconstrained name. A `continue` path still reads the invariant at the loop
entry. Both directions are pinned by
`tests/verification/test_wp.py::TestWpBreakContinue` and by
`break_establishes_postcondition` / `break_after_assignment_violates_postcondition`
in `tests/verification/test_vc_generator.py`.

### The linear steps

The untrusted linear checker is a small set of steps rather than one clever
search, and the set is named in `LINEAR_STEPS`
(`verification/discharge.py`). `tests/verification/test_discharge.py` has one
closing and one *one-short* case per name - the same shape with the slack
removed, which a checker that assumed what it was proving would report as
proved - and a test that fails when the code's list, the cases and this table
stop agreeing.

| step | what it concludes | why it is sound |
| --- | --- | --- |
| `fact-and` | from `A and B`, the facts of `A` and of `B` | a conjunction is true only when both are, so each side is available |
| `fact-le` | `a <= b` gives `b - a >= 0` | that is what `a <= b` means over the integers |
| `fact-lt` | `a < b` gives `b - a - 1 >= 0` | over the integers `a < b` is `a + 1 <= b` |
| `fact-eq` | `a == b` gives `b - a >= 0` and `a - b >= 0` | an equality is an inequality each way |
| `fact-not-le` | `not (a <= b)` gives `a - b - 1 >= 0` | not `a <= b` is `a > b`, i.e. `a >= b + 1` |
| `fact-not-lt` | `not (a < b)` gives `a - b >= 0` | not `a < b` is `a >= b` |
| `goal-constant` | a goal with no variables is settled by its constant | a closed linear term is its value; strictness needs the constant to be at least 1 |
| `goal-one-fact` | the goal is one fact plus a nonnegative slack | the fact is `>= 0`, so adding it to the slack cannot make the goal negative |
| `goal-two-facts` | the goal is two facts plus slack | a sum of nonnegative facts is nonnegative |
| `goal-three-facts` | the goal is three facts plus slack | a sum of nonnegative facts is nonnegative |
| `goal-in-premise` | a goal that is the premise or one of its conjuncts | it is already assumed |
| `goal-eq` | `a == b` | both sides simplify equal, or both `a <= b` and `b <= a` are proved |
| `goal-le` | `a <= b` | proved as `b - a >= 0` |
| `goal-lt` | `a < b` | proved as `b - a > 0`, which for integers is `>= 1` |
| `goal-and` | `A and B` | `A` is proved, then `B` with `A` assumed |
| `goal-implies` | `A -> B` | `A` is assumed and `B` proved |
| `goal-true` | `True` | it is the trivial proposition |

The combination steps are sound because every fact is itself known to be
`>= 0` and facts are only ever added with positive coefficients: a combination
can prove that the goal is bounded below, never assume the goal it is proving.
Anything past these steps is left unproved and reported `FAILED`.

## Solvers and the trust policy

`solvers/` is a registry of optional backends (`z3`, `sympy`). Their
answers are untrusted by construction: `solvers/certificate.py` defines
the reconstruction interface and no backend implements it, so a solver
answer itself can never enter the environment. What can is a proof the
kernel checks: `solver_discharger` (`verification/discharge.py`) consults
the backends after the kernel-backed checker, and on an `unsat` answer it
tries `kernel_reflexivity_proof` - the translated goal as a `Nat`
equality, proved by `Eq.refl` and validated by `TypeChecker.check_proof`.
Each side is encoded by a positive and a negative `Nat` part whose difference
is its integer value, so subtraction is exact rather than `Nat.sub`'s
truncation (`0 - 5` is `-5`, not `0`), and the two sides are compared as
`p1 + n2 = p2 + n1` with the sums in one canonical spelling (numerals first,
zero dropped) so the kernel can reduce them. Division and modulo stay outside
the fragment: they have no faithful encoding in it, and a truncated one would
prove a different claim.
Only that kernel acceptance is `VERIFIED`; a goal the kernel cannot close
keeps the `UNVERIFIED (solver: <backend>)` status with the backend that
answered and the reason the answer is not a proof. The default
`verify_program` keeps the kernel-only `default_discharger`.

The SMT encoding (`discharge.smt_of`) and the symbolic semantics are two
implementations of one meaning, so they are cross-checked against each other:
`tests/verification/test_smt_crosscheck.py` generates seeded goals over every
operator both sides model, evaluates them with the semantics and decides the
encoded SMT-LIB with sympy (the module is skipped when sympy is not
installed). Closed goals compare values: a term the semantics evaluates to
`n` must be satisfiable when asserted equal to `n`, a false equality must be
unsat, and each connective's encoding must be satisfiable exactly when the
goal evaluates true. Open goals are implications with 1-3 free Nat variables
and path assumptions: `assumptions => goal` must be valid (its negation
unsat) exactly when the semantics' own evaluation settles it - a goal that
folds to a boolean, an equality with one normal form on both sides, or a goal
that is one of the assumptions. A disagreement is either an encoding bug or a
documented gap in the test - never a silent skip.

## Why Python?

PyLean is written in Python because the target audience is people who
already verify Python programs and want a proof assistant they can read,
extend and embed without a separate toolchain. The price is performance;
the design compensates with bounded resources, simple data structures and
a small kernel surface. Zero runtime dependencies keep installation and
auditing trivial.
