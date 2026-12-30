# Architecture

PyLean is organised around one rule: **only the kernel decides what is a
theorem**. Everything else -- parsing, elaboration, tactics, automation,
search, solvers, the verification front end -- is untrusted and must hand
the kernel a proof term that it checks independently.

```
        user source (Python)
                |
        frontend / modules          untrusted
                |
        elaboration + tactics       untrusted
                |
        automation + search         untrusted
                |
        solvers (optional)          untrusted, never proofs
                |
   ============ kernel ============   trusted
   expressions, universes, typecheck,
   reduction, conversion, inductives,
   recursion, certificates, environment
```

A bug anywhere above the line can make PyLean *fail* (a tactic error, a
kernel rejection, a timeout) but cannot make it accept an invalid theorem:
the final step is always `TypeChecker.check_proof`.

## Repository layout

```
src/pylean/
├── kernel/          the trusted core (standard library only)
├── logic/           builders for the logical fragment of the stdlib
├── stdlib/          Nat, Bool, equality, logic, lists, primes
├── tactics/         the interactive proof engine
├── automation/      simp, tauto, norm_num, proof search
├── elaboration/     metavariables and unification
├── solvers/         optional SMT/algebra backends (untrusted)
├── verification/    contracts, WP calculus, VC generation, discharge
├── frontend/        Python AST translation and diagnostics
├── interactive/     REPL and pretty printer
├── modules/         module loading and dependency tracking
├── cli/             the `pylean` command line
└── api.py           the user-facing decorator API
```

## The trusted kernel

`pylean.kernel` is the trusted computing base. It imports only the Python
standard library and other kernel modules; the single cross-package import
is `MetaContext` from `pylean.elaboration.metavariables`, used so that
conversion checking can assign metavariables during elaboration. A proof
term containing an *unassigned* metavariable is rejected by the type
checker (`KernelError`, kind `meta`), so nothing unproven can slip through.

That import graph is not maintained by hand: `tests/kernel/test_tcb_document.py`
parses the module list in [trusted_computing_base.md](trusted_computing_base.md)
and compares it with the kernel's real imports (read from the sources' ASTs,
lazy imports included), so a kernel module that starts importing something
outside the list - or a kernel file the document does not name - fails a test
rather than a review.

| Module | Responsibility |
| --- | --- |
| `kernel/expressions.py` | The term language: `Sort`, `Var`, `Const`, `App`, `Lam`, `Pi`, `Let`, `Meta`; de Bruijn indices; `BinderInfo`. |
| `kernel/universes.py` | Universe levels: `zero`, `succ`, `max`, `imax`, `param`; normalisation and comparison. |
| `kernel/substitution.py` | Capture-avoiding `lift`, `lower`, `instantiate`, `replace_var`, occurs checks. |
| `kernel/context.py` | `LocalContext` / `LocalDecl`: the hypothesis stack; pushing a binder lifts existing entries. |
| `kernel/environment.py` | `Environment` and the declaration kinds (`DefDecl`, `TheoremDecl`, `AxiomDecl`, `InductiveDecl`, `ConstructorDecl`, `RecursorDecl`); dependency and axiom-footprint queries. |
| `kernel/reduction.py` | `Reducer`: weak-head normal form and full normal form with beta/delta/iota/zeta steps and a fuel limit. |
| `kernel/conversion.py` | `Converter`: definitional equality (reduction, eta, universe-aware comparison, metavariable assignment, budget). |
| `kernel/typecheck.py` | `TypeChecker`: bidirectional inference/checking, declaration validation, `KernelError`. |
| `kernel/inductives.py` | Inductive declaration validation, strict positivity, the singleton rule, recursor generation. |
| `kernel/recursion.py` | Rejects direct self-reference in definitions; recursion must go through a recursor. |
| `kernel/certificates.py` | Serialisable `ProofCertificate` plus independent re-validation. |

### What the kernel can and cannot do

One row per capability, with the test that pins it. `supported` means the rule
is there for the shape named, `partial` that it is there with a stated
restriction, `rejected` that the kernel refuses the shape by design. The
`reason` column says why a shape is not supported; the rows are cross-checked
against the kernel sources (each names a rule the code implements) and
`tests/kernel/test_architecture_capabilities.py` parses this table and checks
that every named test still exists and is still defined.

| capability | status | pinned by | reason |
| --- | --- | --- | --- |
| structural recursion through a generated recursor | supported | `tests/kernel/test_recursion.py::test_recursor_based_definition_accepted` | |
| general recursion (a definition naming itself) | rejected | `tests/kernel/test_recursion.py::test_self_reference_rejected` | no fixpoint or well-founded recursor is a kernel primitive; recursion has to go through a recursor |
| strong recursion for `Nat` (`Nat.strong_rec`) | supported | `tests/kernel/test_strong_rec.py::test_strong_rec_reduces_on_a_concrete_number` | derived in the standard library from `Nat.rec` and `Sumbool`, not a kernel primitive |
| large elimination from a `Prop` inductive | partial | `tests/kernel/test_inductives.py::test_singleton_rule_rejects_two_ctors` | into `Type` only for one constructor with no non-proof fields (the singleton rule) |
| strict positivity of inductive fields | supported | `tests/kernel/test_inductives.py::test_negative_occurrence_rejected` | a negative occurrence raises `PositiveOccurrenceError` |
| nested inductive through `List` | supported | `tests/kernel/test_nested_inductive.py::test_a_tree_with_a_list_tree_field_is_accepted` | |
| nested inductive through `Option` | supported | `tests/kernel/test_nested_inductive.py::test_a_tree_with_an_option_tree_field_is_accepted` | |
| nested inductive through any other container | rejected | `tests/kernel/test_nested_inductive.py::test_a_parameterised_container_is_refused_by_name` | only the containers in `_NESTED_CONTAINERS` have a mapped recursor, and an indexed container's index is not remapped through the fold |
| nested occurrence in a mutual block | rejected | `tests/kernel/test_nested_inductive.py::test_a_nested_mutual_member_is_rejected` | the mapped induction hypothesis is generated per single inductive |
| negative nested occurrence | rejected | `tests/kernel/test_nested_inductive.py::test_a_negative_nested_occurrence_is_rejected` | it is a negative occurrence, so the positivity check rejects it |
| indexed inductives (`Vec A n`) | supported | `tests/kernel/test_indexed_inductive.py::test_vec_is_accepted` | |
| mutual inductive blocks (atomic API, block-wide principle) | supported | `tests/kernel/test_mutual_block.py::test_the_even_recursor_carries_a_motive_for_both_members` | |
| indexed mutual elimination (index remapping) | supported | `tests/kernel/test_mutual_block.py::test_an_indexed_mutual_block_gets_the_block_wide_principle` | |
| recursor iota for parameterised inductives | supported | `tests/kernel/test_recursor_iota.py::test_recursor_iota_substitutes_parameter_and_ih` | |
| reduction | supported | `tests/kernel/test_reduction.py::test_fuel_exhaustion_fails_closed` | fuel-bounded: exhaustion is a `ReductionError`, never a hang |
| independent `Environment.copy()` | supported | `tests/kernel/test_environment_copy.py::test_adding_to_the_copy_leaves_the_original` | |
| append-only, idempotent environment | supported | `tests/kernel/test_environment_extra.py::test_importing_the_same_declaration_twice_is_idempotent` | a different declaration under an existing name is a `KernelError` |
| the checker never accepts an ill-typed term | supported | `tests/kernel/test_typecheck_fuzz.py::test_kernel_never_accepts_an_ill_typed_mutation` | |
| a de Bruijn index past the local context | rejected | `tests/kernel/test_free_vars.py::test_a_var_past_the_context_is_a_kernel_error` | it is a free variable, so the term is ill-scoped |
| proof certificates | supported | `tests/kernel/test_certificate_roundtrip.py::test_every_stdlib_theorem_roundtrips` | |

### Recursion is structural only

The kernel's only recursion principle is the **recursor generated for an
inductive type**: a definition may recurse on the immediate subterms of a
constructor, and `kernel/recursion.py` rejects any definition that refers
to itself. There is no general fixpoint and no well-founded recursor as a
kernel primitive.

Non-structural recursion is therefore *derived*, never axiomatised. The
standard library builds `Nat.strong_rec` (`src/pylean/stdlib/primes.py`)
from `Nat.rec` and a decision-carrying sum `Sumbool A B`:

```text
Nat.strong_rec :
  (motive : Nat -> Sort u) ->
  (step : (n : Nat) -> ((m : Nat) -> m < n -> motive m) -> motive n) ->
  (n : Nat) -> motive n
```

The auxiliary `Nat.strong_rec_aux n m (h : m <= n)` recurses on `n` with
`Nat.rec`: at `succ k` it decides whether `m = succ k` (then it applies
`step` to the hypothesis restricted to `j < succ k`) or `m <= k` (then it
uses the recursive call at `k`). Termination is by construction: the
recursive call is on the structural predecessor `k`, and the step
function only ever receives a hypothesis for strictly smaller arguments,
so no general fixpoint is introduced. Because the decision `Sumbool` is
data (and `le_sum`/`eq_sum` are definitions), the recursor computes on
concrete numerals; `tests/kernel/test_strong_rec.py` checks the
computation rule by definitional equality.

`Environment` is the symbol table every check goes through, so its lookup
cost is the kernel's baseline cost.  Declarations are stored in a dict, so
`find`, `has` and `get` are one hash each; the two queries that used to be
scans are indexed as well - `decl_names()` sorts once per mutation instead
of once per call, and `of_kind()` reads a per-kind list - with both indexes
invalidated by the same mutation counter (`remove` included, and copied by
`copy()`).  Measured with `python scripts/bench.py --env-size 10000`
(10,000 synthetic declarations, median ms per sample on this host):
`decl_names` 0.312 -> 0.050 and `of_kind(DEF)` 0.915 -> 0.058.  `find`,
`has` and `get` were already dict hits and are unchanged within run-to-run
noise (about 1.8 / 1.3-1.8 / 2.0 ms for 10,000 calls, before and after);
the benchmark is stdlib-only and lives in `scripts/bench.py`.

Large elimination from a proposition follows the Coq/Lean singleton rule
(`kernel/inductives.py`): a `Prop` inductive may eliminate into `Type` only
when it has at most one constructor and that constructor has no non-proof
fields. `tests/kernel/test_inductives.py` pins both sides by the elimination
itself, not by the recursor's existence:

- accepted: a single constructor of proof fields (`And2`) and equality style
  (`Eq`) are each applied to a real proof with a motive in `Type` and the
  resulting term is checked to have type `Nat`; a `Type` inductive (`Nat`) is
  unaffected.
- rejected: two constructors (`Or2`), one constructor with a data field
  (`Witness`), and one whose field is a `Type` parameter (`Squash (A : Type)
  := mk (x : A)` - the shape that would otherwise let a proof produce an `A`)
  are all rejected by the kernel with `type mismatch` (`expected: Prop`,
  `actual: Type`) when a `Type` motive is applied.

No accepted shape was found that the Coq/Lean rule rejects: the criterion is
the sort of every constructor field, so a field carrying data - directly, or
through a parameter of sort `Type` - always fails it.

Strict positivity is pinned in `tests/kernel/test_inductives.py`: an occurrence
of the inductive in the domain of a function-typed constructor field
(`Bad.mk : (Bad -> Nat) -> Bad`) and a nested occurrence inside another type
constructor's argument (`Nested.mk : Maybe Nested -> Nested`) both raise
`PositiveOccurrenceError` with the kernel's message, while a direct recursive
argument (`Tree.node : Tree -> Tree`) is accepted.

A nested occurrence is reasoned about by container.  The classic nested
inductive ``Tree`` with a ``List Tree`` field is **supported**: the kernel
maps the induction hypothesis through ``List.rec``, so the case for
``Tree.node : List Tree -> Tree`` receives a fold

```
(ih_children : (C : Sort u) -> ((h : Tree) -> motive h -> C -> C) -> C -> C)
```

instead of a bare recursive IH.  ``Option`` is supported the same way
(through ``Option.rec``), and `tests/kernel/test_nested_inductive.py`
declares both, pins that IH type in the recursor's type (which is
kernel-checked before installation), and asserts by definitional equality
that ``size (node [child])`` and ``size (node (some child))`` are
``1 + size child`` while ``size (node [])`` and ``size (node none)`` are
``1``.

The container check is one table (`_NESTED_CONTAINERS` in
`kernel/inductives.py`): an entry names the container, its parameter count and
constructor shape, and the `Reducer` fold method that builds its value at
iota.  Adding a container is one entry plus that method, not an if-chain.

The general boundary is named rather than guessed: only the containers in
that table are mapped.  Another container (``Vec Tree n``) is refused with
``nested recursive occurrence of Tree inside Vec is not supported; only List
and Option nest (an indexed container's index is not remapped through the
fold)``; a nested occurrence of an *indexed* inductive, and a
nested member of a mutual block, are refused too; and a negative nested
occurrence stays a ``PositiveOccurrenceError``.  `List Nat -> Tree` and a
direct `Tree -> Tree` are accepted as controls.  The reason is that a nested
IH needs the container's own mapped recursor - for ``List`` it is ``List.rec``
with the motive ``fun _ => C`` and the step ``f h (rec h) ih``, for ``Option``
``Option.rec`` with ``f a (rec a) z`` - and the generator builds that shape
only for the containers it knows; an indexed container would need its index
remapped through the mapped recursor as well.  The container's standard shape
is checked before the recursor is installed.

The three field sides are pinned as exact strings in
`tests/kernel/test_nested_inductive.py`. A direct field is the plain IH:
`(t : Tree) -> (ih_t : (motive t)) -> (motive (Tree.node t))`. A container of a
type that is *not* the inductive gets an ordinary argument and no IH at all:
`(children : ({List 1} Nat)) -> (motive (Tree.node children))` - so what
decides the IH is the occurrence of the inductive inside the container, not
the container. A container of the inductive gets the fold:
`(ih_children : (__C : Sort u) -> (__f : (__h : Tree) -> (__ph : (motive __h))
-> (__acc : __C) -> __C) -> (__z : __C) -> __C)`.

The recursor's iota rule is pinned by `tests/kernel/test_recursor_iota.py`
for *parameterised* inductives, where the motive is a function of the
parameter and the computation has to substitute both it and the induction
hypotheses: the test declares its own `Box A` (`empty`, `one`, `more : Box A ->
Box A`) and `MyList A` (`nil`, `cons`), reduces `Box.rec` on a constructor
application and asserts definitional equality with the expected term - the
method applied to the field and to the recursive call - rather than merely that
it reduced. `length (cons a xs)` reduces to `succ (length xs)` (the IH is the
recursive result), and a motive built from the parameter (`motive b = Box Nat`)
is covered as well.

**Indexed** inductives are supported too, and `tests/kernel/test_indexed_inductive.py`
states the answer rather than leaving it implicit: `Vec A n` (`nil : Vec A 0`,
`cons : A -> Vec A n -> Vec A (succ n)`) is accepted, the generated recursor's
motive depends on the index (`(motive : (n : Nat) -> (__t : Vec A n) -> Sort u)`
with `case_nil` at `motive 0 nil` and `case_cons` at
`motive (succ n) (cons n a v)`), and iota computes on both constructors -
eliminating `nil` is definitionally equal to the `nil` case, and `cons` to the
`cons` case applied to the recursive result on the tail. A motive that depends
on the index is covered as well: with `motive n v := n = n` the recursor at
`nil` has type `0 = 0` and at `cons` the type `succ n = succ n`, and each
reduces to reflexivity at that index. The reason it works is that a
constructor's index arguments are recorded during validation and the recursor
abstracts over the indices after the parameter telescope, so the index is part
of both the motive and the case types.

**Mutually recursive** inductives are supported through an atomic block API
(`declare_mutual_inductives`, pinned by `tests/kernel/test_mutual_block.py`):
`Even`/`Odd` are declared together, every header is installed first so each
member's constructors may name the others, every telescope and constructor is
validated against the whole block - including strict positivity of every member
in every field, so `Odd -> Even` is a positive field while
`(Even -> Odd) -> Even` is rejected - and any failure removes everything the
block installed, so the environment is left exactly as it was and a
half-declared block is never observable (the same rollback now also removes a
recursor, which the single-inductive path used to leave behind). Each member
gets the block's eliminator: one motive per member, one case per constructor
of the whole block, and an induction hypothesis for a field of any member
typed by that member's motive at the field's index arguments, so `Even.rec`'s
`succ` case is `(n : Nat) -> (o : Odd n) -> (ih_o : motive_Odd n o) ->
motive_Even (Nat.succ n) (Even.succ n o)` and a `to_nat` by mutual recursion
over the pair reduces `Even.succ (Odd.succ Even.zero)` to `2`. The principle is
generated for a block whose members share one parameter telescope - it is
abstracted once, and a cross-member IH carries it, so `Box A`/`Box2 A`
eliminate with `A` shared - and one universe-level tuple; a block that
disagrees on levels is refused by name.

**Indices** are per member and are remapped across members too. Each motive
abstracts its own member's index telescope (`motive_j : (idx_j...) -> Mj params
idx_j -> Sort u`), so members need not even have the same index telescope; the
recursor's target repeats the owner's indices. A cross-member field is
eliminated at *its* indices, computed from the field's domain instantiated at
the constructor's actual arguments, not at the constructor's result indices -
the same rule now applies to a same-member recursive field, whose index
arguments used to be read off the result type. The de Bruijn bookkeeping is
what makes this delicate: a motive is one binder however many indices it
abstracts, so the parameters of a method shift by the number of motives plus
the earlier methods, and the index telescope inside motive `j` is lifted over
the `j` motives before it while its own earlier indices stay in place. The
recursor's type is kernel-checked before it is installed, like any
recursor's, and `tests/kernel/test_mutual_block.py` pins the indexed case:
`Even : Nat -> Type` / `Odd : Nat -> Type` declare, the motive takes the index,
`ih_o : motive_Odd n o`, the case is stated at `motive_Even (succ n)`, and an
index-dependent motive `fun n e => n = n` eliminates `Even.succ 1 (Odd.succ 0
Even.zero)` at type `2 = 2`.

`Environment.copy()` is an independent environment: the declaration map, the
per-kind index, the cached sorted name list, the simp-lemma list, the module
records and the version counter are all copied, so a declaration added to (or
removed from) either side is invisible to the other.  The declarations
themselves are shared on purpose - a `Declaration` is treated as immutable once
admitted - and every query returns a fresh list, so editing a `decl_names()` or
`of_kind()` result cannot reach the store.  `tests/kernel/test_environment_copy.py`
pins each of those.

The environment is append-only and imports are idempotent: admitting a
declaration that is identical to the one already stored (same class, universe
parameters, type and value) is a no-op that returns the stored declaration and
does not bump the version, while a *different* declaration under an existing
name raises `KernelError` (kind `scope`) naming both.  The module manager
imports into it repeatedly - a diamond import loads a file once, but the same
declaration can still arrive twice - so the rule is what keeps a re-import from
either failing or silently replacing a name.

`TypeChecker.check_proof` is the final gate, and the property it must have --
it never accepts an ill-typed term -- is pinned by a deterministic fuzz test
as well as by the hand-written cases: `tests/kernel/test_typecheck_fuzz.py`
takes standard-library proof terms, applies a fixed number of seeded
structural mutations (swapped bound-variable index, changed constant name,
dropped argument, replaced `Pi` domain, renamed binder), and requires every
mutant to be either rejected by the kernel or definitionally equal to the
original. A mutant the kernel accepts without being definitionally equal to
the original fails the test and is printed.

A de Bruijn index past the end of the local context is a free variable, and it
is an ill-scoped *term*, not a Python accident: the checker rejects it with
`KernelError` (kind `scope`, message `free variable Var(i) outside the local
context (n entries)`), never with `LocalContext.get`'s `IndexError` and never by
accepting it. `tests/kernel/test_free_vars.py` pins the direct variable, an
index in a `Pi` domain, one under a lambda binder and the well-scoped control;
`tests/cli/test_certificate_verify.py` pins the same rejection through
`certificate-verify`, where the term arrives from a JSON document.

A local context is innermost-first and may hold one name twice, so with
`n : Nat` then `n : Bool`, `Var(0)` is the `Bool`, `get(i)` indexes that order
and `find(name)` returns the innermost declaration of the name;
`tests/kernel/test_context_shadowing.py` pins both lookups (three-times
shadowed included), the types the checker assigns through them, and the
`KernelError` a past-the-end index gets.

Reduction is fuel-bounded: `Reducer` takes a step budget
(`DEFAULT_FUEL = 200_000`, far above what the standard-library proofs
need) and every beta/delta/zeta/iota step spends one unit. Exhaustion
raises `ReductionError`, a `KernelError` of kind `reduction` that names the
term being reduced and the budget, so a definition that unfolds forever
(`a := a`) is a bounded, typed failure instead of a hang.

The trust argument and the specific checks are described in
[trusted_computing_base.md](trusted_computing_base.md); the type rules are
in [type_theory.md](type_theory.md).

Certificates are only independently re-checkable if their serialised form
survives the round trip: every standard-library theorem's certificate is
rendered with `to_dict`, written as JSON, read back with
`pylean.cli.certificate.load_certificate` and accepted again by
`check_certificate`, with the same axiom footprint. `tests/kernel/`
pins that for the whole stdlib, and pins the other direction too: documents
with a corrupted proof term, axiom list or kernel version are rejected.

The document carries a `schema` field (`"pylean-certificate-1"`,
`CERTIFICATE_SCHEMA` in `kernel/certificates.py`) because the loader finds
the rest of the fields by name: a renamed field or a different axiom
encoding would otherwise be read as something it is not. The loader checks
it before reading anything else and rejects a missing or unknown schema with
a message naming both the schema it reads and what it found. That check is
separate from the kernel-version check, which stays where it was, in
`check_certificate`: the schema says how the document is shaped, the kernel
version says which kernel validated the proof.

## The untrusted layers

### Front end and module system

- `frontend/diagnostics.py` defines structured `Diagnostic` values with
  source locations, expected/actual information and resolution hints.
- `frontend/python_ast.py` translates the Python expression subset used in
  `@theorem` bodies into kernel expressions. Anything outside the subset is
  rejected with a diagnostic, never silently ignored.
- `modules/__init__.py` loads a Python file as a PyLean module, records the
  declarations it added, hashes the source together with
  `KERNEL_VERSION`, tracks imports and detects circular imports. A module
  body imports another PyLean module through the `__pylean_manager__` global
  it is executed with, so loading is re-entrant: a file already being loaded
  is a cycle and raises `ModuleError` naming the chain of files (`circular
  import detected: a.py -> b.py -> a.py`, which `pylean check` prints as
  `ERROR: ...` and exits 1 on), while a file already loaded is a shared
  dependency whose body runs once - a diamond is not a cycle.

### Elaboration

- `elaboration/metavariables.py` implements `MetaContext`: expected types,
  assignments, an occurs check and, when the caller records it, the local
  context each metavariable was created in.
- `elaboration/unification.py` implements first-order unification of
  application spines, metavariable assignment, Miller pattern unification
  and structural descent through lambdas and Pis. Outside the pattern
  fragment it reports failure rather than guessing.

A metavariable the unifier cannot solve is an `UnsolvedMetaError`: still a
`UnificationError` for the unifier's callers, and a `KernelError` whose
`render()` names the expected type, the actual term and the context. For
`?m0 : Nat` created under `x : Nat`, unifying it with `?m0 Nat.zero` prints:

```
KERNEL ERROR (meta): occurs check failed: ?m0 occurs in (?m0 Nat.zero)
  expression: ?m0
  expected:   Nat
  actual:     (?m0 Nat.zero)
  context:
    x : Nat
```

### Tactics

`tactics/engine.py` maintains a `ProofState`: a list of goals, each a
metavariable with a local context and a target type. Tactics transform the
state and assign metavariables. `ProofRunner.run` finishes by
instantiating every metavariable and handing the proof term to the kernel.
The available tactics are `intro`, `intros`, `exact`, `assumption`,
`apply`, `rfl`/`refl`, `constructor`, `exfalso`, `contradiction`, `have`,
`show`, `cases`, `induction`, `rewrite`, `trivial`, `simp`, `tauto`,
`norm_num`, `split`, `left` and `right`.

### Automation

- `automation/simplifier.py` applies registered `@simp` lemmas as
  proof-producing rewrites and closes with `rfl` or `assumption`.
- `automation/tauto.py` is a bounded intuitionistic propositional search
  (`MAX_DEPTH = 12`) built from ordinary tactics.
- `automation/arithmetic.py` normalises closed `Nat` subterms
  (`MAX_NUMERAL = 4096`) and proves the result by reflexivity.
- `automation/search.py` searches tactic sequences with `SearchLimits`
  (`max_depth=12`, `max_states=5000`, `max_time_s=20.0`; depth-first,
  breadth-first or iterative deepening). Only a completed search whose term
  passes the kernel counts.

### Solvers (optional)

`solvers/__init__.py` is a registry with optional `z3` and `sympy`
backends. A solver answer is **not** a proof: results are reported as
`UNVERIFIED (solver)` and `solvers/certificate.py` has no certificate
reconstruction for any backend, so a solver answer never enters the
environment. Both dependencies are optional; PyLean works without them.

### Program verification

`verification/` is a separate pipeline, not the kernel:

1. `vc_generator.py` extracts `@requires` / `@ensures` / `@invariant`
   contracts and translates function bodies (a small Python subset) into
   statements.
2. `weakest_precondition.py` computes `wp(stmt, Q)`, collects proof
   obligations and safety obligations (division by zero, list bounds, loop
   invariants and variants).
3. `discharge.py` tries constant evaluation, kernel-backed linear `Nat`
   reasoning, then optional external solvers. Only the first two produce
   `VERIFIED`; solver answers are `UNVERIFIED (solver)`; the rest stay
   `FAILED`.

`verification/semantics.py` is deliberately independent of the kernel term
language: program verification models Python integers, mutation, floor
division and exceptions in its own symbolic language.

### Interactive tools and CLI

- `interactive/repl.py` drives a proof state line by line and prints a
  final kernel verdict.
- `interactive/pretty.py` renders expressions, contexts and goals.
- `cli/main.py` exposes `check`, `prove`, `interactive`, `inspect`,
  `inspect-axioms`, `search`, `normalize`, `verify-program`, `report` and
  `version` (see [CLI.md](CLI.md)).
- `api.py` provides `@theorem`, `@prove`, `@simp`, `@inductive`,
  `axiom`, `declare_def` and the default environment.

The two renderings have different jobs. `interactive/pretty.py` is for a
human reading a goal; the kernel's `Expr.to_string` is the one with an
inverse - `cli/certificate.py`'s `parse_term`, which
`certificate-verify` uses to rebuild a certificate's statement and proof
term from text. That pair carries a round-trip property:
`tests/kernel/test_printer_roundtrip.py` renders the type and, where it
has one, the value of every stdlib declaration, parses the text back with
the verifier's own name resolution and asserts the rebuilt term is
*definitionally equal* to the original (79 declarations, 124 terms).
Two shapes are documented limits of the text rather than of the parser:
a shadowed binder name cannot name the binder it shadows, and a binder
literally named `fun` or `let` collides with the parser's keyword
dispatch.

`pretty`'s output is not in that reader's language as a whole, but where it
is, the printer decides whether an application argument needs parentheses by
re-parsing the bare and the wrapped text with the same reader - not from a
list of node kinds - so a `Lam` argument is delimited and a dependent `Pi`
argument is left bare. The round-trip test pins that decision as well.

## End-to-end: checking a theorem file

1. `pylean check file.py` resets the default environment to a fresh
   standard library.
2. `ModuleManager.load` executes the file with that environment active.
3. `@theorem` translates the annotated Python function into a `Pi`
   telescope ending in a kernel proposition and validates that the
   statement is a type. The theorem is **not** added to the environment.
4. `@prove` runs the proof function through `ProofRunner`, which executes
   tactics and then kernel-checks the resulting proof term.
5. Only on success is a `TheoremDecl` added to the environment; the CLI
   prints the collected declarations.

## Fail-closed inventory

| Failure | Behaviour |
| --- | --- |
| Reduction fuel exhausted | `ReductionError`, a `KernelError` naming the term and the budget |
| Conversion budget exhausted | reported "not equal" |
| Unassigned metavariable in a proof term | `KernelError` (kind `meta`) |
| Tactic bug / impossible goal | `TacticError`, or a kernel rejection |
| Search limit / timeout | no proof (`SearchResult.success == False`) |
| Solver answer without certificate | `UNVERIFIED (solver)` |
| Certificate kernel-version or axiom-footprint mismatch | rejected |
| Malformed input | structured diagnostic or `KernelError` |

## Tests

The suite mirrors the architecture: `tests/kernel/` covers the trusted
core, `tests/soundness/` contains adversarial and rejection tests,
`tests/tactics/`, `tests/automation/`, `tests/elaboration/`,
`tests/frontend/`, `tests/verification/`, `tests/solvers/`,
`tests/modules/`, `tests/interactive/` and `tests/cli/` cover the
untrusted layers. See [../CONTRIBUTING.md](../CONTRIBUTING.md) for how to
run them.

## Performance benchmark

`scripts/bench.py` (standard library only, no new dependencies) measures
the trusted kernel's type checking, so a slowdown in the kernel is
visible instead of silent. It runs two benchmarks:

| Benchmark | What it checks |
| --- | --- |
| `stdlib-check` | Every proof term the standard library declares (`TheoremDecl` from `build_stdlib()`), re-checked against its statement with a fresh `TypeChecker`. |
| `generated-check` | A generated proof of `Eq Nat zero zero`: a chain of `eq_trans` applications of length `--size` (default 80). |

Each benchmark is warmed up, then repeated (`--repeats`, default 5) and
the median/min/max are printed in milliseconds. Because one check can be
shorter than the clock's resolution, a timed sample repeats the workload
until it lasts at least `--target-ms` (default 200) and reports the time
per iteration; the iteration count is calibrated automatically (`--inner`
fixes it).

```bash
python scripts/bench.py                 # measure
python scripts/bench.py --repeats 9     # more samples
python scripts/bench.py --ceiling-ms 20 # exit non-zero above 20 ms (CI gate)
```

`--ceiling-ms` applies to every benchmark's median; `--stdlib-ceiling-ms`
and `--generated-ceiling-ms` override it per benchmark. `--json` prints
machine-readable results.

Baseline measured on the development tree (4-vCPU shared Linux sandbox,
Python 3.12, `--repeats 9`):

```
benchmark             median       min       max   iters
stdlib-check           8.125     7.500     9.375      32
generated-check        3.607     3.607     4.262      61
```

The kernel is pure Python, so absolute numbers depend on the machine;
the harness exists to detect regressions, not to hit a target.
