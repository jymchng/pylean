# Command line

The `pylean` command is installed from `pyproject.toml`
(`pylean = "pylean.cli.main:main"`). Running it without a subcommand prints
the help text.

```
usage: pylean [-h]
              {check,prove,interactive,inspect,inspect-axioms,search,normalize,verify-program,report,version,certificate-verify} ...
```

All examples below are real output from PyLean 0.9.0. Commands that reach
the standard library start from the default environment built by
`pylean.stdlib.build_stdlib()`.

The fenced `python` blocks are executed by `tests/test_doc_examples.py`, and
the `bash` blocks are checked for the `pylean` subcommands they name. A block
that is a fragment rather than a runnable program is marked by writing
`notest` on its fence line (` ```python notest `), and the test skips it.

## `pylean check FILE [FILE ...]`

Loads each Python module through the module system, elaborates every
`@theorem`, runs every `@prove`, and prints the declarations that were
added to the environment.

```bash
pylean check thms.py
```

```
checked 1 declaration(s):
  eq_refl_nat
```

A kernel rejection is printed to standard error and exits with status 1:

```
KERNEL ERROR:
KERNEL ERROR (type): type mismatch
  ...
```

Several paths may be given. Each file is checked with a fresh standard
library, every file is attempted even after one fails, and the exit
status is 1 when any of them failed:

```bash
pylean check good.py bad.py
```

```
== good.py
checked 1 declaration(s):
  my_refl
== bad.py
```

```
bad.py: KERNEL ERROR:
KERNEL ERROR (type): type mismatch
  ...
```

A batch run - more than one file, or a directory - ends with one summary
line on **standard error**, so the per-file blocks above it can be read as
a total instead of counted by eye:

```
SUMMARY: 2 file(s): 1 passed, 1 failed, 0 timed out
```

The counts are files, not declarations: `passed` are the files checked
clean, `failed` the ones that errored, and `timed out` the ones stopped by
`--timeout SECONDS` (they also count as failures for the exit status).
The line is on standard error rather than standard output so that
`--json`'s documents stay machine-readable; a single-file run prints no
summary and its output is unchanged.

A directory argument is expanded to every `*.py` file below it,
recursively and in sorted order (non-Python files are ignored):

```bash
pylean check src/mypkg
```

A path that does not exist is reported as `ERROR: ...` on standard
error, never as a traceback, and a directory holding no Python file is
`ERROR: no .py files under DIR`; both exit 1.

A circular import - `a` imports `b` and `b` imports `a`, or a module
imports itself - is the same shape: one `ERROR:` line naming the chain of
files, and exit 1, not a recursion traceback.

```bash
pylean check cycle_a.py
```

```
ERROR: circular import detected: /tmp/nova/cycle_a.py -> /tmp/nova/cycle_b.py -> /tmp/nova/cycle_a.py
```

`--timeout SECONDS` bounds the check of each file. A file still being
checked when the bound expires is stopped and reported as a timeout -
a status, not a crash:

```bash
pylean check hard.py --timeout 5
```

```
TIMEOUT: checking stopped after 5s
```

The line goes to standard error (prefixed with the file name when several
paths are given), the exit status is 1 like any other failed file, and the
remaining files are still checked. With `--json` the document has
`"ok": false` and its `error` field starts with `TIMEOUT:`. The flag is
optional and a check without it is unbounded, as before; `SECONDS` must be
positive. On a platform without `SIGALRM` the flag is reported as an
`ERROR:` rather than silently ignored.

A diamond is not a cycle: when `a` imports `b` and `c` and both import
`d`, `d` is executed once and the second import reuses the loaded module.

### `pylean check FILE [FILE ...] --json`

With `--json` the command prints one JSON object per file on standard
output instead of the human text, in the order the files were checked.
The exit status is unchanged: 0 when every file checks, 1 when any does
not.

```json
{
  "file": "thms.py",
  "ok": true,
  "theorems_checked": 1,
  "theorems": [
    {
      "name": "eq_refl_nat",
      "status": "ok"
    }
  ],
  "error": null
}
```

With several files the documents are printed one after another (each
pretty-printed, so they are not one JSON value). A reader should decode
them in sequence rather than parse the whole output at once, for example
with `json.JSONDecoder().raw_decode`:

```python notest
text = subprocess.run(argv, capture_output=True, text=True).stdout
decoder, docs, i = json.JSONDecoder(), [], 0
while i < len(text):
    while i < len(text) and text[i].isspace():
        i += 1
    if i >= len(text):
        break
    doc, i = decoder.raw_decode(text, i)
    docs.append(doc)
```

The fields of each document are:

| Field | Meaning |
| --- | --- |
| `file` | The path that was checked, as given on the command line |
| `ok` | `true` when that file succeeded, `false` otherwise |
| `theorems_checked` | Number of declarations admitted to the environment |
| `theorems` | One `{name, status}` object per declaration; `status` is `ok` for a checked declaration or `failed` for a statement whose proof was rejected |
| `error` | The error message when `ok` is `false`, otherwise `null` |

On failure the human-readable error text (for example the `KERNEL ERROR`
banner) is carried in `error` and nothing is written to standard error:

```json
{
  "file": "bad.py",
  "ok": false,
  "theorems_checked": 0,
  "theorems": [
    {
      "name": "bad_thm",
      "status": "failed"
    }
  ],
  "error": "ERROR: proof of bad_thm is incomplete: 1 goal(s) remain"
}
```

### `pylean check -` and `pylean prove -` (standard input)

A path of `-` is the program on standard input, so a snippet can be piped
into either command:

```bash
cat thms.py | pylean check -
```

```
== <stdin>
checked 1 declaration(s):
  my_refl
```

The program is materialised as a temporary module in the **current
working directory** and removed afterwards, so the module's own directory
- the one its imports resolve against - is the directory the command was
run from: a program on stdin that imports a sibling module finds it
relative to where `pylean` was started, exactly as a file in that
directory would.

`<stdin>` is the name reported in the human output (the `==` header and
the error prefix) and in `--json`'s `file` field. `prove -` follows the
same convention:

```bash
cat thms.py | pylean prove -
```

```
checked 1 statement(s)
proved 1 theorem(s):
  my_refl
```

An empty stream is one error line on standard error and exit status 1,
not a traceback:

```bash
printf '' | pylean check -
```

```
ERROR: no program on standard input
```

## `pylean prove FILE`

Checks a file of theorem/proof pairs in two phases. First every
`@theorem` statement is elaborated and type-checked; only then is each
`@prove` script run. A wrong proof is therefore always reported against a
statement that has already been accepted.

```bash
pylean prove thms.py
```

```
checked 1 statement(s)
proved 1 theorem(s):
  my_refl
```

A statement that does not type-check stops the command before any proof
runs, and is reported as a statement error:

```
STATEMENT ERROR:
KERNEL ERROR (not-a-type): expected a type, but this expression has type Nat
  ...
```

A statement that type-checks but whose proof fails exits 1 with a
proof-specific message:

```
checked 1 statement(s)
PROOF ERROR (unfinished):
proof of unfinished is incomplete: 1 goal(s) remain
```

### `pylean prove FILE --timeout SECONDS`

`--timeout SECONDS` bounds the run for one file, the same bound `check
--timeout` applies: statement checking and every proof share one deadline.
When it expires the run is stopped and reported as a timeout, a status
rather than a crash:

```bash
pylean prove hard.py --timeout 5
```

```
checked 2 statement(s)
TIMEOUT: proving stopped after 5s
proved 1 theorem(s) before the timeout:
  first
```

The `TIMEOUT:` line goes to standard error, the theorems proved before it
are listed on standard output, and the exit status is 1. A timeout during
statement checking prints `TIMEOUT: checking stopped after 5s` instead.
With `--json` the document has `"ok": false`, its `error` starts with
`TIMEOUT:`, the already-proved theorems are `"proof": "ok"`, the one that
timed out is `"proof": "failed"`, and later ones are `"not_run"`. The flag
is optional and a run without it is unbounded, as before; `SECONDS` must be
positive.

### `pylean prove FILE --json`

With `--json` the command prints one JSON object on standard output
instead of the human text, in the same format as `check --json`. The exit
status is unchanged: 0 when every statement and proof is accepted, 1 on a
statement, loading or proof error.

```json
{
  "file": "thms.py",
  "ok": true,
  "statements_checked": 1,
  "theorems": [
    {
      "name": "my_refl",
      "statement": "ok",
      "proof": "ok"
    }
  ],
  "error": null
}
```

The fields are:

| Field | Meaning |
| --- | --- |
| `file` | The path that was proved, as given on the command line |
| `ok` | `true` when the run succeeded (exit status 0), `false` otherwise |
| `statements_checked` | Number of `@theorem` statements elaborated before proofs ran |
| `theorems` | One `{name, statement, proof}` object per theorem/proof pair, in declaration order |
| `error` | The error message when `ok` is `false`, otherwise `null` |

`statement` is `ok` for a statement that elaborated and type-checked, and
the entries only ever name such statements: a statement error stops the
file before the failing statement is registered, so it is reported in
`error` alone, exactly as `check --json` reports a kernel error. `proof`
is `ok` for an accepted proof, `failed` for the rejected one, and
`not_run` for every proof after it - proofs run in declaration order and
the command stops at the first failure - or for all of them when a
statement error stopped the file first.

The human-readable message is carried in `error` and nothing is written
to standard error:

```json
{
  "file": "thms.py",
  "ok": false,
  "statements_checked": 1,
  "theorems": [
    {
      "name": "unfinished",
      "statement": "ok",
      "proof": "failed"
    }
  ],
  "error": "PROOF ERROR (unfinished):\nproof of unfinished is incomplete: 1 goal(s) remain"
}
```

## `pylean interactive [FILE]`

Starts a REPL session (`pylean.interactive.repl.InteractiveSession`). With
a file argument the file is loaded first and the last proven theorem is
used as the starting goal; without one the session starts from the
standard-library goal `forall n : Nat, n + 0 = n`.

```
pylean> intro
pylean> induction n
pylean> simp
```

Each line is a tactic. The session prints goals and hypotheses and ends
with a kernel verdict. Type `q`, `quit` or `exit` (or press `Ctrl-D`) to
leave.

## `pylean inspect NAME`

Shows a declaration from the default environment:

```bash
pylean inspect Nat.add
```

```
name:      Nat.add
kind:      def
type:      Nat -> Nat -> Nat
value:     fun (a : Nat) => fun (b : Nat) => (Nat.rec.{1} fun (_n : Nat) => Nat b fun (n : Nat) => fun (ih : Nat) => (Nat.succ ih) a)
depends on: Nat, Nat.succ, Nat, Nat.rec
```

`kind` is one of `def`, `theorem`, `axiom`, `inductive`, `constructor` or
`recursor`. Unknown names print `unknown declaration: NAME` and exit 1.

With `--json` the command prints one JSON object on standard output
instead of the human text; the exit status is unchanged:

```bash
pylean inspect Nat.add --json
```

```json
{
  "name": "Nat.add",
  "kind": "def",
  "type": "Nat -> Nat -> Nat",
  "dependencies": [
    "Nat",
    "Nat.succ",
    "Nat",
    "Nat.rec"
  ]
}
```

| Field | Meaning |
| --- | --- |
| `name` | The declaration's name |
| `kind` | `def`, `theorem`, `axiom`, `inductive`, `constructor` or `recursor` |
| `type` | The declaration's type, pretty-printed |
| `dependencies` | The direct dependencies of its type and value, as the environment reports them (a name may repeat) |

An unknown name is still `unknown declaration: NAME` on standard error
with exit status 1, in both modes.

A `NAME` that is not a declaration is looked up as a **module** the
environment knows: the module system registers one when it loads a file
(`pylean check` does that per file). The module's declarations are listed
in sorted order with their name, kind and type:

```bash
pylean inspect mymod
```

```
module: mymod
  Nat.zero  constructor  Nat
  add_zero  theorem      Nat -> (Eq.{1} Nat (Nat.add n Nat.zero) n)
```

With `--json` the same entries are one array:

```json
[
  {
    "name": "Nat.zero",
    "kind": "constructor",
    "type": "Nat"
  },
  {
    "name": "add_zero",
    "kind": "theorem",
    "type": "Nat -> (Eq.{1} Nat (Nat.add n Nat.zero) n)"
  }
]
```

A name that is neither a declaration nor a loaded module keeps the error
above and exit status 1.

## `pylean inspect-axioms NAME`

Prints the transitive axiom footprint of a declaration:

```bash
pylean inspect-axioms Nat.add
```

```
Nat.add depends on no axioms
```

When a theorem does use axioms, each one is listed, one per line. This is
the same footprint recorded in proof certificates.

With `--json` the command prints one JSON object instead:

```bash
pylean inspect-axioms add_zero --json
```

```json
{
  "name": "add_zero",
  "axioms": [],
  "transitive": true
}
```

| Field | Meaning |
| --- | --- |
| `name` | The name that was asked about |
| `axioms` | The axiom names in the footprint, in discovery order |
| `transitive` | Always `true`: the list is the transitive footprint, not just the direct axioms |

An unknown name is `unknown declaration: NAME` on standard error with exit
status 1, in both modes.

## `pylean search PATTERN`

Case-insensitive regular-expression search (`re.search`) over the names in
the default environment. A plain word is a regex that matches itself, so
the simple use is unchanged:

```bash
pylean search Nat.add
```

```
Nat.add
(1 match(es))
```

A pattern with regex syntax finds a family of names - `.` matches any
character, `(add|mul)` is an alternation:

```bash
pylean search 'Nat\.(add|mul)'
```

```
Nat.add
Nat.mul
(2 match(es))
```

Matches are listed in **sorted name order**, and `--json` prints the same
order. The order is the environment's cached sorted name list, so it does not
depend on the order declarations were inserted.

An invalid pattern is one error line naming it and the parser's reason,
with exit status 1 and no traceback:

```bash
pylean search '('
```

```
ERROR: invalid search pattern '(': missing ), unterminated subpattern at position 0
```

With `--json` the command prints one JSON array instead of the human text,
one `{name, kind, type}` object per match and in the same order, and exits 0
(also when nothing matches, which prints `[]`):

```bash
pylean search Nat.add --json
```

```json
[
  {
    "name": "Nat.add",
    "kind": "def",
    "type": "Nat -> Nat -> Nat"
  }
]
```

| Field | Meaning |
| --- | --- |
| `name` | The declaration's name |
| `kind` | `def`, `theorem`, `axiom`, `inductive`, `constructor` or `recursor` |
| `type` | The declaration's type, pretty-printed |

A pattern with no matches prints `[]`:

```json
[]
```

## `pylean normalize EXPR`

Normalises a closed numeric expression. The parser accepts decimal
literals, `+`, `*`, `Nat.zero` and `Nat.succ`; the result is printed as a
unary `Nat.succ` numeral.

```bash
pylean normalize "2 + 3"
```

```
(Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ Nat.zero)))))
```

Unparseable input prints `could not parse the expression` and exits 1.

## `pylean verify-program FILE... [--json]`

Imports a Python file, finds functions decorated with `@contract`, and
verifies them:

```python
# increment.py
from pylean.verification.vc_generator import contract, requires, ensures

@contract
@requires(lambda x: x >= 0)
@ensures(lambda x, result: result == x + 1)
def increment(x: int) -> int:
    y = x + 1
    return y
```

```bash
pylean verify-program increment.py
```

```
Verification Report
===================

Function: increment

Obligations:
  [VERIFIED] postcondition: ((0 <= x) -> ((x + 1) == (x + 1)))
         linear identity over Nat (kernel-checked)

Kernel:  all generated proofs independently verified.
Result:  VERIFIED
```

The file is imported to discover decorated functions, so its top-level
code runs -- only point this command at files you trust. Contract
expressions themselves are translated from their AST, not executed as
evidence.

Exit status maps from the report status, and a script may branch on it:

| Result | Meaning | Exit status |
| --- | --- | --- |
| `VERIFIED` | every obligation of every function was discharged | 0 |
| `PARTIALLY VERIFIED` | at least one obligation is not `FAILED`, but not all are `VERIFIED` -- a mix of `VERIFIED` and `FAILED`, or only `UNVERIFIED (solver)` evidence | 1 |
| `FAILED` | every outstanding obligation is `FAILED` | 1 |
| no `@contract` functions | nothing to verify | 0 |
| load error, or a function the verifier cannot analyse | not a verification result; the message goes to standard error | 1 |

A solver answer is `UNVERIFIED (solver)` and is never a theorem, so a
report whose only evidence is a solver answer is `PARTIALLY VERIFIED` and
exits 1. `--json` does not change the mapping: the same input gives the
same exit status in both modes.

A file with no `@contract` functions prints
`no @contract functions found in FILE`.

A `FAILED` obligation that is attributed to a source line also prints that
line's text, stripped, under the obligation -- so the statement can be found
without searching the file:

```
  [FAILED] loop invariant preservation (line 10): (((0 <= i!1) and (i!1 < n)) -> ...
         not discharged automatically (a manual proof or a trusted certificate is required) for goal: ...
         line 10: while i < n:
```

The number is a line of `FILE`: the verifier records it relative to the
function's own source block, and the command maps it back before printing.
Obligations with no source line -- the postcondition, a contract failure --
print nothing extra, and nothing is printed for a `VERIFIED` obligation. The
`--json` document carries the line in `loop_line` and never the source text.

`FILE` may be several files, or a directory, which is expanded
recursively to its sorted `*.py` files -- the same expansion `check`
uses. Every file is processed even when one fails, and the exit status is
1 when any file has an unresolved obligation. With more than one file,
each file's human output is prefixed by a `== path` header, and a missing
path is reported as `ERROR loading PATH: ...` rather than a traceback.

A batch run (more than one file, or a directory) also ends with the
summary line on standard error, the one `check` prints:

```
SUMMARY: 2 file(s): 1 passed, 1 failed, 0 timed out
```

`verify-program` and `report` have no timeout, so their `timed out` count
is always 0. As for `check`, the line is on standard error so `--json`'s
documents stay machine-readable, and a single-file run prints none.

### The human report, pinned

The exact text `VerificationReport.render()` produces is pinned against three
committed goldens (`tests/cli/golden/`) by
`tests/cli/test_report_golden.py`, so a change to the format is a deliberate
diff instead of a surprise noticed when somebody complains.

A fully verified report:

```
Verification Report
===================

Function: increment

Obligations:
  [VERIFIED] postcondition: ((0 <= x) -> ((x + 1) == (x + 1)))
         linear identity over Nat (kernel-checked)

Kernel:  all generated proofs independently verified.
Result:  VERIFIED
```

A partial one, with a FAILED loop obligation and the source line it came from:

```
Verification Report
===================

Function: bad_loop

Obligations:
  [VERIFIED] loop invariant initialization (line 3): ((0 <= n) -> True)
         linear identity over Nat (kernel-checked)
  [FAILED] loop invariant preservation (line 3): (((0 <= i!1) and (i!1 < n)) -> (0 <= i!1))
         not discharged automatically (a manual proof or a trusted certificate is required)
         line 3: while i < n {
  [VERIFIED] postcondition: ((0 <= n) -> ((i!1 == 0) -> (i!1 == 0)))
         linear identity over Nat (kernel-checked)

Result:  PARTIALLY VERIFIED (1 failed)
```

Solver-only evidence, which is never a theorem:

```
Verification Report
===================

Function: count

Obligations:
  [UNVERIFIED (solver: z3)] loop exit (line 7): (((0 <= i!1) and (n < i!1)) -> (i!1 == n))
  [UNVERIFIED (solver: sympy)] postcondition: ((0 <= n) -> (0 <= n))

Result:  PARTIALLY VERIFIED (2 solver-only (not theorems))
```

Regenerate them deliberately with
`PYLEAN_UPDATE_GOLDEN=1 PYTHONPATH=src python -m pytest tests/cli/test_report_golden.py`:
the run rewrites the fixtures and skips the cases, so it reports the rewrite
instead of passing quietly. Review `git diff tests/cli/golden`, then re-run
without the variable.

### `pylean verify-program FILE... --json`

With `--json` the command prints the verification result as JSON instead
of the rendered report: one object per `@contract` function, each with the
function's name, whether it verified, and its obligations.

```json
[
  {
    "function": "increment",
    "verified": true,
    "obligations": [
      {
        "kind": "postcondition",
        "loop_line": null,
        "status": "VERIFIED",
        "backend": "",
        "reason": "",
        "formula": "Implies(left=Le(left=IntVal(value=0), right=Var(name='x')), right=Eq(left=Add(left=Var(name='x'), right=IntVal(value=1)), right=Add(left=Var(name='x'), right=IntVal(value=1))))"
      }
    ]
  }
]
```

The fields are:

| Field | Meaning |
| --- | --- |
| `function` | The decorated function's name |
| `verified` | `true` when every obligation of that function was discharged |
| `obligations` | One obligation object per obligation, described below |

Each obligation object carries:

| Field | Meaning |
| --- | --- |
| `kind` | The obligation's base kind (`postcondition`, `loop invariant preservation`, `division safety`, ...) |
| `loop_line` | The source line a loop obligation is attributed to, as an integer, or `null` when the obligation does not come from a loop |
| `status` | `VERIFIED`, `UNVERIFIED (solver)` or `FAILED` |
| `backend` | The solver backend that answered, when `status` is `UNVERIFIED (solver)` |
| `reason` | The one-line reason a solver answer is not a proof |
| `formula` | The symbolic obligation |

A loop obligation's kind is one label in the human report
(`loop invariant preservation (line 7)`); `--json` splits it, so a tool reads
`kind` and `loop_line` instead of parsing the label. The human rendering is
unchanged:

```json
{"kind": "postcondition", "loop_line": null, "status": "VERIFIED", "backend": "", "reason": "", "formula": "..."}
{"kind": "loop invariant preservation", "loop_line": 7, "status": "VERIFIED", "backend": "", "reason": "", "formula": "..."}
```

With several files, `--json` prints one document per file, in the order
given (or the sorted directory order), the same concatenated-document
stream `check --json` produces.

The exit status is unchanged by `--json` -- it follows the table above:
0 only for `VERIFIED`, 1 for `PARTIALLY VERIFIED` (including solver-only
evidence), `FAILED`, a file that cannot be loaded or a function that
cannot be verified. A load error is not a verification result,
so it is still reported on standard error -- with or without `--json` --
and no JSON document is printed, exactly as `report --json` behaves.
Without `--json` the human-readable report above is printed byte for
byte.

## `pylean report FILE... [--json]`

The same verification run with a machine-readable output option:

```bash
pylean report increment.py --json
```

```json
[
  {
    "function": "increment",
    "verified": true,
    "obligations": [
      {
        "kind": "postcondition",
        "loop_line": null,
        "status": "VERIFIED",
        "backend": "",
        "reason": "",
        "formula": "Implies(left=Le(left=IntVal(value=0), right=Var(name='x')), right=Eq(left=Add(left=Var(name='x'), right=IntVal(value=1)), right=Add(left=Var(name='x'), right=IntVal(value=1))))"
      }
    ]
  }
]
```

Without `--json` it prints the same human-readable report as
`verify-program`, and it accepts the same arguments: several files or a
directory, one JSON document per file with `--json`, a `== path` header
per file when more than one is given, and exit status 1 when any file has
an unresolved obligation. The exit status is the same table for both commands and
both modes: 0 only for `VERIFIED`, 1 for `PARTIALLY VERIFIED`, `FAILED`, a
load error or a function the verifier cannot analyse.

## `pylean certificate-verify [FILE ... | --emit NAME] [--statement NAME] [--json]`

Re-validates a serialised proof certificate with the kernel. `FILE` is a
JSON document in the shape `ProofCertificate.to_dict()` produces
(`pylean.kernel.certificates`), for example:

```json
{
  "schema": "pylean-certificate-1",
  "name": "my_refl",
  "statement": "(n : Nat) -> ({Eq 1} Nat n n)",
  "proof_term": "(fun (n : Nat) => ({Eq.refl 1} Nat n))",
  "axioms": [],
  "kernel_version": "pylean-kernel-1",
  "dependencies": ["Eq", "Eq.refl", "Nat"]
}
```

`schema` identifies the document format (`CERTIFICATE_SCHEMA` in
`pylean.kernel.certificates`) and is checked first: a missing or unknown one is
rejected with a message naming the schema this loader reads and the one it
found, so a document from another format is never misread.
`name`, `statement` and `proof_term` are required; `axioms` defaults to
`[]`, `kernel_version` to the running kernel's version, and
`dependencies` is not needed for re-validation. The statement and proof
term are read back from their textual rendering, then
`check_certificate` independently:

1. rejects a document from a different kernel version;
2. type-checks the proof term against the recorded statement;
3. recomputes the axiom footprint and compares it with the recorded one.

```bash
pylean certificate-verify certificate.json
```

```
certificate: my_refl
  kernel version: pylean-kernel-1
  axioms: none
  result: VERIFIED
```

A tampered certificate -- a changed schema, a changed proof term, a changed
axiom footprint, or a changed kernel version -- is rejected with exit status 1
and the reason:

```
certificate: my_refl
  kernel version: pylean-kernel-1
  axioms: phantom_axiom
  result: REJECTED: axiom footprint mismatch: recorded ['phantom_axiom'], computed []
```

A missing file, invalid JSON, or a document without the required fields
prints `CERTIFICATE ERROR: ...` on standard error and exits 1: a
certificate is never partially accepted. Exit status is 0 only when the
certificate is independently verified.

With `--json` the result is one object instead of the text:

```json
{
  "file": "certificate.json",
  "ok": true,
  "name": "my_refl",
  "axioms": [],
  "kernel_version": "pylean-kernel-1",
  "error": null
}
```

`axioms` is the footprint recorded in the document; `error` carries the
rejection reason (or the read/parse error) when `ok` is `false`.

### `--emit NAME`

The producing half: instead of reading a certificate, write the certificate of
the standard library's declaration `NAME` -- its type as the statement and its
proof term as the value -- as the same JSON document, on standard output.
`--json` has no effect here, because the document is already JSON.

```bash
pylean certificate-verify --emit add_zero > add_zero.json
pylean certificate-verify add_zero.json
```

```
certificate: add_zero
  kernel version: pylean-kernel-1
  axioms: none
  result: VERIFIED
```

`FILE` and `--emit` are mutually exclusive and one of them is required: giving
both, or neither, is an argparse usage error (exit 2). An unknown `NAME` prints
`CERTIFICATE ERROR: unknown declaration: NAME` and exits 1, as does a
declaration with no proof term to certify (an inductive, for example).

`--statement NAME` additionally requires the certificate to be about the
declaration `NAME` in the standard library: before the kernel re-checks
anything, the recorded statement is compared (by definitional equality, since
it was rebuilt from text) with that declaration's type. A valid certificate
for a *different* theorem is therefore rejected instead of verified.

```bash
pylean certificate-verify add_zero.json --statement add_zero
```

```
certificate: add_zero
  kernel version: pylean-kernel-1
  axioms: none
  result: VERIFIED
```

`FILE` may be several documents, or a directory, which is expanded
recursively to its sorted `*.json` files -- the same expansion `check` uses
for `*.py`. Every document is processed even when one is rejected, each is
prefixed by a `== path` header, and the exit status is 1 when any was
rejected. A batch run ends with a summary line on standard error, so
`--json`'s documents on standard output stay machine-readable:

```bash
pylean certificate-verify c1.json c2.json
```

```
SUMMARY: 2 certificate(s): 2 verified, 0 rejected
== c1.json
certificate: add_zero
  kernel version: pylean-kernel-1
  axioms: none
  result: VERIFIED
== c2.json
...
```

```bash
pylean certificate-verify certs/
```

```
CERTIFICATE ERROR: the certificate has no 'schema' field: ...
SUMMARY: 2 certificate(s): 1 verified, 1 rejected
== certs/bad.json
== certs/c1.json
certificate: add_zero
  kernel version: pylean-kernel-1
  axioms: none
  result: VERIFIED
```

`--emit NAME` writes one document, so it takes no certificate files: naming
both is a usage error. With `--json`, several documents print one JSON
object each, in the same order as the text.

```bash
pylean certificate-verify certificate.json --statement add_zero
```

```
CERTIFICATE ERROR: statement mismatch: the certificate proves (n : Nat) -> ({Eq 1} Nat n n), but add_zero is declared as (n : Nat) -> ({Eq 1} Nat (Nat.add n Nat.zero) n)
```

A `NAME` the standard library does not declare is an error of its own:

```
CERTIFICATE ERROR: unknown declaration: no_such_decl_xyz
```

Without the flag the statement is not compared with anything, which is the
behaviour above: the certificate's own statement is what the proof is checked
against.

## `pylean version`

```bash
pylean version
```

```
PyLean 0.9.0
```

## Exit codes

| Code | Meaning |
| --- | --- |
| 0 | Success (checked, verified, or informational output) |
| 1 | Kernel error, loading error, failed verification, unknown declaration, any checked file failing, or a rejected certificate |
| 2 | argparse usage error (unknown command or missing argument) |
