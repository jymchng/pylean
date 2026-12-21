# Security policy

PyLean is a proof checker: the most serious security property is
**soundness** -- the kernel must never accept a proof of a false
statement. Other issues (resource exhaustion, unsafe loading, credential
handling) are in scope too.

## Supported versions

| Version | Supported |
| --- | --- |
| 0.9.x (`main`) | Yes |
| Older | No |

## Reporting a vulnerability

Please do **not** publish exploit details before there is a fix.

1. Prefer GitHub's private vulnerability reporting on the repository
   (Security tab -> "Report a vulnerability"), if it is enabled.
2. Otherwise open an issue titled `[security] <short summary>` that
   describes the affected component at a high level, and say that you have
   details to share privately. Maintainers will arrange a private channel
   in the issue.

There is no security email address; use the repository.

## What is in scope

- A kernel bug that accepts an ill-typed or unproven term
  (`src/pylean/kernel/`).
- A certificate that passes `check_certificate` when it should be
  rejected (wrong kernel version, tampered proof, mismatched axiom
  footprint).
- A solver answer that is treated as a theorem.
- A verification report that says `VERIFIED` without a kernel-checked
  proof.
- A tactic or automation path that bypasses the final kernel check.
- Crashes or unbounded resource use triggered by untrusted input
  (malformed terms, declarations, certificates).
- Unsafe file or module handling in the CLI.

## What is out of scope

- The fact that `pylean verify-program FILE` imports `FILE` and therefore
  executes its top-level code. That is documented behaviour; only point it
  at files you trust.
- Solver answers being marked `UNVERIFIED (solver)` -- that is the
  intended, fail-closed behaviour.
- Bugs in optional third-party backends (`z3`, `sympy`) that do not change
  PyLean's trust decisions.
- Missing features or performance issues (use the normal issue tracker).
- Vulnerabilities in the Python interpreter itself.

## Threat model

The kernel assumes:

- the Python runtime and standard library are correct;
- the CIC subset it implements is consistent;
- declarations in the environment were checked before admission (axioms
  are explicitly unproved and tracked).

It does **not** assume that tactics, automation, solvers, the front end or
the verification layer are correct. Those are untrusted by construction.

## What to expect

Maintainers will acknowledge the report, try to reproduce it, and keep you
informed in the private thread. Fixes are released on `main` and noted in
the release notes. Please give reasonable time before disclosure.
