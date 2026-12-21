# RUN: pylean check {file}
"""The user-facing ``@theorem`` / ``@prove`` front end.

What it demonstrates
--------------------
* ``@theorem`` translates a Python function body into a kernel proposition:
  the parameters become a Pi telescope and the returned expression becomes
  the statement.  ``n == n`` becomes ``Eq Nat n n``, ``n + 0 == n`` becomes
  ``Eq Nat (Nat.add n 0) n``.
* ``@prove`` attaches a tactic script; the theorem enters the environment
  only after the kernel has checked the resulting proof term.
* This file is checked with the CLI (``pylean check FILE``), which loads it as
  a PyLean module and reports the declarations it added.  It is not run as a
  plain script -- the directive on the first line tells the example runner
  which command to use.

The statement language is a deliberately small Python subset (Nat equality,
``+``/``*``, ``and``/``or``/``not``, ``And``/``Or``/``Not``, ``forall``...);
anything outside it is rejected with a diagnostic.

Expected outcome
----------------
``checked 2 declaration(s):`` followed by ``add_zero_thm`` and ``refl_thm``;
exit code 0.
"""

from __future__ import annotations

from pylean.api import prove, theorem
from pylean.tactics import induction, intro, rfl, simp


@theorem
def refl_thm(n: Nat):
    return n == n


@prove(refl_thm)
def refl_thm_proof():
    intro("n")
    rfl()


@theorem
def add_zero_thm(n: Nat):
    return n + 0 == n


@prove(add_zero_thm)
def add_zero_thm_proof():
    intro("n")
    induction("n")
    simp()
