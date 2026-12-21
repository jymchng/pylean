"""Disjunction: introduction with ``left``/``right`` and elimination.

What it demonstrates
--------------------
* ``Or`` has two constructors, ``Or.inl`` and ``Or.inr``; the tactics
  ``left`` and ``right`` pick one and leave the payload as a subgoal.
* Elimination goes through ``Or.rec``.  The standard library wraps it as
  ``or_elim : A or B -> (A -> C) -> (B -> C) -> C`` shaped as
  ``Pi A B C, (A -> C) -> (B -> C) -> Or A B -> C``; the proof below applies
  it with a hand-built kernel term.  (The tactic engine cannot destruct an
  ``Or`` hypothesis directly -- only ``Nat``, ``Bool`` and ``List`` are
  supported by ``cases`` -- so this is the honest way to do it.)

Expected outcome
----------------
All three theorems are accepted by the kernel and printed; exits 0.
"""

from pylean.kernel import level_zero
from pylean.logic.named import (napp, nconst, nlam, npi, nvar, to_de_brujin,
                               NSort)
from pylean.stdlib import build_stdlib
from pylean.tactics import ProofRunner, assumption, exact, intro, left, right

env = build_stdlib()
PROP = NSort(level_zero())


def prove(name: str, statement, script) -> object:
    term = ProofRunner(env).run(name, statement, script)
    print("proved %-12s : %s" % (name, term.to_string()[:90]))
    return term


def or_ty(a, b):
    return napp(nconst("Or"), a, b)


# ---------------------------------------------------------------------------
# 1. Left introduction: A -> A or B
# ---------------------------------------------------------------------------
stmt_left = to_de_brujin(
    npi("A", PROP, npi("B", PROP, npi("h", nvar("A"), or_ty(nvar("A"),
                                                             nvar("B"))))),
    [])
prove("or_inl", stmt_left,
      lambda: (intro("A"), intro("B"), intro("h"), left(), assumption()))


# ---------------------------------------------------------------------------
# 2. Right introduction: B -> A or B
# ---------------------------------------------------------------------------
stmt_right = to_de_brujin(
    npi("A", PROP, npi("B", PROP, npi("h", nvar("B"), or_ty(nvar("A"),
                                                            nvar("B"))))),
    [])
prove("or_inr", stmt_right,
      lambda: (intro("A"), intro("B"), intro("h"), right(), assumption()))


# ---------------------------------------------------------------------------
# 3. Elimination: A or B -> B or A
# ---------------------------------------------------------------------------
stmt_comm = to_de_brujin(
    npi("A", PROP, npi("B", PROP,
        npi("h", or_ty(nvar("A"), nvar("B")), or_ty(nvar("B"), nvar("A"))))),
    [])


def or_comm():
    intro("A")
    intro("B")
    intro("h")
    # or_elim A B (B or A) (fun a => Or.inr a) (fun b => Or.inl b) h
    elim = napp(
        nconst("or_elim"),
        nvar("A"), nvar("B"), or_ty(nvar("B"), nvar("A")),
        nlam("a", nvar("A"),
             napp(nconst("Or.inr"), nvar("B"), nvar("A"), nvar("a"))),
        nlam("b", nvar("B"),
             napp(nconst("Or.inl"), nvar("B"), nvar("A"), nvar("b"))),
        nvar("h"))
    exact(to_de_brujin(elim, ["h", "B", "A"]))


prove("or_comm", stmt_comm, or_comm)
print("all disjunction examples checked by the kernel")
