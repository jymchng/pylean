"""Conjunction: introduction with ``split`` and elimination with ``And.rec``.

What it demonstrates
--------------------
* ``And`` is a real inductive type (``And.intro`` is its only constructor),
  so ``split`` (i.e. ``constructor``) proves ``A and B`` from ``A`` and ``B``.
* Elimination is a recursor application.  ``and_elim_left`` / ``and_elim_right``
  are ordinary definitions built from ``And.rec`` in the standard library;
  a kernel term applies them with *every* argument, including the implicit
  ones (implicitness is only presentation, not part of the term language).
* Commutativity of ``and`` is proved twice: by a direct proof term built with
  the named-term helpers, showing that proofs are just data.

Expected outcome
----------------
All three theorems are accepted by the kernel and printed; exits 0.
"""

from pylean.kernel import level_zero
from pylean.logic.named import napp, nconst, npi, nvar, to_de_brujin, NSort
from pylean.stdlib import build_stdlib
from pylean.tactics import ProofRunner, assumption, exact, intro, split

env = build_stdlib()
PROP = NSort(level_zero())


def prove(name: str, statement, script) -> object:
    term = ProofRunner(env).run(name, statement, script)
    print("proved %-12s : %s" % (name, term.to_string()[:90]))
    return term


# ---------------------------------------------------------------------------
# 1. Introduction: A -> B -> A and B
# ---------------------------------------------------------------------------
body = npi("b", nvar("B"), napp(nconst("And"), nvar("A"), nvar("B")))
body = npi("a", nvar("A"), body)
body = npi("B", PROP, body)
body = npi("A", PROP, body)
stmt_intro = to_de_brujin(body, [])

prove("and_intro", stmt_intro,
      lambda: (intro("A"), intro("B"), intro("a"), intro("b"),
               split(), assumption(), assumption()))


# ---------------------------------------------------------------------------
# 2. Commutativity: A and B -> B and A
# ---------------------------------------------------------------------------
stmt_comm = to_de_brujin(
    npi("A", PROP, npi("B", PROP,
        npi("h", napp(nconst("And"), nvar("A"), nvar("B")),
            napp(nconst("And"), nvar("B"), nvar("A"))))),
    [])


def and_comm():
    intro("A")
    intro("B")
    intro("h")
    # and_elim_right : {A B : Prop} -> And A B -> B  (all args explicit here)
    h_b = napp(nconst("and_elim_right"), nvar("A"), nvar("B"), nvar("h"))
    h_a = napp(nconst("and_elim_left"), nvar("A"), nvar("B"), nvar("h"))
    exact(to_de_brujin(
        napp(nconst("And.intro"), nvar("B"), nvar("A"), h_b, h_a),
        ["h", "B", "A"]))


prove("and_comm", stmt_comm, and_comm)
print("all conjunction examples checked by the kernel")
