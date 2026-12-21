"""Implication: reflexivity and transitivity, proved with the tactic engine.

What it demonstrates
--------------------
* A statement is an ordinary kernel expression (``Pi``, ``Var``, ``App``...).
  Here it is built with the *named* term helpers in ``pylean.logic.named``,
  which convert names to de Bruijn indices for us.
* ``ProofRunner.run`` executes a tactic script and hands the resulting proof
  term to the trusted kernel, which type-checks it against the statement.
* ``intro`` opens a ``Pi`` binder, ``assumption`` closes a goal that is
  literally one of the hypotheses, and ``exact`` accepts a proof term.

Expected outcome
----------------
Both theorems are accepted (no exception, proof terms printed); the script
exits 0.
"""

from pylean.kernel import level_zero
from pylean.logic.named import napp, npi, nvar, to_de_brujin, NSort
from pylean.stdlib import build_stdlib
from pylean.tactics import ProofRunner, assumption, exact, intro

env = build_stdlib()
PROP = NSort(level_zero())


def prove(name: str, statement, script) -> object:
    """Run ``script`` against ``statement``; the kernel checks the result."""
    term = ProofRunner(env).run(name, statement, script)
    print("proved %-12s : %s" % (name, term.to_string()[:90]))
    return term


# ---------------------------------------------------------------------------
# 1. Reflexivity: A -> A
# ---------------------------------------------------------------------------
# npi builds a Pi binder (implication is a Pi whose domain is a proposition).
stmt_id = to_de_brujin(npi("A", PROP, npi("h", nvar("A"), nvar("A"))), [])
prove("imp_id", stmt_id, lambda: (intro("A"), intro("h"), assumption()))


# ---------------------------------------------------------------------------
# 2. Transitivity: (A -> B) -> (B -> C) -> A -> C
# ---------------------------------------------------------------------------
body = npi("ha", nvar("A"), nvar("C"))
body = npi("hbc", npi("_", nvar("B"), nvar("C")), body)
body = npi("hab", npi("_", nvar("A"), nvar("B")), body)
body = npi("C", PROP, body)
body = npi("B", PROP, body)
body = npi("A", PROP, body)
stmt_trans = to_de_brujin(body, [])


def transitivity():
    intro("A")
    intro("B")
    intro("C")
    intro("hab")
    intro("hbc")
    intro("ha")
    # The local context is innermost first: ha, hbc, hab, C, B, A.
    # The proof term is hbc (hab ha); converting it with the same stack
    # computes the de Bruijn indices.
    proof = to_de_brujin(
        napp(nvar("hbc"), napp(nvar("hab"), nvar("ha"))),
        ["ha", "hbc", "hab", "C", "B", "A"])
    exact(proof)


prove("imp_trans", stmt_trans, transitivity)
print("all implication examples checked by the kernel")
