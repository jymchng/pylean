"""The ``tauto`` tactic: bounded intuitionistic propositional search.

What it demonstrates
--------------------
* ``tauto`` is a depth-limited search (``MAX_DEPTH = 12``) over the ordinary
  tactics ``intro``, ``constructor``, ``left``, ``right``, ``assumption``,
  ``exfalso`` and ``contradiction``.  It only succeeds when it builds a
  complete proof term.
* Because it searches with real tactics, the proof it finds is a normal
  kernel-checked term -- the automation is untrusted and can only fail, not
  lie.

What it does *not* do: there is no conjunction elimination or
hypothesis-as-function application in the search, so goals that need to
destruct an ``And`` hypothesis are out of scope (see the conjunction and
disjunction examples for those, done with explicit terms).

Expected outcome
----------------
Both tautologies are proved; exits 0.
"""

from pylean.kernel import level_zero
from pylean.logic.named import napp, nconst, npi, nvar, to_de_brujin, NSort
from pylean.stdlib import build_stdlib
from pylean.tactics import ProofRunner, tauto

env = build_stdlib()
PROP = NSort(level_zero())


def prove(name: str, statement, script) -> object:
    term = ProofRunner(env).run(name, statement, script)
    print("proved %-12s : %s" % (name, term.to_string()[:90]))
    return term


# ---------------------------------------------------------------------------
# 1. A -> A or B
# ---------------------------------------------------------------------------
stmt_or = to_de_brujin(
    npi("A", PROP, npi("B", PROP,
        npi("h", nvar("A"), napp(nconst("Or"), nvar("A"), nvar("B"))))),
    [])
prove("tauto_or", stmt_or, tauto)


# ---------------------------------------------------------------------------
# 2. A -> B -> A and B
# ---------------------------------------------------------------------------
stmt_and = to_de_brujin(
    npi("A", PROP, npi("B", PROP,
        npi("a", nvar("A"),
            npi("b", nvar("B"),
                napp(nconst("And"), nvar("A"), nvar("B")))))),
    [])
prove("tauto_and", stmt_and, tauto)
print("all tauto examples checked by the kernel")
