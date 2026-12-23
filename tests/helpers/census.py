"""The standard library census, in one place.

Several tests read the shape of the standard library: the printer round-trip
covers every declaration and every term, the fuzz sweep mutates theorem proof
terms, and the CLI's ``search`` counts its matches.  Pinning those numbers as
exact values inside each test made every stdlib addition a multi-file edit and
a merge-queue conflict, and an exact count cannot tell a *removal* from a stale
number.

The floors below are the census measured at the commit this file was last
updated.  A test asserts ``>=``, so adding a declaration keeps every test green
without an edit, while removing one drops below the floor and fails.
Re-measure and raise a floor when a landing really grows the library:

    PYTHONPATH=src python -c "from tests.helpers.census import report; report()"
"""

from pylean.kernel.environment import TheoremDecl
from pylean.stdlib import build_stdlib

# Measured at 9e2cdaa: 85 declarations, 136 type/value terms, 38 theorem proof
# terms, 9 `mul` search matches.
MIN_DECLARATIONS = 85
MIN_TERMS = 136
MIN_PROOFS = 38
MIN_SEARCH_MUL = 9


def stdlib_census(env=None):
    """``(declarations, terms)``: how many names the library declares, and how
    many type/value expressions the printer round-trip has to cover."""
    if env is None:
        env = build_stdlib()
    names = env.decl_names()
    terms = 0
    for name in names:
        decl = env.get(name)
        for expr in (decl.type, getattr(decl, "value", None)):
            if expr is not None:
                terms += 1
    return len(names), terms


def theorem_proofs(env):
    """The theorem declarations that carry a proof term, in name order.

    This is the fuzz sweep's corpus: a theorem with a proof is what can be
    mutated, and anything else (a definition, an axiom, a constructor) is not
    a proof of a proposition.
    """
    out = []
    for name in sorted(env.decl_names()):
        decl = env.find(name)
        if isinstance(decl, TheoremDecl) and decl.value is not None:
            out.append(decl)
    return out


def search_matches(pattern, env=None):
    """How many declarations ``pylean search PATTERN`` lists."""
    if env is None:
        env = build_stdlib()
    needle = pattern.lower()
    return sum(1 for name in env.decl_names() if needle in name.lower())


def report():
    """Print the census the floors are measured from."""
    env = build_stdlib()
    declarations, terms = stdlib_census(env)
    print("declarations: %d (floor %d)" % (declarations, MIN_DECLARATIONS))
    print("terms: %d (floor %d)" % (terms, MIN_TERMS))
    print("theorem proofs: %d (floor %d)"
          % (len(theorem_proofs(env)), MIN_PROOFS))
    print("search mul: %d (floor %d)"
          % (search_matches("mul", env), MIN_SEARCH_MUL))
