"""Fuzz test: the kernel never accepts an ill-typed term.

The kernel is the trusted core, so ``TypeChecker.check_proof`` rejecting
ill-typed terms is a *property*, not an example.  ``tests/soundness`` and
``test_typecheck.py`` pin it on hand-written cases; this file mutates real
proof terms systematically instead.

Every mutation is a small structural edit of a standard-library proof term
(the ``value`` of a ``TheoremDecl``, which the kernel checked when the
library was built):

* swap a bound-variable index,
* change a ``Const`` name,
* drop an application argument,
* replace a ``Pi`` domain,
* rename a binder (alpha-renaming, which conversion must accept).

For each mutant one of two things must happen: the kernel rejects it, or it
accepts it and the mutant is definitionally equal to the original.  Anything
else -- accepted but not equal -- would mean the kernel admitted a term it
cannot justify, and the test fails naming the declaration, the mutation
site and the mutant.

Only theorem *proof terms* are mutated, not the values of type-level
definitions: a mutation such as ``Not``'s domain ``A -> Bool -> False`` is a
well-typed but different type, which the kernel rightly accepts.  That is a
property of the mutation, not a soundness bug, so the corpus is the proofs.

The run is deterministic: each declaration's mutations come from a stream
seeded by the run seed and its name, so a failure reproduces exactly and a
new declaration does not reshuffle the others; the count is small enough to
finish in well under a second.
"""

import random

from tests.helpers import census

from pylean.kernel import (
    App,
    Const,
    KernelError,
    Lam,
    Let,
    Pi,
    Sort,
    TypeChecker,
    Var,
    level_zero,
)

# The seed and the per-declaration mutation count are fixed so a failure is
# reproducible. Each declaration draws from its own stream, seeded by the run
# seed and the declaration's name, so adding a theorem to the standard library
# adds its mutants without reshuffling every other declaration's.
SEED = 20240617
MUTANTS_PER_DECL = 6


# ---------------------------------------------------------------------------
# structural traversal
# ---------------------------------------------------------------------------

def _paths(e):
    """Every node position, as child indices from the root (root is ())."""
    yield ()
    for i, child in enumerate(e.children()):
        for path in _paths(child):
            yield (i,) + path


def _node_at(e, path):
    for i in path:
        e = list(e.children())[i]
    return e


def _replace(e, path, change):
    """Rebuild ``e`` with the node at ``path`` replaced by ``change(node)``."""
    if not path:
        return change(e)
    head, rest = path[0], path[1:]
    if isinstance(e, App):
        if head == 0:
            return App(_replace(e.fn, rest, change), e.arg)
        return App(e.fn, _replace(e.arg, rest, change))
    if isinstance(e, Lam):
        if head == 0:
            return Lam(e.name, _replace(e.domain, rest, change), e.body, e.info)
        return Lam(e.name, e.domain, _replace(e.body, rest, change), e.info)
    if isinstance(e, Pi):
        if head == 0:
            return Pi(e.name, _replace(e.domain, rest, change), e.codomain,
                      e.info)
        return Pi(e.name, e.domain, _replace(e.codomain, rest, change), e.info)
    if isinstance(e, Let):
        if head == 0:
            return Let(e.name, _replace(e.type, rest, change), e.value, e.body)
        if head == 1:
            return Let(e.name, e.type, _replace(e.value, rest, change), e.body)
        return Let(e.name, e.type, e.value, _replace(e.body, rest, change))
    raise AssertionError("no children for %r at %r" % (e, path))


# ---------------------------------------------------------------------------
# mutation
# ---------------------------------------------------------------------------

def _sites(e):
    """Every (operator, path) pair that can be applied to ``e``."""
    sites = []
    for path in _paths(e):
        node = _node_at(e, path)
        if isinstance(node, Var):
            sites.append(("var", path))
        if isinstance(node, Const):
            sites.append(("const", path))
        if isinstance(node, App):
            sites.append(("drop", path))
        if isinstance(node, Pi):
            sites.append(("pi", path))
        if isinstance(node, (Lam, Pi)):
            sites.append(("rename", path))
    return sites


def _mutate(e, rng, const_names, tc=None):
    """Apply one random mutation.  Returns ``(mutant, description)``."""
    op, path = rng.choice(_sites(e))
    node = _node_at(e, path)

    if op == "var":
        new = 1 if node.index == 0 else rng.choice([node.index - 1,
                                                    node.index + 1])
        return (_replace(e, path, lambda n: Var(new)),
                "swap bound var %d -> %d at %r" % (node.index, new, path))

    if op == "const":
        pool = [n for n in const_names if n != node.name]
        # Select by the local stream without consuming extra draws to shuffle
        # a pool whose size changes when the declaration corpus grows.
        name = pool[rng.randrange(len(pool))]
        if tc is not None:
            # a replacement with the *same* type would still be a valid
            # proof (e.g. an alias theorem), so prefer a different type:
            # the mutant is then genuinely ill-typed and must be rejected
            for cand in pool:
                try:
                    same = tc.is_def_eq(tc.infer(Const(cand)),
                                        tc.infer(Const(node.name)))
                except KernelError:
                    same = False
                if not same:
                    name = cand
                    break
        return (_replace(e, path, lambda n: Const(name)),
                "change Const %s -> %s at %r" % (node.name, name, path))

    if op == "drop":
        return (_replace(e, path, lambda n: n.fn),
                "drop one argument at %r" % (path,))

    if op == "pi":
        replacements = [Const("Nat"), Const("Bool"), Sort(level_zero())]
        domain = rng.choice([r for r in replacements if r != node.domain])
        return (_replace(e, path,
                         lambda n: Pi(n.name, domain, n.codomain, n.info)),
                "replace Pi domain %s -> %s at %r"
                % (node.domain.to_string(), domain.to_string(), path))

    # rename: alpha-renaming is a no-op up to definitional equality, so this
    # is the operator that exercises the "accepted and defeq" half.
    name = node.name + "_mut"
    if isinstance(node, Lam):
        return (_replace(e, path,
                         lambda n: Lam(name, n.domain, n.body, n.info)),
                "rename Lam binder %s -> %s at %r" % (node.name, name, path))
    return (_replace(e, path,
                     lambda n: Pi(name, n.domain, n.codomain, n.info)),
            "rename Pi binder %s -> %s at %r" % (node.name, name, path))


# ---------------------------------------------------------------------------
# the property
# ---------------------------------------------------------------------------

def _short(e, limit=400):
    text = e.to_string()
    return text if len(text) <= limit else text[:limit] + "..."


def _run_fuzz(env, seed=SEED, per_decl=MUTANTS_PER_DECL):
    """Mutate ``per_decl`` times each proof term and return the outcome counts.

    Fails (with the offending mutant in the message) if the kernel accepts a
    mutant that is not definitionally equal to the original.
    """
    tc = TypeChecker(env)
    proofs = census.theorem_proofs(env)
    # a floor, not an exact count (tests/helpers/census.py): a new theorem
    # widens the sweep without an edit here, a removed one fails it
    assert len(proofs) >= census.MIN_PROOFS, \
        "the standard library has fewer theorem proof terms than the floor"
    const_names = sorted(env.decl_names())

    # Baseline: every original must be accepted, or a rejection below would
    # say nothing about the mutation.
    for d in proofs:
        tc.check_proof(d.value, d.type)

    stats = {"rejected": 0, "accepted_defeq": 0, "accepted_unsound": 0}
    for decl in proofs:
        # One stream per declaration: a string seed is hashed by
        # random.seed deterministically (sha512), and the name makes the
        # stream independent of the corpus size.
        rng = random.Random("%d:%s" % (seed, decl.name))
        for i in range(per_decl):
            mutant, description = _mutate(decl.value, rng, const_names, tc)
            try:
                tc.check_proof(mutant, decl.type)
            except KernelError:
                # A kernel rejection, including a de Bruijn index outside the
                # local context (tests/kernel/test_free_vars.py): a mutation
                # must never surface as a bare Python exception.
                stats["rejected"] += 1
                continue
            if tc.is_def_eq(mutant, decl.value):
                stats["accepted_defeq"] += 1
                continue
            stats["accepted_unsound"] += 1
            raise AssertionError(
                "mutant #%d of %s (seed %d) was accepted but is not "
                "definitionally equal to the original\n"
                "  declaration: %s\n"
                "  mutation:    %s\n"
                "  mutant:      %s\n"
                "  original:    %s"
                % (i, decl.name, seed, decl.name, description,
                   _short(mutant), _short(decl.value)))
    return stats


def _mutant_count(env):
    """How many mutants the sweep runs: one stream per theorem proof term."""
    return len(census.theorem_proofs(env)) * MUTANTS_PER_DECL


def test_kernel_never_accepts_an_ill_typed_mutation(stdlib_env):
    """Every mutant is rejected, or accepted and definitionally equal."""
    stats = _run_fuzz(stdlib_env)
    total = _mutant_count(stdlib_env)
    print("kernel fuzz: %d mutants (seed %d): %d rejected, "
          "%d accepted and definitionally equal, %d accepted and not equal"
          % (total, SEED, stats["rejected"], stats["accepted_defeq"],
             stats["accepted_unsound"]))
    assert stats["accepted_unsound"] == 0
    assert stats["rejected"] + stats["accepted_defeq"] == total
    # The alpha-renamings must exercise the accepted-and-equal branch: a
    # sweep where nothing is ever accepted would not prove the comparison.
    assert stats["accepted_defeq"] > 0


def test_the_fuzz_run_is_reproducible(stdlib_env):
    """The same seed gives the same counts, so a failure reproduces exactly."""
    assert _run_fuzz(stdlib_env) == _run_fuzz(stdlib_env)
