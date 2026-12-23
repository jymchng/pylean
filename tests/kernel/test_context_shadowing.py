"""Local-context lookup when a binder name is shadowed.

A ``LocalContext`` holds declarations innermost-first and may hold the same
*name* more than once - ``n : Nat`` and then ``n : Bool`` - because names are
only for the reader while de Bruijn indices are what the kernel resolves.
Two lookups exist and they answer different questions:

* ``get(i)`` is indexing: ``Var(i)``, so ``get(0)`` is the most recent binder;
* ``find(name)`` is name resolution: the innermost declaration of that name,
  which is the one a reader's name refers to (the rule
  ``cli/certificate.py`` and ``interactive/pretty.py`` use too).

A bug that made either return the other binder would type a term in the wrong
hypothesis, which is the most dangerous kind in the trusted core, so both are
pinned here, together with the past-the-end case: the checker turns a free
de Bruijn index into ``KernelError`` (kind ``scope``), not ``IndexError``.

``LocalContext.get`` itself is the raw accessor and still raises ``IndexError``
past the end (``tests/kernel/test_context.py`` pins that): ``context.py``
cannot import ``errors.py``, because ``errors.py`` imports ``context``, so the
type checker is the layer that converts it - and it does, which is what the
last test asserts.
"""

import pytest

from pylean.kernel import (
    App,
    Const,
    Environment,
    KernelError,
    LocalContext,
    TypeChecker,
    Var,
)

NAT = Const("Nat")
BOOL = Const("Bool")


def _shadowed():
    """`n : Nat` then `n : Bool`: the inner `n` is Var(0)."""
    return LocalContext().push("n", NAT).push("n", BOOL)


# ---------------------------------------------------------------------------
# indexing: get(i) is Var(i), innermost first
# ---------------------------------------------------------------------------


def test_index_lookup_returns_the_innermost_declaration_first():
    ctx = _shadowed()
    assert len(ctx) == 2
    assert ctx.get(0).name == "n"
    assert ctx.get(0).type == BOOL      # the most recent binder
    assert ctx.get(1).name == "n"
    assert ctx.get(1).type == NAT       # the one it shadows
    # types_and_values is the same order as get(), so the two cannot drift.
    assert [(i, d.type) for i, d in ctx.types_and_values()] == \
        [(0, BOOL), (1, NAT)]


def test_name_lookup_returns_the_innermost_declaration():
    ctx = _shadowed()
    found = ctx.find("n")
    assert found is not None
    index, decl = found
    assert index == 0                  # the index a reader's `n` denotes
    assert decl.type == BOOL
    assert ctx.has_name("n") is True
    assert ctx.find("missing") is None
    # A shadowed name is taken, whatever its index: a fresh one is derived.
    assert ctx.fresh_name("n") == "n_1"
    assert ctx.fresh_name("x") == "x"


def test_three_times_shadowed():
    """Three binders of one name: indexing walks all three, name lookup is
    still the innermost."""
    third = App(Const("List"), NAT)
    ctx = LocalContext().push("n", NAT).push("n", BOOL).push("n", third)
    assert len(ctx) == 3
    assert [ctx.get(i).type for i in range(3)] == [third, BOOL, NAT]
    found = ctx.find("n")
    assert found is not None
    assert found[0] == 0
    assert found[1].type == third
    assert ctx.fresh_name("n") == "n_1"


# ---------------------------------------------------------------------------
# the checker resolves through the same order
# ---------------------------------------------------------------------------


def test_type_checker_uses_the_index_not_the_name():
    """Var(0) gets the innermost binder's type and Var(1) the shadowed one.

    This is the property the two lookups above exist for: if the checker
    resolved a variable by name it would answer Bool for both.
    """
    ctx = _shadowed()
    checker = TypeChecker(Environment())
    assert checker.infer(Var(0), ctx) == BOOL
    assert checker.infer(Var(1), ctx) == NAT


def test_lookup_past_the_end_is_a_kernel_error():
    """Var(2) in a two-entry context is a free variable: KernelError, not a
    Python IndexError leaking out of LocalContext.get."""
    ctx = _shadowed()
    checker = TypeChecker(Environment())
    with pytest.raises(KernelError) as exc:      # IndexError would not match
        checker.infer(Var(2), ctx)
    err = exc.value
    assert err.kind == "scope"
    assert "free variable Var(2)" in err.message
    assert "outside the local context (2 entries)" in err.message
