"""A free variable outside the local context is a kernel error.

The type checker walks de Bruijn indices against a `LocalContext`.  An index
past the end of the context is not a Python accident - it is an ill-scoped
term, and the trusted core has to reject it with its own structured error
(`KernelError`, kind `scope`), never with `LocalContext.get`'s `IndexError`
(traceback) and never by accepting it.

The same index can hide in a `Pi` domain or under a lambda binder, so each is
checked here, and a well-scoped term is the control that the rejection is not
the only outcome.
"""

import pytest

from pylean.kernel import (
    Const,
    KernelError,
    Lam,
    LocalContext,
    Pi,
    Sort,
    TypeChecker,
    Var,
    level_zero,
)


@pytest.fixture()
def checker(stdlib_env):
    return TypeChecker(stdlib_env)


def test_a_var_past_the_context_is_a_kernel_error(checker):
    """`Var(0)` with no binders is a free variable."""
    with pytest.raises(KernelError) as exc:
        checker.infer(Var(0))
    assert exc.value.kind == "scope"
    assert str(exc.value) == (
        "free variable Var(0) outside the local context (0 entries)")


def test_a_var_past_the_context_in_a_pi_domain(checker):
    """The domain of a `Pi` is checked in the outer context."""
    with pytest.raises(KernelError) as exc:
        checker.infer(Pi("x", Var(0), Const("Nat")))
    assert exc.value.kind == "scope"
    assert "free variable Var(0)" in str(exc.value)


def test_a_var_past_the_context_in_a_lambda_body(checker):
    """One binder is in scope under a lambda, so `Var(1)` is free."""
    with pytest.raises(KernelError) as exc:
        checker.infer(Lam("x", Const("Nat"), Var(1)))
    assert exc.value.kind == "scope"
    assert str(exc.value) == (
        "free variable Var(1) outside the local context (1 entries)")


def test_check_rejects_a_free_variable_too(checker):
    """The checking direction goes through the same index walk."""
    with pytest.raises(KernelError) as exc:
        checker.check(Var(0), Const("Nat"))
    assert exc.value.kind == "scope"


def test_a_well_scoped_term_still_checks(checker):
    """The control: the identity function on `Nat` is fine."""
    ty = checker.infer(Lam("x", Const("Nat"), Var(0)))
    assert ty == Pi("x", Const("Nat"), Const("Nat"))
    ctx = LocalContext().push("x", Const("Nat"))
    assert checker.infer(Var(0), ctx) == Const("Nat")
    assert checker.infer(Sort(level_zero())) == Sort(level_zero().succ())
