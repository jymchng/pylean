"""Extra reduction tests: let-headed applications, recursor/iota edge
cases (under-applied recursors, cross-inductive targets, indexed types),
fuel accounting and normalisation of compound terms.

The basic beta/delta/zeta/iota behaviour is covered in
``test_reduction.py``; this module targets the remaining branches.
"""

import pytest

from pylean.kernel import (
    DEFAULT_FUEL,
    App,
    Const,
    DefDecl,
    Lam,
    Let,
    Pi,
    Reducer,
    ReductionError,
    Sort,
    TypeChecker,
    Var,
    app_n,
    level_one,
    level_zero,
    unfold_app,
)
from pylean.stdlib import build_stdlib

Nat = Const("Nat")
ZERO = Const("Nat.zero")
SUCC = Const("Nat.succ")


def _num(n):
    result = ZERO
    for _ in range(n):
        result = App(SUCC, result)
    return result


def _add(x, y):
    return App(App(Const("Nat.add"), x), y)


def _rec(motive, mz, ms, target):
    """A fully applied Nat.rec (params, motive, methods, target)."""
    return app_n(Const("Nat.rec", (level_one(),)),
                 [motive, mz, ms, target])


_NAT_MOTIVE = Lam("_n", Nat, Nat)
_NAT_ZERO_CASE = ZERO
_NAT_SUCC_CASE = Lam("n", Nat, Lam("ih", Nat, App(SUCC, Var(0))))


@pytest.fixture()
def red(stdlib_env):
    return Reducer(stdlib_env)


# ---------------------------------------------------------------------------
# whnf: let heads, betas and stuck terms
# ---------------------------------------------------------------------------

def test_whnf_reduces_a_let_in_head_position(red):
    """A Let in head position zeta-reduces before the spine is rebuilt."""
    e = App(Let("x", Nat, SUCC, App(Var(0), ZERO)), ZERO)
    assert red.whnf(e) == App(App(SUCC, ZERO), ZERO)


def test_whnf_reduces_a_let_head_with_extra_args(red):
    """Remaining spine arguments survive the zeta step."""
    e = App(Let("x", Nat, SUCC, Var(0)), ZERO)
    assert red.whnf(e) == App(SUCC, ZERO)


def test_whnf_beta_then_keeps_remaining_args(red):
    """Beta consumes one argument; the rest of the spine is preserved."""
    fn = Lam("x", Nat, Var(0))
    e = App(App(fn, ZERO), Var(5))
    assert red.whnf(e) == App(ZERO, Var(5))


def test_whnf_is_identity_on_normal_forms(red):
    """whnf returns the very same object when nothing can reduce."""
    ctor_app = App(SUCC, ZERO)
    assert red.whnf(ctor_app) is ctor_app
    lam = Lam("x", Nat, Var(0))
    assert red.whnf(lam) is lam
    ind = Nat
    assert red.whnf(ind) is ind


def test_whnf_stuck_on_under_applied_recursor(red):
    """A recursor without its full argument spine is stuck."""
    e = App(Const("Nat.rec", (level_one(),)), _NAT_MOTIVE)
    assert red.whnf(e) == e


def test_whnf_stuck_on_recursor_with_variable_target(red):
    """The major premise must be a constructor application."""
    e = _rec(_NAT_MOTIVE, ZERO, _NAT_SUCC_CASE, Var(0))
    assert red.whnf(e) == e


def test_non_reducible_defs_stay_stuck(stdlib_env):
    """DefDecl(reducible=False) is never delta-unfolded."""
    decl = DefDecl("red_extra_opaque", (), Nat, ZERO, reducible=False)
    TypeChecker(stdlib_env).check_declaration(decl)
    stdlib_env.add(decl)
    red = Reducer(stdlib_env)
    e = Const("red_extra_opaque")
    assert red.whnf(e) == e
    assert red.is_constructor_app(e) is None
    # a reducible definition unfolds instead
    assert red.whnf(Const("Nat.add")) != Const("Nat.add")


# ---------------------------------------------------------------------------
# iota edge cases
# ---------------------------------------------------------------------------

def test_recursor_target_is_reduced_before_iota(red):
    """A reducible target is normalised first, then iota fires."""
    e = _rec(_NAT_MOTIVE, ZERO, _NAT_SUCC_CASE, _add(ZERO, ZERO))
    assert red.whnf(e) == ZERO


def test_iota_recursor_applied_to_wrong_inductive_raises(red):
    """A Nat.rec-style recursor fed a constructor of another type fails."""
    # Nat.le.rec: param n, motive, 2 methods, index m, target
    e = app_n(Const("Nat.le.rec"),
              [ZERO, _NAT_MOTIVE, ZERO, ZERO, ZERO, App(SUCC, ZERO)])
    with pytest.raises(ReductionError, match="applied to constructor"):
        red.whnf(e)


def test_iota_under_applied_constructor_raises(red):
    """A target constructor without its parameters cannot iota-reduce."""
    # Nat.le.refl expects the parameter n: apply it to nothing at all
    e = app_n(Const("Nat.le.rec"),
              [ZERO, _NAT_MOTIVE, ZERO, ZERO, ZERO, Const("Nat.le.refl")])
    with pytest.raises(ReductionError, match="under-applied"):
        red.whnf(e)


def test_iota_indexed_recursor_refl_case(red):
    """Nat.le.rec on ``Nat.le.refl n`` reduces to the refl method."""
    m_refl = Const("Nat.zero")
    m_step = Lam("m", Nat, Lam("h", Nat, Lam("ih", Nat, ZERO)))
    e = app_n(Const("Nat.le.rec"),
              [ZERO, _NAT_MOTIVE, m_refl, m_step, ZERO,
               App(Const("Nat.le.refl"), ZERO)])
    assert red.whnf(e) == m_refl


def test_iota_indexed_recursor_recursive_case(red):
    """Nat.le.rec on ``Nat.le.step n m h`` applies the step method to the
    fields and splices in the recursive call for the IH."""
    m_refl = Const("Nat.zero")
    # the step method returns its induction hypothesis unchanged
    m_step = Lam("m", Nat, Lam("h", Nat, Lam("ih", Nat, Var(0))))
    h_proof = App(Const("Nat.le.refl"), ZERO)   # proof of Nat.le 0 0
    target = App(App(App(Const("Nat.le.step"), ZERO), ZERO), h_proof)
    e = app_n(Const("Nat.le.rec"),
              [ZERO, _NAT_MOTIVE, m_refl, m_step, App(SUCC, ZERO), target])
    # the step method forwards the recursive call, which itself reduces
    # (through the refl case) to the refl method
    assert red.whnf(e) == m_refl


# ---------------------------------------------------------------------------
# nf
# ---------------------------------------------------------------------------

def test_nf_normalises_lambda_domains(red):
    """nf descends into the domain of a lambda."""
    e = Lam("x", _add(_num(2), _num(3)), Var(0))
    assert red.nf(e) == Lam("x", _num(5), Var(0))


def test_nf_normalises_pi_domains(red):
    """nf descends into Pi domains and codomains."""
    e = Pi("x", _add(_num(1), _num(2)), Nat)
    assert red.nf(e) == Pi("x", _num(3), Nat)


def test_nf_larger_arithmetic_term(red):
    assert red.nf(_add(_num(10), _num(20))) == _num(30)


def test_nf_nested_arithmetic(red):
    e = _add(_add(_num(1), _num(2)), _add(_num(3), _num(4)))
    assert red.nf(e) == _num(10)


def test_nf_mixed_products_and_sums(red):
    e = App(App(Const("Nat.mul"), _num(2)), _add(_num(3), _num(4)))
    assert red.nf(e) == _num(14)


def test_nf_preserves_stuck_axiom_heads(stdlib_env):
    """Axioms are stuck; nf keeps the application intact."""
    from pylean.kernel import AxiomDecl
    stdlib_env.add(AxiomDecl("red_extra_ax", (), Nat))
    red = Reducer(stdlib_env)
    e = App(SUCC, Const("red_extra_ax"))
    assert red.nf(e) == e


# ---------------------------------------------------------------------------
# fuel
# ---------------------------------------------------------------------------

def test_reducer_default_fuel(red):
    assert red.fuel == DEFAULT_FUEL
    assert red.steps == 0


def test_fuel_exhaustion_names_the_term_and_the_budget(stdlib_env):
    """Running out of fuel is a kernel error that says what it was reducing
    and how much budget it had."""
    from pylean.kernel import KernelError

    red = Reducer(stdlib_env, fuel=2)
    with pytest.raises(ReductionError, match="fuel exhausted") as exc:
        red.whnf(_add(_num(2), _num(3)))
    err = exc.value
    assert isinstance(err, KernelError)
    assert err.kind == "reduction"
    assert err.expr is not None
    assert "(budget 2)" in str(err)
    assert err.expr.to_string() in str(err)
    assert err.render().startswith("KERNEL ERROR (reduction): ")


def test_a_nonterminating_definition_is_a_bounded_kernel_error(stdlib_env):
    """`a := a` unfolds forever, so the budget -- not the wall clock -- is
    what stops it.  The test never waits for a real hang: the fuel is tiny
    and the step count proves the bound."""
    from pylean.kernel import KernelError

    env = stdlib_env
    env.add(DefDecl("self_loop", (), Nat, Const("self_loop")))
    red = Reducer(env, fuel=50)
    with pytest.raises(KernelError, match="fuel exhausted") as exc:
        red.whnf(Const("self_loop"))
    assert "budget 50" in str(exc.value)
    assert "self_loop" in str(exc.value)
    assert red.steps == 51


def test_fuel_large_enough_succeeds(stdlib_env):
    """With enough fuel the full normal form is computed."""
    red = Reducer(stdlib_env, fuel=100_000)
    assert red.nf(_add(_num(5), _num(5))) == _num(10)
    # whnf only reduces the head: the result starts with the successor
    w = red.whnf(_add(_num(5), _num(5)))
    head, args = unfold_app(w)
    assert head == SUCC
    assert len(args) == 1


def test_steps_are_counted(stdlib_env):
    """Every reduction step consumes exactly one unit of fuel."""
    red = Reducer(stdlib_env)
    red.whnf(_add(_num(1), _num(1)))
    assert 0 < red.steps <= DEFAULT_FUEL
    # a second run continues the counter
    before = red.steps
    red.whnf(ZERO)
    assert red.steps == before


def test_reduction_error_carries_an_optional_expression():
    err = ReductionError("boom", Var(0))
    assert str(err) == "boom"
    assert err.expr == Var(0)
    assert ReductionError("boom").expr is None


# ---------------------------------------------------------------------------
# helpers used by tactics
# ---------------------------------------------------------------------------

def test_is_constructor_app_positive_and_negative(red):
    assert red.is_constructor_app(App(SUCC, ZERO)) == (SUCC, [ZERO])
    assert red.is_constructor_app(Nat) is None          # inductive, not ctor
    assert red.is_constructor_app(Const("Nat.add")) is None  # unfolds to Lam
    assert red.is_constructor_app(Var(0)) is None


def test_whnf_zeta_reduces_a_bare_let(red):
    """A top-level Let is zeta-reduced by whnf itself."""
    e = Let("x", Nat, ZERO, App(SUCC, Var(0)))
    assert red.whnf(e) == App(SUCC, ZERO)


def test_is_lambda(red):
    """is_lambda whnf-reduces before inspecting the head."""
    assert red.is_lambda(Lam("x", Nat, Var(0)))
    assert not red.is_lambda(ZERO)


def test_iota_index_args_of_under_applied_constructor_raise(red):
    """A constructor applied to fewer arguments than its telescope has
    cannot have its index arguments computed."""
    e = app_n(Const("Nat.le.rec"),
              [ZERO, _NAT_MOTIVE, ZERO, ZERO, ZERO,
               App(Const("Nat.le.step"), ZERO)])
    with pytest.raises(ReductionError, match="index arguments"):
        red.whnf(e)
