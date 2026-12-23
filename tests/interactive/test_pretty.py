"""Tests for the pretty printer (pylean.interactive.pretty).

Covers ``pretty`` on every kernel expression node, the binder-name
tracking, ``pretty_context``, ``pretty_goal``, ``pretty_state`` and
``_binder_unused``.
"""
import pytest

from pylean.kernel import (
    App,
    BinderInfo,
    Const,
    Lam,
    Let,
    LocalContext,
    Meta,
    Pi,
    Sort,
    Var,
    level_one,
    level_param,
    level_succ,
    level_zero,
)
from pylean.interactive.pretty import (
    _binder_unused,
    context_names,
    pretty,
    pretty_context,
    pretty_goal,
    pretty_state,
)
from pylean.elaboration.metavariables import MetaContext
from pylean.tactics.engine import CURRENT, Goal, ProofState
from pylean.tactics import induction, intro

NAT = Const("Nat")
ZERO = Const("Nat.zero")


def _eq(a, b):
    return App(App(App(Const("Eq", (level_one(),)), NAT), a), b)


def _make_state(env, statement, theorem_name="t"):
    """A ProofState over one root goal (mirrors the tactics-test helper)."""
    metas = MetaContext()
    root = metas.new_meta(statement, 0)
    return ProofState(env, metas, Goal(LocalContext(), statement, root,
                                       theorem_name), theorem_name)


# ---------------------------------------------------------------------------
# pretty: sorts and variables
# ---------------------------------------------------------------------------


def test_pretty_sort_zero_is_prop():
    assert pretty(Sort(level_zero())) == "Prop"


def test_pretty_sort_one_is_type():
    assert pretty(Sort(level_one())) == "Type"


def test_pretty_higher_sorts_are_indexed_types():
    assert pretty(Sort(level_succ(level_one()))) == "Type 1"


def test_pretty_parametric_sort():
    assert pretty(Sort(level_param("u"))) == "Sort u"


def test_pretty_var_with_names():
    names = ["x", "y", "z"]          # outermost first
    assert pretty(Var(0), names) == "z"
    assert pretty(Var(1), names) == "y"
    assert pretty(Var(2), names) == "x"


def test_pretty_var_without_name():
    assert pretty(Var(5)) == "#5"
    assert pretty(Var(0)) == "#0"


# ---------------------------------------------------------------------------
# pretty: constants and applications
# ---------------------------------------------------------------------------


def test_pretty_const_without_levels():
    assert pretty(Const("Nat.zero")) == "Nat.zero"


def test_pretty_const_with_levels():
    assert pretty(Const("Eq", (level_one(),))) == "Eq.{1}"


def test_pretty_const_with_several_levels():
    expr = Const("SomeC", (level_param("u"), level_one()))
    assert pretty(expr) == "SomeC.{u,1}"


def test_pretty_application_is_flat_and_parenthesised():
    expr = App(App(Const("Nat.add"), Var(0)), ZERO)
    assert pretty(expr) == "(Nat.add #0 Nat.zero)"


def test_pretty_nested_lambdas_accumulate_names():
    expr = Lam("x", NAT, Lam("y", NAT, Var(1)))
    assert pretty(expr) == "fun (x : Nat) => fun (y : Nat) => x"


def test_pretty_lam_with_loose_var():
    expr = Lam("x", NAT, Var(0))
    assert pretty(expr) == "fun (x : Nat) => x"


# ---------------------------------------------------------------------------
# pretty: pi binders
# ---------------------------------------------------------------------------


def test_pretty_pi_with_used_binder():
    expr = Pi("n", NAT, Var(0))
    assert pretty(expr) == "(n : Nat) -> n"


def test_pretty_pi_with_unused_binder_is_arrow():
    expr = Pi("n", NAT, NAT)
    assert pretty(expr) == "Nat -> Nat"


def test_pretty_pi_binder_names_reach_the_body():
    """The outer binder 'a' is used inside (Var(1) = a); the inner binder
    'b' is not, so it renders as a plain arrow."""
    expr = Pi("a", NAT, Pi("b", NAT, Var(1)))
    assert pretty(expr) == "(a : Nat) -> Nat -> a"


def test_pretty_pi_implicit_binder_marker():
    """Implicit binders open with '{' (the closing bracket stays ')')."""
    expr = Pi("n", NAT, Var(0), BinderInfo.IMPLICIT)
    out = pretty(expr)
    assert out.startswith("{n : Nat)")


def test_pretty_docstring_statement_shape():
    """The tutorial goal n + 0 = n (the Pi binder renders as an arrow)."""
    expr = Pi("n", NAT, _eq(App(App(Const("Nat.add"), Var(0)), ZERO),
                            Var(0)))
    assert pretty(expr) == "Nat -> (Eq.{1} Nat (Nat.add n Nat.zero) n)"


# ---------------------------------------------------------------------------
# pretty: let, meta and fallback
# ---------------------------------------------------------------------------


def test_pretty_let():
    expr = Let("x", NAT, ZERO, App(Const("Nat.succ"), Var(0)))
    assert pretty(expr) == "let x : Nat := Nat.zero in (Nat.succ x)"


def test_pretty_meta():
    assert pretty(Meta(3)) == "?m3"
    assert pretty(Meta(0)) == "?m0"


def test_pretty_let_names_reach_the_body():
    expr = Let("x", NAT, ZERO, Var(0))
    assert pretty(expr) == "let x : Nat := Nat.zero in x"


def test_pretty_combined_expression():
    """fun (n : Nat) => let m : Nat := n in m is rendered fully."""
    expr = Lam("n", NAT, Let("m", NAT, Var(0), Var(0)))
    assert pretty(expr) == ("fun (n : Nat) => "
                            "let m : Nat := n in m")


# ---------------------------------------------------------------------------
# _binder_unused
# ---------------------------------------------------------------------------


def test_binder_unused_without_variable():
    assert _binder_unused(Const("Nat")) is True
    assert _binder_unused(Sort(level_zero())) is True


def test_binder_unused_with_direct_variable():
    assert _binder_unused(Var(0)) is False


def test_binder_unused_under_lam_binder():
    """Var(1) under one Lam binder refers to the outer variable."""
    assert _binder_unused(Lam("x", Const("Nat"), Var(1))) is False


def test_binder_unused_accounts_for_binder_depth():
    """occurs_with_lift compares against the *tree* depth, so a variable
    inside an application spine is not detected (documented behaviour)."""
    assert _binder_unused(App(NAT, Var(0))) is True


# ---------------------------------------------------------------------------
# pretty_context
# ---------------------------------------------------------------------------


def test_pretty_context_without_values():
    ctx = LocalContext().push("y", NAT).push("x", NAT)
    assert pretty_context(ctx) == "y : Nat\nx : Nat"


def test_pretty_context_with_values():
    ctx = LocalContext().push("y", NAT, ZERO).push("x", NAT)
    assert pretty_context(ctx) == "y : Nat := Nat.zero\nx : Nat"


def test_pretty_context_empty():
    assert pretty_context(LocalContext()) == ""


def test_pretty_context_types_are_pretty_printed():
    """Stored types are lifted by push (h sits innermost, above #0)."""
    ctx = LocalContext().push("h", _eq(Var(0), Var(0)))
    assert pretty_context(ctx) == "h : (Eq.{1} Nat #1 #1)"


# ---------------------------------------------------------------------------
# pretty_goal
# ---------------------------------------------------------------------------


def test_pretty_goal_with_hypotheses():
    ctx = LocalContext().push("n", NAT).push("h", _eq(Var(0), Var(0)))
    goal = Goal(ctx, _eq(Var(1), Var(1)), Meta(0), "goal")
    out = pretty_goal(goal)
    lines = out.split("\n")
    # hypotheses are shown outermost first; h's type is lifted by push, so its
    # #1 is the outer n, and every index now renders through the context's names
    assert lines[0] == "  n : Nat"
    assert lines[1] == "  h : (Eq.{1} Nat n n)"
    assert lines[2].strip() == "-" * 40
    assert lines[3] == "  (Eq.{1} Nat n n)"


def test_pretty_goal_names_the_bound_variable():
    """A goal under `n : Nat` prints `n`, not `#0`."""
    ctx = LocalContext().push("n", NAT)
    goal = Goal(ctx, _eq(Var(0), ZERO), Meta(0), "goal")
    out = pretty_goal(goal)
    assert "#0" not in out
    assert out.split("\n")[-1] == "  (Eq.{1} Nat n Nat.zero)"


def test_pretty_goal_disambiguates_a_shadowed_name():
    """Two `n`s print distinctly: the innermost keeps `n` (the name a reader
    resolves innermost-first), the outer one becomes `n#1`."""
    ctx = LocalContext().push("n", NAT).push("n", NAT)
    goal = Goal(ctx, _eq(Var(0), Var(1)), Meta(0), "goal")
    names = context_names(ctx)
    assert names == ["n#1", "n"]
    out = pretty_goal(goal)
    assert out.split("\n")[-1] == "  (Eq.{1} Nat n n#1)"


def test_pretty_goal_hypotheses_outermost_first():
    ctx = LocalContext().push("a", NAT).push("b", NAT).push("c", NAT)
    goal = Goal(ctx, NAT, Meta(0), "goal")
    hyp_lines = pretty_goal(goal).split("\n")[:3]
    assert [line.strip().split(" :")[0] for line in hyp_lines] == \
        ["a", "b", "c"]


def test_pretty_goal_without_hypotheses_has_no_separator():
    goal = Goal(LocalContext(), NAT, Meta(0), "goal")
    out = pretty_goal(goal)
    assert out == "  Nat"
    assert "-" not in out


# ---------------------------------------------------------------------------
# pretty_state
# ---------------------------------------------------------------------------


def test_pretty_state_single_goal(stdlib_env):
    state = _make_state(stdlib_env, ADD_ZERO_LIKE, "my_thm")
    out = pretty_state(state)
    assert out.startswith("theorem my_thm:")
    assert "Goal 1:" in out


def test_pretty_state_after_induction_has_two_goals(stdlib_env):
    state = _make_state(stdlib_env, ADD_ZERO_LIKE, "my_thm")
    with CURRENT.run(state):
        intro("n")
        induction("n")
    out = pretty_state(state)
    assert "theorem my_thm:" in out
    assert "Goal 1:" in out and "Goal 2:" in out
    assert "ih_n" in out


def test_pretty_state_without_theorem_name(stdlib_env):
    state = _make_state(stdlib_env, Const("True"), "")
    out = pretty_state(state)
    assert not out.startswith("theorem")
    assert out.startswith("Goal 1:")


def test_pretty_state_with_no_goals(stdlib_env):
    state = _make_state(stdlib_env, Const("True"), "done_thm")
    state.goals.clear()
    assert pretty_state(state) == "theorem done_thm:"


def test_pretty_state_matches_session_view(stdlib_env):
    """pretty_state is what InteractiveSession.current_view() shows."""
    from pylean.interactive.repl import InteractiveSession
    session = InteractiveSession(stdlib_env, ADD_ZERO_LIKE, "interactive")
    assert session.current_view() == pretty_state(session.state)


ADD_ZERO_LIKE = Pi(
    "n", NAT,
    App(App(App(Const("Eq", (level_one(),)), NAT),
            App(App(Const("Nat.add"), Var(0)), ZERO)),
        Var(0)))
