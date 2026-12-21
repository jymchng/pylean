"""Tests for the interactive proof session (pylean.interactive.repl).

The sessions are driven programmatically: :class:`InteractiveSession` via
its ``execute`` API, :func:`run_session` via an ``echo`` collector and
:func:`repl` via an injected ``input_fn``.
"""
import pytest

from pylean.kernel import App, Const, LocalContext, Pi, Var, level_one
from pylean.interactive.repl import (
    InteractiveSession,
    PROMPT,
    TACTICS,
    repl,
    run_session,
)
from pylean.logic.propositions import mk_and, mk_true, implies

# the classic tutorial goal: forall n : Nat, n + 0 = n
ADD_ZERO = Pi(
    "n", Const("Nat"),
    App(App(App(Const("Eq", (level_one(),)), Const("Nat")),
            App(App(Const("Nat.add"), Var(0)), Const("Nat.zero"))),
        Var(0)))


def _session(env, statement=ADD_ZERO, name="interactive"):
    return InteractiveSession(env, statement, name)


def _input_from(lines):
    """An input_fn for repl() that yields ``lines``, then signals EOF."""
    feed = iter(lines)

    def fake_input(prompt=""):
        try:
            return next(feed)
        except StopIteration:
            raise EOFError

    return fake_input


def _successful_script():
    return ["intro n", "induction n", "simp"]


# ---------------------------------------------------------------------------
# construction, header and views
# ---------------------------------------------------------------------------


def test_prompt_constant():
    assert PROMPT == "pylean> "


def test_session_header_mentions_theorem_and_statement(stdlib_env):
    session = _session(stdlib_env)
    header = session.header()
    assert "PyLean Interactive Theorem Prover" in header
    assert "theorem interactive:" in header
    assert "Eq.{1}" in header


def test_session_header_uses_custom_name(stdlib_env):
    session = _session(stdlib_env, name="my_lemma")
    assert "theorem my_lemma:" in session.header()


def test_current_view_shows_goal(stdlib_env):
    session = _session(stdlib_env)
    view = session.current_view()
    assert view.startswith("theorem interactive:")
    assert "Goal 1:" in view
    assert "Nat -> (Eq.{1} Nat (Nat.add n Nat.zero) n)" in view


# ---------------------------------------------------------------------------
# execute: non-tactic commands
# ---------------------------------------------------------------------------


def test_execute_blank_line_returns_view(stdlib_env):
    session = _session(stdlib_env)
    assert session.execute("") == session.current_view()
    assert session.execute("   ") == session.current_view()
    assert session.history == []


def test_execute_goals_command_returns_view(stdlib_env):
    session = _session(stdlib_env)
    assert session.execute("goals") == session.current_view()
    assert session.history == []
    assert not session.finished and not session.failed


def test_execute_history_when_empty(stdlib_env):
    session = _session(stdlib_env)
    assert session.execute("history") == "(no tactics yet)"


def test_execute_history_after_tactics(stdlib_env):
    session = _session(stdlib_env)
    session.execute("intro n")
    session.execute("induction n")
    assert session.execute("history") == "intro n\ninduction n"


def test_execute_quit_variants_abort_the_session(stdlib_env):
    for word in ("q", "quit", "exit"):
        session = _session(stdlib_env)
        assert session.execute(word) == "Session aborted."
        assert session.failed is True
        assert session.finished is False
        assert word not in session.history


# ---------------------------------------------------------------------------
# execute: tactic errors
# ---------------------------------------------------------------------------


def test_execute_unknown_tactic(stdlib_env):
    session = _session(stdlib_env)
    out = session.execute("frobnicate")
    assert out.startswith("error:")
    assert "unknown tactic" in out and "frobnicate" in out
    assert session.history == ["frobnicate", "(failed)"]
    assert not session.finished and not session.failed


def test_execute_failed_tactic_records_failure(stdlib_env):
    session = _session(stdlib_env)
    out = session.execute("rfl")
    assert "error:" in out
    assert "the goal is not an equality" in out
    assert session.history[-1] == "(failed)"
    # the session survives and can still show its state
    assert session.execute("goals") == session.current_view()


def test_execute_intro_without_argument(stdlib_env):
    session = _session(stdlib_env)
    out = session.execute("intro")
    assert "intro expects an argument" in out


def test_execute_cases_induction_rewrite_apply_need_argument(stdlib_env):
    for name in ("cases", "induction", "rewrite", "apply"):
        session = _session(stdlib_env)
        assert "expects an argument" in session.execute(name)


def test_execute_exact_show_have_rejected(monkeypatch, stdlib_env):
    """The textual interface refuses proof-term tactics on purpose.

    ``TACTICS`` does not ship entries for exact/show/have, so the guard
    is exercised by temporarily registering the underlying tactic
    functions (mirroring what a richer front end would do).
    """
    from pylean.tactics.engine import tactic_exact, tactic_have, tactic_show
    for name, fn in (("exact", tactic_exact), ("show", tactic_show),
                     ("have", tactic_have)):
        session = _session(stdlib_env)
        monkeypatch.setitem(TACTICS, name, fn)
        out = session.execute(name)
        assert "needs a proof term" in out
        assert "Python API" in out


def test_execute_induction_unknown_hypothesis(stdlib_env):
    session = _session(stdlib_env)
    out = session.execute("induction zz")
    assert "no hypothesis named zz" in out


def test_execute_rewrite_without_proof(stdlib_env):
    """An introduced hypothesis has no proof term, so rewrite refuses."""
    stmt = Pi("n", Const("Nat"),
              Pi("h", App(App(App(Const("Eq", (level_one(),)), Const("Nat")),
                              Var(0)), Var(0)),
                  App(App(App(Const("Eq", (level_one(),)), Const("Nat")),
                          Var(1)), Var(1))))
    session = InteractiveSession(stdlib_env, stmt, "rw_test")
    session.execute("intro n")
    session.execute("intro h")
    out = session.execute("rewrite h")
    assert "no proof term" in out


def test_execute_apply_unknown_constant(stdlib_env):
    session = _session(stdlib_env)
    out = session.execute("apply no_such_theorem")
    assert "unknown constant" in out


def test_execute_split_on_non_conjunction(stdlib_env):
    session = _session(stdlib_env)
    out = session.execute("split")
    assert "not a conjunction" in out


def test_execute_right_on_non_disjunction(stdlib_env):
    session = _session(stdlib_env)
    out = session.execute("right")
    assert "not a disjunction" in out


# ---------------------------------------------------------------------------
# execute: successful proofs
# ---------------------------------------------------------------------------


def test_execute_successful_proof_finishes(stdlib_env):
    session = _session(stdlib_env)
    out = None
    for line in _successful_script():
        out = session.execute(line)
    assert session.finished is True
    assert session.failed is False
    assert "All goals completed." in out
    assert "Kernel verification: SUCCESS." in out
    assert "Proof term:" in out
    assert "Nat.rec" in out


def test_goals_property_after_proof(stdlib_env):
    session = _session(stdlib_env)
    for line in _successful_script():
        session.execute(line)
    assert session.state.goals == []


def test_execute_constructor_closes_true_goal(stdlib_env):
    session = InteractiveSession(stdlib_env, Const("True"), "true_goal")
    assert session.execute("constructor").count("SUCCESS") == 1
    assert session.finished is True


def test_execute_constructor_with_index(stdlib_env):
    session = InteractiveSession(stdlib_env, Const("True"), "true_goal")
    assert session.execute("constructor 0").count("SUCCESS") == 1
    assert session.finished is True


def test_execute_constructor_index_out_of_range(stdlib_env):
    session = InteractiveSession(stdlib_env, Const("True"), "true_goal")
    out = session.execute("constructor 1")
    assert "only 1 constructors" in out
    assert session.finished is False


def test_execute_assumption_closes_goal_from_hypothesis(stdlib_env):
    # (n : Nat) -> (h : n = n) -> n = n
    stmt = Pi("n", Const("Nat"),
              Pi("h", App(App(App(Const("Eq", (level_one(),)), Const("Nat")),
                              Var(0)), Var(0)),
                  App(App(App(Const("Eq", (level_one(),)), Const("Nat")),
                          Var(1)), Var(1))))
    session = InteractiveSession(stdlib_env, stmt, "assumption_test")
    session.execute("intro n")
    session.execute("intro h")
    assert session.execute("assumption").count("SUCCESS") == 1
    assert session.finished is True


def test_execute_contradiction_with_false_hypothesis(stdlib_env):
    # (h : False) -> True
    stmt = Pi("h", Const("False"), Const("True"))
    session = InteractiveSession(stdlib_env, stmt, "contradiction_test")
    session.execute("intro h")
    assert session.execute("contradiction").count("SUCCESS") == 1
    assert session.finished is True


def test_execute_trivial_closes_true_goal(stdlib_env):
    session = InteractiveSession(stdlib_env, Const("True"), "trivial_test")
    assert session.execute("trivial").count("SUCCESS") == 1


def test_execute_apply_closes_instantiated_goal(stdlib_env):
    """apply unifies the conclusion and closes the goal completely."""
    # forall n : Nat, n + 0 = n
    session = _session(stdlib_env)
    session.execute("intro n")
    out = session.execute("apply add_zero")
    assert "SUCCESS" in out
    assert session.finished is True


def test_execute_norm_num_closes_arithmetic_goal(stdlib_env):
    two = App(Const("Nat.succ"), App(Const("Nat.succ"), Const("Nat.zero")))
    four = App(Const("Nat.succ"),
               App(Const("Nat.succ"),
                   App(Const("Nat.succ"), App(Const("Nat.succ"),
                                             Const("Nat.zero")))))
    goal = App(App(App(Const("Eq", (level_one(),)), Const("Nat")),
                   App(App(Const("Nat.add"), two), two)), four)
    session = InteractiveSession(stdlib_env, goal, "norm_test")
    assert session.execute("norm_num").count("SUCCESS") == 1


def test_execute_tauto_closes_propositional_goal(stdlib_env):
    stmt = implies(mk_and(mk_true(), mk_true()), mk_true())
    session = InteractiveSession(stdlib_env, stmt, "tauto_test")
    assert session.execute("tauto").count("SUCCESS") == 1


def test_execute_intro_induction_opens_two_goals(stdlib_env):
    session = _session(stdlib_env)
    session.execute("intro n")
    out = session.execute("induction n")
    assert len(session.state.goals) == 2
    assert "Goal 1:" in out and "Goal 2:" in out
    assert "ih_n" in out


def test_execute_cases_on_nat_hypothesis(stdlib_env):
    session = _session(stdlib_env)
    session.execute("intro n")
    session.execute("cases n")
    assert len(session.state.goals) == 2


def test_tactic_error_message_includes_tactic_name(stdlib_env):
    """The error line prefixes the tactic name (doubled for named errors)."""
    session = _session(stdlib_env)
    out = session.execute("intro")
    assert out.startswith("error: ")
    assert "intro" in out


def test_session_state_survives_failures(stdlib_env):
    session = _session(stdlib_env)
    session.execute("rfl")                    # fails
    session.execute("bogus")                  # fails
    assert session.state.goals and not session.failed
    # a valid tactic still works afterwards
    session.execute("intro n")
    assert len(session.state.goals) == 1
    assert session.state.goals[0].ctx.has_name("n")


# ---------------------------------------------------------------------------
# the kernel verdict guard
# ---------------------------------------------------------------------------


def test_finish_fails_closed_on_unsolved_metavariable(stdlib_env):
    """White-box test of the defensive branch of ``_finish``.

    The guard protects against unsound tactics: a proof state whose goals
    are all closed but whose proof term still contains an unassigned
    metavariable must be reported as FAILED and must mark the session as
    failed instead of producing a bogus proof term.
    """
    session = _session(stdlib_env, Const("True"), "guard_test")
    metas = session.state.metas
    dangling = metas.new_meta(Const("True"), 0)
    metas.assign(session.state.root_mvar.id, dangling)
    session.state.goals.clear()

    out = session._finish()
    assert out.startswith("Kernel verification: FAILED")
    assert "unsolved metavariables" in out
    assert session.failed is True
    assert session.finished is False


def test_finish_success_path_reports_proof_term(stdlib_env):
    """The happy path of ``_finish`` for a fully assigned proof term."""
    session = _session(stdlib_env, Const("True"), "finish_test")
    session.state.metas.assign(session.state.root_mvar.id, Const("True.intro"))
    session.state.goals.clear()
    out = session._finish()
    assert "All goals completed." in out
    assert "Kernel verification: SUCCESS." in out
    assert "True.intro" in out
    assert session.failed is False


# ---------------------------------------------------------------------------
# the tactic registry
# ---------------------------------------------------------------------------


def test_tactics_registry_contains_documented_tactics():
    for name in ("intro", "intros", "assumption", "apply", "rfl", "refl",
                 "constructor", "exfalso", "contradiction", "cases",
                 "induction", "rewrite", "trivial", "simp", "tauto",
                 "norm_num", "split", "left", "right"):
        assert name in TACTICS
    assert TACTICS["rfl"] is TACTICS["refl"]


# ---------------------------------------------------------------------------
# run_session
# ---------------------------------------------------------------------------


def test_run_session_success(stdlib_env):
    lines_out = []
    ok = run_session(stdlib_env, ADD_ZERO, _successful_script(),
                     echo=lines_out.append)
    assert ok is True
    assert lines_out[0] == "PyLean Interactive Theorem Prover\n" \
                           "theorem interactive:\n" \
                           "  " + "Nat -> (Eq.{1} Nat (Nat.add n Nat.zero) n)"
    assert PROMPT + "intro n" in lines_out
    assert "Kernel verification: SUCCESS." in lines_out[-1]


def test_run_session_stops_after_quit(stdlib_env):
    lines_out = []
    ok = run_session(stdlib_env, ADD_ZERO, ["q", "rfl"],
                     echo=lines_out.append)
    assert ok is False
    prompts = [line for line in lines_out if line.startswith(PROMPT)]
    assert prompts == [PROMPT + "q"]


def test_run_session_stops_after_finished_proof(stdlib_env):
    lines_out = []
    ok = run_session(stdlib_env, ADD_ZERO,
                     _successful_script() + ["rfl"],
                     echo=lines_out.append)
    assert ok is True
    prompts = [line for line in lines_out if line.startswith(PROMPT)]
    assert len(prompts) == 3


def test_run_session_failing_script_returns_false(stdlib_env):
    lines_out = []
    ok = run_session(stdlib_env, ADD_ZERO, ["rfl"], echo=lines_out.append)
    assert ok is False
    assert any("error:" in line for line in lines_out)


def test_run_session_recovers_from_failed_tactics(stdlib_env):
    """Tactic errors are recoverable; the script continues afterwards."""
    lines_out = []
    ok = run_session(stdlib_env, ADD_ZERO,
                     ["rfl", "bogus"] + _successful_script(),
                     echo=lines_out.append)
    assert ok is True
    assert any("unknown tactic" in line for line in lines_out)


def test_run_session_custom_theorem_name(stdlib_env):
    lines_out = []
    ok = run_session(stdlib_env, Const("True"), ["constructor"],
                     theorem_name="trivial_thm", echo=lines_out.append)
    assert ok is True
    assert "theorem trivial_thm:" in lines_out[0]


# ---------------------------------------------------------------------------
# repl
# ---------------------------------------------------------------------------


def test_repl_successful_script_returns_true(stdlib_env, capsys):
    ok = repl(stdlib_env, ADD_ZERO, input_fn=_input_from(_successful_script()))
    assert ok is True
    out = capsys.readouterr().out
    assert "PyLean Interactive Theorem Prover" in out
    assert "Kernel verification: SUCCESS." in out


def test_repl_eof_returns_false(stdlib_env, capsys):
    def eof_input(prompt=""):
        raise EOFError

    assert repl(stdlib_env, ADD_ZERO, input_fn=eof_input) is False
    assert "PyLean Interactive Theorem Prover" in capsys.readouterr().out


def test_repl_quit_returns_false(stdlib_env, capsys):
    ok = repl(stdlib_env, ADD_ZERO, input_fn=_input_from(["q"]))
    assert ok is False
    assert "Session aborted." in capsys.readouterr().out


def test_repl_uses_builtin_input_by_default(monkeypatch, stdlib_env):
    """Without input_fn the loop reads from builtins.input."""
    feed = iter(_successful_script())
    monkeypatch.setattr("builtins.input", lambda prompt="": next(feed))
    assert repl(stdlib_env, ADD_ZERO) is True


def test_repl_failed_tactic_then_success(stdlib_env, capsys):
    ok = repl(stdlib_env, ADD_ZERO,
              input_fn=_input_from(["bogus"] + _successful_script()))
    assert ok is True
    out = capsys.readouterr().out
    assert "error:" in out and "SUCCESS" in out


def test_repl_incomplete_script_returns_false(stdlib_env):
    """The loop only stops on EOF, quit or a finished/failed session."""
    ok = repl(stdlib_env, ADD_ZERO, input_fn=_input_from(["intro n"]))
    assert ok is False
