"""Unit tests for pylean.verification.discharge.

Covers ``default_discharger`` status reporting (VERIFIED / FAILED
honesty, details and axioms) and the ``_is_trivially_valid`` edge cases
that drive it.
"""

from pathlib import Path

import pytest

from pylean import solvers
from pylean.verification.discharge import (
    _is_trivially_valid,
    default_discharger,
    kernel_reflexivity_proof,
    smt_of,
    solver_discharger,
)
from pylean.verification.semantics import (
    Add,
    And,
    BoolVal,
    Eq,
    FloorDiv,
    Implies,
    IntVal,
    Le,
    ListElem,
    Lt,
    Mod,
    Mul,
    Not,
    Or,
    Sub,
    Var,
    to_string,
)

X, Y = Var("x"), Var("y")


# ---------------------------------------------------------------------------
# default_discharger
# ---------------------------------------------------------------------------

class TestDefaultDischarger:
    def test_true_obligation_is_verified_by_constant_evaluation(self):
        status, detail, axioms = default_discharger(BoolVal(True))
        assert status == "VERIFIED"
        assert detail == "constant arithmetic (re-checkable computation)"
        assert axioms == []

    def test_false_obligation_fails_honestly(self):
        status, detail, axioms = default_discharger(BoolVal(False))
        assert status == "FAILED"
        assert detail == "obligation simplifies to False"
        assert axioms == []

    def test_syntactic_equality_is_verified(self):
        status, detail, _ = default_discharger(Eq(Var("x"), Var("x")))
        assert status == "VERIFIED"
        assert detail == "linear identity over Nat (kernel-checked)"

    def test_equality_of_simplify_equal_sides(self):
        """x + 0 simplifies to x, so both sides match after folding."""
        assert default_discharger(Eq(Var("x") + IntVal(0), Var("x")))[0] == "VERIFIED"

    def test_disequality_fails(self):
        status, detail, _ = default_discharger(Eq(X, IntVal(3)))
        assert status == "FAILED"
        assert detail.startswith("not discharged automatically")

    def test_a_failed_obligation_names_the_goal_it_could_not_discharge(self):
        """The FAILED reason carries the goal, so a report with several
        obligations says which one stopped the checker - and the status is
        FAILED, never VERIFIED."""
        formula = Eq(X, IntVal(3))
        status, detail, _ = default_discharger(formula)
        assert status == "FAILED"
        assert detail.endswith("for goal: " + to_string(formula)), detail

    def test_a_verified_obligation_is_unaffected(self):
        status, detail, _ = default_discharger(Eq(X, X))
        assert status == "VERIFIED"
        assert "for goal:" not in detail

    def test_nonzero_division_is_not_discharged(self):
        """Guard obligations like not (y == 0) stay FAILED -- the checker
        cannot prove properties of symbolic divisors."""
        status, _, _ = default_discharger(Not(Eq(Y, IntVal(0))))
        assert status == "FAILED"

    def test_implication_with_valid_conclusion_is_verified(self):
        assert default_discharger(Implies(Var("p"), Eq(X, X)))[0] == "VERIFIED"

    def test_implication_premise_is_ignored_for_eq_goals(self):
        """_is_trivially_valid only inspects the conclusion for Eq goals,
        so even a False premise yields VERIFIED (documented behaviour)."""
        assert default_discharger(Implies(BoolVal(False), Eq(X, X)))[0] == "VERIFIED"

    def test_simplify_is_applied_before_deciding(self):
        """And(True, Eq(x, x)) folds to Eq(x, x), which is verified."""
        assert default_discharger(And(BoolVal(True), Eq(X, X)))[0] == "VERIFIED"
        assert default_discharger(Not(BoolVal(False)))[0] == "VERIFIED"
        # Or(True, p) has no simplification rule, so it stays FAILED
        assert default_discharger(Or(BoolVal(True), Var("p")))[0] == "FAILED"

    def test_tautological_inequalities(self):
        """x <= x is a linear identity; x < x is not."""
        assert default_discharger(Le(X, X))[0] == "VERIFIED"
        assert default_discharger(Lt(X, X))[0] == "FAILED"

    def test_bare_goal_expressions_fail(self):
        assert default_discharger(Var("p"))[0] == "FAILED"
        assert default_discharger(Or(Eq(X, X), Eq(X, Y)))[0] == "FAILED"

    def test_result_is_always_a_three_tuple(self):
        for formula in (BoolVal(True), BoolVal(False), Eq(X, X), Eq(X, Y),
                        Le(X, X), Var("p")):
            result = default_discharger(formula)
            assert len(result) == 3
            status, detail, axioms = result
            assert status in ("VERIFIED", "FAILED")
            assert isinstance(detail, str)
            assert axioms == []


# ---------------------------------------------------------------------------
# _is_trivially_valid
# ---------------------------------------------------------------------------

class TestIsTriviallyValid:
    def test_equal_sides(self):
        assert _is_trivially_valid(BoolVal(True), Eq(X, X)) is True
        assert _is_trivially_valid(BoolVal(True), Eq(X, Y)) is False
        assert _is_trivially_valid(BoolVal(True), Eq(IntVal(2), IntVal(2))) is True

    def test_simplify_applied_to_goal_sides(self):
        assert _is_trivially_valid(BoolVal(True),
                                   Eq(Var("x") + IntVal(0), X)) is True
        assert _is_trivially_valid(BoolVal(True),
                                   Eq(Var("x") + IntVal(1), X)) is False

    def test_inequalities_follow_from_the_premise(self):
        assert _is_trivially_valid(BoolVal(True), Le(X, X)) is True
        assert _is_trivially_valid(BoolVal(True), Lt(X, X)) is False
        assert _is_trivially_valid(BoolVal(True), Le(X, Y)) is False

    def test_a_conjunct_of_the_premise_is_valid(self):
        """p and q -> p (or q) is the one inequality step taken: an
        assertion's condition and an if guard both arrive as premises."""
        premise = And(Le(IntVal(0), X), Lt(X, Y))
        assert _is_trivially_valid(premise, Le(IntVal(0), X)) is True
        assert _is_trivially_valid(premise, Lt(X, Y)) is True
        assert _is_trivially_valid(premise, Lt(IntVal(0), X)) is False
        assert _is_trivially_valid(Le(IntVal(0), X), Lt(IntVal(0), X)) is False

    def test_implication_with_identical_inequality_is_verified(self):
        assert default_discharger(
            Implies(Le(IntVal(0), X), Le(IntVal(0), X)))[0] == "VERIFIED"
        assert default_discharger(
            Implies(Le(IntVal(0), X), Lt(IntVal(0), X)))[0] == "FAILED"

    def test_boolean_leaves(self):
        assert _is_trivially_valid(BoolVal(True), BoolVal(True)) is True
        assert _is_trivially_valid(BoolVal(True), BoolVal(False)) is False

    def test_conjunction_requires_both_sides(self):
        assert _is_trivially_valid(BoolVal(True),
                                   And(Eq(X, X), Eq(Y, Y))) is True
        assert _is_trivially_valid(BoolVal(True),
                                   And(Eq(X, X), Eq(X, Y))) is False

    def test_nested_implication_extends_the_premise(self):
        """An Implies goal recurses on its conclusion with the premise
        extended by the antecedent."""
        assert _is_trivially_valid(BoolVal(True),
                                   Implies(Var("p"), Eq(X, X))) is True
        assert _is_trivially_valid(BoolVal(True),
                                   Implies(Var("p"), Eq(X, Y))) is False
        assert _is_trivially_valid(BoolVal(True),
                                   Implies(Var("p"),
                                           Implies(Var("q"), Eq(X, X)))) is True

    def test_premise_is_never_inspected_for_eq_goals(self):
        assert _is_trivially_valid(BoolVal(False), Eq(X, X)) is True

    def test_other_node_types_are_rejected(self):
        assert _is_trivially_valid(BoolVal(True), Var("p")) is False
        assert _is_trivially_valid(BoolVal(True), Not(Eq(X, Y))) is False
        assert _is_trivially_valid(BoolVal(True), ListElem("xs", IntVal(0))) is False
        assert _is_trivially_valid(BoolVal(True), Mod(X, Y)) is False


# ---------------------------------------------------------------------------
# the SMT-LIB encoding and the solver discharger
# ---------------------------------------------------------------------------

class TestSmtEncoding:
    def test_arithmetic_and_comparisons(self):
        e = Implies(Le(IntVal(0), X), Le(IntVal(0), X + IntVal(1)))
        assert smt_of(e) == (
            "(declare-const x Int)\n"
            "(assert (=> (<= 0 x) (<= 0 (+ x 1))))\n"
            "(check-sat)")

    def test_a_negative_literal_is_a_negated_constant(self):
        assert "(assert (= x (- 1)))" in smt_of(Eq(X, IntVal(-1)))

    def test_every_free_variable_is_declared_once(self):
        script = smt_of(Eq(X + Y, Y))
        assert script.count("(declare-const x Int)") == 1
        assert script.count("(declare-const y Int)") == 1

    def test_list_operations_are_outside_the_fragment(self):
        assert smt_of(Eq(ListElem("xs", X), IntVal(0))) is None


class TestSolverDischarger:
    def _backends(self, monkeypatch, answer):
        calls = []

        def stub(script):
            calls.append(script)
            return answer

        monkeypatch.setattr(solvers, "_BACKENDS", {"stub": stub})
        return calls

    def test_unsat_names_the_backend_and_the_reason(self, monkeypatch):
        self._backends(monkeypatch, "unsat")
        status, detail, axioms = solver_discharger(Eq(X, IntVal(3)))
        assert status == "UNVERIFIED (solver: stub)"
        assert "unsat" in detail
        assert "no certificate reconstruction" in detail
        assert axioms == []

    def test_sat_stays_failed_with_a_counterexample_reason(self, monkeypatch):
        self._backends(monkeypatch, "sat")
        status, detail, _ = solver_discharger(Eq(X, IntVal(3)))
        assert status == "FAILED"
        assert "counterexample" in detail

    def test_no_answer_keeps_the_default_wording(self, monkeypatch):
        self._backends(monkeypatch, None)
        assert solver_discharger(Eq(X, IntVal(3))) == default_discharger(
            Eq(X, IntVal(3)))

    def test_a_kernel_verified_obligation_never_reaches_a_solver(
            self, monkeypatch):
        calls = self._backends(monkeypatch, "unsat")
        status, detail, _ = solver_discharger(Eq(X, X))
        assert status == "VERIFIED"
        assert detail == "linear identity over Nat (kernel-checked)"
        assert calls == []

    def test_a_formula_outside_the_fragment_never_reaches_a_solver(
            self, monkeypatch):
        calls = self._backends(monkeypatch, "unsat")
        solver_discharger(Eq(ListElem("xs", X), IntVal(0)))
        assert calls == []


# ---------------------------------------------------------------------------
# the first slice of certificate reconstruction
# ---------------------------------------------------------------------------

class TestKernelReconstruction:
    """A solver answer becomes a theorem only through a kernel proof."""

    # 2 + x*x and x*x + 2 are definitionally equal once each side is put in
    # the canonical sum form (a numeral first), but the term is nonlinear, so
    # the linear discharger has no affine form for it and leaves the obligation
    # open - the kernel is the one that decides it.
    DEF_EQ_GOAL = Eq(Add(IntVal(2), Mul(X, X)), Add(Mul(X, X), IntVal(2)))

    def test_the_kernel_closes_what_the_simplifier_cannot(self):
        assert default_discharger(self.DEF_EQ_GOAL)[0] == "FAILED"
        proof = kernel_reflexivity_proof(self.DEF_EQ_GOAL)
        assert proof is not None

    def test_a_goal_the_kernel_rejects_has_no_proof(self):
        assert kernel_reflexivity_proof(Eq(X, IntVal(3))) is None
        assert kernel_reflexivity_proof(Eq(IntVal(1), IntVal(2))) is None

    # The three subtraction cases the card names, plus the one that shows the
    # encoding is exact rather than `Nat.sub`.
    def test_subtraction_reconstructs_when_the_values_agree(self):
        """`(x + 1) - 1` and `x` have the same value: the difference encoding
        gives the kernel an equation it can decide (canonical sums put the
        numeral first, where add reduces)."""
        assert kernel_reflexivity_proof(
            Eq(Sub(Add(X, IntVal(1)), IntVal(1)), X)) is not None
        assert kernel_reflexivity_proof(Eq(Sub(X, IntVal(0)), X)) is not None

    def test_a_false_subtraction_goal_gets_no_proof(self):
        """`x - 1 == x` is false at x = 0, so there is nothing to prove."""
        assert kernel_reflexivity_proof(Eq(Sub(X, IntVal(1)), X)) is None

    def test_truncation_is_not_assumed(self):
        """`0 - 5 == 0` holds for `Nat.sub` but not for the semantics
        (unbounded integers), so the translation must not prove it."""
        assert kernel_reflexivity_proof(
            Eq(Sub(IntVal(0), IntVal(5)), IntVal(0))) is None

    def test_division_is_outside_the_fragment(self):
        """Division and modulo have no faithful encoding here."""
        assert kernel_reflexivity_proof(Eq(FloorDiv(X, IntVal(2)), X)) is None

    def test_a_non_equality_is_outside_the_fragment(self):
        assert kernel_reflexivity_proof(Le(X, X)) is None

    def test_unsat_that_the_kernel_can_close_is_verified(self, monkeypatch):
        """The solver's unsat answer is not the proof: the kernel closes the
        goal by reflexivity, and only then is the obligation VERIFIED."""
        TestSolverDischarger()._backends(monkeypatch, "unsat")
        status, detail, axioms = solver_discharger(self.DEF_EQ_GOAL)
        assert status == "VERIFIED"
        assert "kernel-checked" in detail
        assert axioms == []

    def test_unsat_the_kernel_cannot_close_stays_unverified(self, monkeypatch):
        TestSolverDischarger()._backends(monkeypatch, "unsat")
        status, detail, _ = solver_discharger(Eq(X, IntVal(3)))
        assert status == "UNVERIFIED (solver: stub)"
        assert "no certificate reconstruction" in detail

    def test_a_lying_solver_never_yields_verified(self, monkeypatch):
        """The stub answers unsat for a false goal; the kernel disagrees, so
        the solver's answer can never become a theorem."""
        TestSolverDischarger()._backends(monkeypatch, "unsat")
        status, _, _ = solver_discharger(Eq(IntVal(1), IntVal(2)))
        assert status != "VERIFIED"
        assert status == "UNVERIFIED (solver: stub)"


# ---------------------------------------------------------------------------
# the linear steps, one by one
# ---------------------------------------------------------------------------

ONE, TWO = IntVal(1), IntVal(2)
Z, W = Var("z"), Var("w")

# One closing and one one-short case per step named in
# pylean.verification.discharge.LINEAR_STEPS.  The one-short case is the same
# shape with the slack removed: a checker that forgot the slack (or assumed
# the goal it was proving) would report it as proved, which is exactly the
# unsoundness the list exists to prevent.
LINEAR_STEP_CASES = [
    # -- facts read from the premise --
    ("fact-and", And(Le(X, Y), Le(Y, Z)), Le(X, Z), True),
    ("fact-and", And(Le(X, Y), Le(Y, Z)), Le(Z, X), False),
    ("fact-le", Le(X, Y), Le(IntVal(0), Sub(Y, X)), True),
    ("fact-le", Le(X, Y), Lt(X, Y), False),
    ("fact-lt", Lt(X, Y), Le(Add(X, ONE), Y), True),
    ("fact-lt", Lt(X, Y), Le(Add(X, TWO), Y), False),
    ("fact-eq", Eq(X, Y), Le(X, Y), True),
    ("fact-eq", Eq(X, Y), Lt(X, Y), False),
    ("fact-not-le", Not(Le(X, Y)), Lt(Y, X), True),
    ("fact-not-le", Not(Le(X, Y)), Lt(X, Y), False),
    ("fact-not-lt", Not(Lt(X, Y)), Le(Y, X), True),
    ("fact-not-lt", Not(Lt(X, Y)), Lt(Y, X), False),
    # -- combining them --
    ("goal-constant", BoolVal(True), Le(IntVal(0), IntVal(3)), True),
    ("goal-constant", BoolVal(True), Le(TWO, ONE), False),
    ("goal-one-fact", Le(X, Y), Le(X, Y), True),
    ("goal-one-fact", Le(X, Y), Le(Y, X), False),
    ("goal-two-facts", And(Le(X, Y), Le(Y, Z)), Le(X, Z), True),
    ("goal-two-facts", And(Le(X, Y), Le(Y, Z)), Le(Add(X, ONE), Z), False),
    ("goal-three-facts", And(And(Le(X, Y), Le(Y, Z)), Le(Z, W)),
     Le(X, W), True),
    ("goal-three-facts", And(And(Le(X, Y), Le(Y, Z)), Le(Z, W)),
     Le(W, X), False),
    # -- goal shapes --
    ("goal-in-premise", X, X, True),
    ("goal-in-premise", X, Y, False),
    ("goal-eq", And(Le(X, Y), Le(Y, X)), Eq(X, Y), True),
    ("goal-eq", Le(X, Y), Eq(X, Y), False),
    ("goal-eq", BoolVal(True), Eq(Add(X, IntVal(0)), X), True),
    ("goal-le", Le(X, Y), Le(X, Y), True),
    ("goal-le", Le(X, Y), Le(Y, X), False),
    ("goal-lt", Lt(Add(X, ONE), Y), Lt(X, Y), True),
    ("goal-lt", Le(X, Y), Lt(X, Y), False),
    ("goal-and", BoolVal(True), And(Le(IntVal(0), ONE), Le(ONE, TWO)), True),
    ("goal-and", BoolVal(True), And(Le(IntVal(0), ONE), Le(TWO, ONE)), False),
    ("goal-implies", BoolVal(True), Implies(Le(X, Y), Le(X, Y)), True),
    ("goal-implies", BoolVal(True), Implies(Le(X, Y), Le(Y, X)), False),
    ("goal-true", BoolVal(True), BoolVal(True), True),
    ("goal-true", BoolVal(True), BoolVal(False), False),
]


class TestLinearSteps:
    """The linear steps as one set: each named, each with both directions."""

    @pytest.mark.parametrize(
        "step,premise,goal,closes", LINEAR_STEP_CASES,
        ids=["%s-%d" % (c[0], i) for i, c in enumerate(LINEAR_STEP_CASES)])
    def test_a_step_closes_exactly_what_it_should(self, step, premise, goal,
                                                  closes):
        status = default_discharger(Implies(premise, goal))[0]
        assert status == ("VERIFIED" if closes else "FAILED"), (
            step, premise, goal)

    def test_no_false_goal_is_proved(self):
        """Every one-short case is FAILED: the slack is never assumed."""
        proved = [(step, goal)
                  for step, premise, goal, closes in LINEAR_STEP_CASES
                  if not closes
                  and default_discharger(Implies(premise, goal))[0]
                  != "FAILED"]
        assert proved == []

    def test_every_named_step_has_a_case(self):
        """The code's step list and the cases here are the same set."""
        from pylean.verification.discharge import LINEAR_STEPS
        assert {c[0] for c in LINEAR_STEP_CASES} == set(LINEAR_STEPS)

    def test_every_named_step_is_documented(self):
        """docs/DESIGN.md lists every step the code names."""
        from pylean.verification.discharge import LINEAR_STEPS
        doc = (Path(__file__).resolve().parents[2] / "docs" /
               "DESIGN.md").read_text(encoding="utf-8")
        missing = [step for step in LINEAR_STEPS
                   if "`%s`" % step not in doc]
        assert missing == []
