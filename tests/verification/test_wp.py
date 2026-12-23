"""Unit tests for pylean.verification.weakest_precondition.

Builds statements of the small imperative language directly and checks
``wp`` results (including the side obligations generated for loops and
assertions), the safety-obligation collector, and the error paths.
"""

import pytest

from pylean.verification import semantics as S
from pylean.verification.semantics import (
    And,
    BoolVal,
    Eq,
    FloorDiv,
    Implies,
    IntVal,
    Ite,
    Le,
    ListElem,
    ListLen,
    Lt,
    Mod,
    Not,
    Var,
)
from pylean.verification.weakest_precondition import (
    Add,
    Assert,
    Assign,
    AugAssign,
    Break,
    Continue,
    Fail,
    If,
    Return,
    Sub,
    While,
    Add_of,
    safety_obligations,
    wp,
)

Q = Var("Q")  # a generic postcondition variable


def _obligation(obligations, kind):
    """The single side obligation whose name starts with ``kind``."""
    hits = [formula for label, formula in obligations
            if label.startswith(kind)]
    assert len(hits) == 1, (kind, [label for label, _ in obligations])
    return hits[0]


# ---------------------------------------------------------------------------
# wp for simple statements
# ---------------------------------------------------------------------------

class TestWpSimpleStatements:
    def test_empty_statement_list_returns_postcondition(self):
        assert wp([], Q) == (Q, [])

    def test_assignment_substitutes_into_postcondition(self):
        result, obligations = wp([Assign("x", IntVal(3))], Var("x"))
        assert result == IntVal(3)
        assert obligations == []

    def test_assignment_of_expression(self):
        stmt = Assign("x", Add(Var("x"), IntVal(1)))
        result, _ = wp([stmt], Eq(Var("x"), IntVal(1)))
        # single-pass substitution: the x inside x+1 is not replaced
        assert result == Eq(Add(Var("x"), IntVal(1)), IntVal(1))

    def test_two_assignments_compose_right_to_left(self):
        stmts = [Assign("x", IntVal(1)), Assign("y", Var("x"))]
        post = And(Eq(Var("x"), IntVal(1)), Eq(Var("y"), IntVal(1)))
        result, _ = wp(stmts, post)
        assert result == BoolVal(True)

    def test_augassign_all_operators(self):
        post = Eq(Var("x"), IntVal(2))
        cases = [
            (AugAssign("x", "+", IntVal(1)), Eq(Add(Var("x"), IntVal(1)), IntVal(2))),
            (AugAssign("x", "-", IntVal(1)), Eq(Sub(Var("x"), IntVal(1)), IntVal(2))),
            (AugAssign("x", "*", IntVal(2)), Eq(Var("x") * IntVal(2), IntVal(2))),
            (AugAssign("x", "//", IntVal(2)), Eq(FloorDiv(Var("x"), IntVal(2)), IntVal(2))),
            (AugAssign("x", "%", IntVal(3)), Eq(Mod(Var("x"), IntVal(3)), IntVal(2))),
        ]
        for stmt, expected in cases:
            result, obligations = wp([stmt], post)
            assert result == expected
            assert obligations == []

    def test_augassign_is_the_expanded_assignment(self):
        """wp(x op= e, Q) is wp(x = x op e, Q) for every modelled operator."""
        post = Eq(Var("x"), Var("Q"))
        cases = [
            ("+", Var("x") + Var("e")),
            ("-", Var("x") - Var("e")),
            ("*", Var("x") * Var("e")),
            ("//", Var("x") // Var("e")),
            ("%", Var("x") % Var("e")),
        ]
        for op, expanded in cases:
            augmented, aug_obligations = wp(
                [AugAssign("x", op, Var("e"))], post)
            assigned, assign_obligations = wp(
                [Assign("x", expanded)], post)
            assert augmented == assigned, op
            assert aug_obligations == assign_obligations == []

    def test_augassign_unmodelled_operator_is_an_unsupported_obligation(self):
        """An operator the semantics has no rule for is reported, not run."""
        result, obligations = wp([AugAssign("x", "&", IntVal(1))], Q)
        assert result == Q
        assert obligations == [("unsupported construct", BoolVal(False))]

    def test_if_branches(self):
        stmt = If(
            Var("c"),
            [Assign("x", IntVal(1))],
            [Assign("x", IntVal(2))],
        )
        result, _ = wp([stmt], Eq(Var("x"), IntVal(1)))
        expected = And(
            Implies(Var("c"), BoolVal(True)),          # then-branch proves it
            Implies(Not(Var("c")), BoolVal(False)),    # else-branch breaks it
        )
        assert result == expected

    def test_if_with_empty_else_uses_postcondition(self):
        stmt = If(Var("c"), [Assign("x", IntVal(1))], [])
        result, _ = wp([stmt], Eq(Var("x"), IntVal(1)))
        expected = And(
            Implies(Var("c"), BoolVal(True)),
            Implies(Not(Var("c")), Eq(Var("x"), IntVal(1))),
        )
        assert result == expected

    def test_return_substitutes_result_variable(self):
        result, _ = wp([Return(Add(Var("x"), IntVal(1)))],
                       Eq(Var("__result__"), IntVal(2)))
        assert result == Eq(Add(Var("x"), IntVal(1)), IntVal(2))

    def test_statements_after_a_return_are_dropped(self):
        """A return is terminal: the rest of its block is unreachable, so
        `wp([return e, ...rest], Q)` equals `wp([return e], Q)`, and the tail
        contributes no side obligation either."""
        Q = Eq(Var("__result__"), IntVal(1))
        alone, alone_obl = wp([Return(IntVal(1))], Q)
        tail = [Fail("unreachable"),
                Assign("y", ListElem("xs", Var("i"))),
                Return(IntVal(2))]
        both, both_obl = wp([Return(IntVal(1))] + tail, Q)
        assert both == alone == BoolVal(True)
        assert both_obl == alone_obl == []
    def test_a_return_in_a_loop_body_is_checked_against_the_function_postcondition(self):
        """The While rule gives its body the invariant as the loop's own
        postcondition, but a `return` leaves the *function*: its obligation is
        the function postcondition. Pinned exactly with a postcondition the
        returned `1` cannot satisfy - if the return were checked against I, the
        `c` branch below would be `True` instead of `False`."""
        I = Le(IntVal(0), Var("i"))
        cond = Lt(Var("i"), IntVal(2))
        loop = While(cond, [If(Var("c"), [Return(IntVal(1))], [])], I)
        _, obligations = wp([loop], Eq(Var("__result__"), IntVal(2)))
        preserve = [f for label, f in obligations
                    if label.startswith("loop invariant preservation")]
        assert preserve == [Implies(
            And(I, cond),
            And(Implies(Var("c"), BoolVal(False)),
                Implies(Not(Var("c")), I)))]

    def test_every_return_is_checked_against_the_postcondition(self):
        """A `return` is terminal: its wp is the postcondition at that exit,
        not the wp of the statements after it (which are unreachable from
        there). Reading the running continuation made every return but the
        last disappear, because the last one had already substituted
        `__result__` away - so an early return could not break Q at all."""
        Q = Eq(Var("__result__"), IntVal(2))
        result, obligations = wp([Return(IntVal(1)), Return(IntVal(2))], Q)
        assert result == BoolVal(False)
        assert obligations == []
        # and the late return alone does satisfy it, so the failure above is
        # the first return and not a broken substitution
        late, _ = wp([Return(IntVal(2))], Q)
        assert late == BoolVal(True)

    def test_assert_requires_condition_and_keeps_it_as_hypothesis(self):
        """wp(assert p, Q) = p and (p -> Q): Q is proved under p."""
        result, obligations = wp([Assert(Var("p"), "boom")], Q)
        assert result == And(Var("p"), Implies(Var("p"), Q))
        assert obligations == []

    def test_assert_adds_no_side_obligation(self):
        """The assertion lives in the weakest precondition (where the path
        condition is available), not in a separate obligation that could
        not see it."""
        _, obligations = wp([Assert(Var("p"), "boom")], Q)
        assert obligations == []

    def test_assert_in_if_branch_composes_with_the_if_rule(self):
        stmt = If(Var("c"), [Assert(Var("p"))], [])
        result, _ = wp([stmt], Q)
        then_wp = And(Var("p"), Implies(Var("p"), Q))
        assert result == And(Implies(Var("c"), then_wp),
                             Implies(Not(Var("c")), Q))

    def test_assert_false_makes_the_rest_dead(self):
        """wp(assert False; rest, Q) is False, not `False and wp(rest, Q)`:
        the rest cannot run, so it must not keep Q's shape."""
        result, obligations = wp(
            [Assert(BoolVal(False)), Assign("x", IntVal(1))], Q)
        assert result == BoolVal(False)
        assert obligations == []

    def test_conditional_expression_splits_both_branches(self):
        """wp(x := a if c else b, Q) is (c -> Q[a/x]) and (not c -> Q[b/x])."""
        stmt = Assign("x", Ite(Var("c"), IntVal(1), IntVal(2)))
        result, obligations = wp([stmt], Eq(Var("x"), IntVal(1)))
        assert result == And(Implies(Var("c"), BoolVal(True)),
                             Implies(Not(Var("c")), BoolVal(False)))
        assert obligations == []

    def test_conditional_expression_is_a_conjunction_not_a_disjunction(self):
        """The rule must not collapse to `c or ...`, which drops a branch."""
        result, _ = wp([Assign("x", Ite(Var("c"), IntVal(1), IntVal(2)))],
                       Eq(Var("x"), IntVal(1)))
        assert isinstance(result, And)
        assert isinstance(result.left, Implies)
        assert isinstance(result.right, Implies)

    def test_conditional_expression_in_return(self):
        result, _ = wp([Return(Ite(Var("c"), IntVal(1), IntVal(2)))],
                       Eq(Var("__result__"), IntVal(1)))
        assert result == And(Implies(Var("c"), BoolVal(True)),
                             Implies(Not(Var("c")), BoolVal(False)))

    def test_nested_conditional_expression(self):
        stmt = Assign("x", Ite(Var("c"),
                               Ite(Var("d"), IntVal(1), IntVal(2)),
                               IntVal(3)))
        result, _ = wp([stmt], Eq(Var("x"), IntVal(1)))
        inner = And(Implies(Var("d"), BoolVal(True)),
                    Implies(Not(Var("d")), BoolVal(False)))
        assert result == And(Implies(Var("c"), inner),
                             Implies(Not(Var("c")), BoolVal(False)))

    def test_fail_reports_an_unprovable_obligation(self):
        result, obligations = wp([Fail("no for loops")], Q)
        assert result == Q
        assert obligations == [("unsupported construct: no for loops",
                                BoolVal(False))]

    def test_unknown_statement_raises_type_error(self):
        with pytest.raises(TypeError, match="unknown statement"):
            wp([42], Q)


# ---------------------------------------------------------------------------
# wp for while loops
# ---------------------------------------------------------------------------

class TestWpWhile:
    def test_loop_weakest_precondition_shape(self):
        """wp of a loop is  I and (not cond -> Q)."""
        loop = While(Var("b"), [Assign("x", IntVal(0))],
                     invariant=Eq(Var("x"), IntVal(0)))
        result, _ = wp([loop], Q)
        assert result == And(Eq(Var("x"), IntVal(0)),
                             Implies(Not(Var("b")), Q))

    def test_invariant_preservation_obligation(self):
        """I and cond must imply wp(body, I); here the body trivially
        re-establishes the invariant, so the obligation is True."""
        loop = While(Var("b"), [Assign("x", IntVal(0))],
                     invariant=Eq(Var("x"), IntVal(0)))
        _, obligations = wp([loop], Q)
        assert [kind for kind, _ in obligations] == [
            "loop invariant initialization", "loop invariant preservation",
            "loop exit"]
        assert _obligation(obligations, "loop invariant preservation") == Implies(
            And(Eq(Var("x"), IntVal(0)), Var("b")), BoolVal(True))

    def test_exit_obligation_uses_the_invariant(self):
        """On exit only I and not C are known, and that is the premise."""
        loop = While(Var("b"), [Assign("x", IntVal(0))],
                     invariant=Eq(Var("x"), IntVal(0)))
        _, obligations = wp([loop], Q)
        assert _obligation(obligations, "loop exit") == Implies(
            And(Eq(Var("x"), IntVal(0)), Not(Var("b"))), Q)

    def test_nested_exit_obligations_carry_their_own_and_ambient_invariants(self):
        inner = While(Var("b2"), [], invariant=Var("I2"))
        outer = While(Var("b1"), [inner], invariant=Var("I1"))
        _, obligations = wp([outer], Q)
        exits = [f for k, f in obligations if k.startswith("loop exit")]
        assert len(exits) == 2
        # the inner loop exits into the outer body, whose postcondition is I1
        assert exits[0] == Implies(
            And(And(Var("I1"), Var("I2")), Not(Var("b2"))), Var("I1"))
        # the outer loop exits into the function's postcondition
        assert exits[1] == Implies(
            And(Var("I1"), Not(Var("b1"))), Q)

    def test_invariant_initialization_is_pushed_through_the_prefix(self):
        """wp(i := 0, i >= 0) is what the initialization obligation carries,
        not `i >= 0` in the final state."""
        loop = While(Var("b"), [], invariant=Le(IntVal(0), Var("i")))
        _, obligations = wp([Assign("i", IntVal(0)), loop], Q)
        assert _obligation(obligations,
                           "loop invariant initialization") == BoolVal(True)

    def test_false_invariant_on_entry_is_reported(self):
        loop = While(Var("b"), [], invariant=Le(IntVal(5), Var("i")))
        _, obligations = wp([Assign("i", IntVal(0)), loop], Q)
        assert _obligation(obligations,
                           "loop invariant initialization") == BoolVal(False)

    def test_no_variant_means_no_termination_obligation(self):
        loop = While(Var("b"), [Assign("x", IntVal(0))],
                     invariant=Eq(Var("x"), IntVal(0)))
        _, obligations = wp([loop], Q)
        assert all(kind != "termination variant" for kind, _ in obligations)

    def test_variant_obligation_uses_the_post_body_value(self):
        """With a variant, the obligation is I and cond -> (0 <= v and
        v[body] < v): the body's SSA name is renamed in and its defining
        equality is part of the premise."""
        loop = While(
            Var("b"),
            [Assign("n!1", Sub(Var("n!0"), IntVal(1)))],
            invariant=Var("I"),
            variant=Var("n!0"),
        )
        _, obligations = wp([loop], Q)
        kinds = [kind for kind, _ in obligations]
        assert kinds == ["loop invariant initialization",
                         "loop invariant preservation", "termination variant",
                         "loop exit"]
        decrease = _obligation(obligations, "termination variant")
        assert decrease == Implies(
            And(And(Var("I"), Var("b")),
                Eq(Var("n!1"), Sub(Var("n!0"), IntVal(1)))),
            And(Le(IntVal(0), Var("n!0")),
                Lt(Var("n!1"), Var("n!0"))))

    def test_branch_body_reports_an_unproved_variant(self):
        """A branch has two post values, so the decrease is reported as
        unproved instead of as a false `x < x`."""
        loop = While(
            Var("b"),
            [If(Var("c"), [Assign("k", IntVal(1))], [Assign("k", IntVal(2))])],
            invariant=Var("I"),
            variant=Var("k"),
        )
        _, obligations = wp([loop], Q)
        assert _obligation(obligations, "termination variant") == BoolVal(False)

    def test_untrackable_body_reports_an_unproved_variant(self):
        """A nested loop has no exact post value, so the obligation is
        reported unproved instead of as a false `x < x` decrease."""
        loop = While(
            Var("b"),
            [While(Var("b2"), [Assign("j", IntVal(0))], invariant=Var("I2"))],
            invariant=Var("I"),
            variant=Var("j"),
        )
        _, obligations = wp([loop], Q)
        variants = [f for k, f in obligations if k == "termination variant"]
        assert variants == [BoolVal(False)]

    def test_nested_loops_compose(self):
        inner = While(Var("b2"), [Assign("x", IntVal(0))], invariant=Var("I2"))
        outer = While(Var("b"), [inner], invariant=Var("I"))
        result, obligations = wp([outer], Q)
        assert result == And(Var("I"), Implies(Not(Var("b")), Q))
        kinds = [kind for kind, _ in obligations]
        assert kinds.count("loop invariant preservation") == 2

    def test_add_of_helper(self):
        """Add_of wraps Sym operands in an Add node and passes others
        through (used by the '+' branch of AugAssign)."""
        assert Add_of(Var("x"), IntVal(1)) == Add(Var("x"), IntVal(1))
        assert Add_of(42, Var("x")) == 42


# ---------------------------------------------------------------------------
# wp for break and continue
# ---------------------------------------------------------------------------

class TestWpBreakContinue:
    def test_break_hands_the_loop_postcondition_to_the_preservation(self):
        """A break exits the loop, so the state there must satisfy Q; the
        loop's own wp keeps the ordinary exit  I and (not cond -> Q)."""
        loop = While(Var("b"), [Break()], invariant=Var("I"))
        result, obligations = wp([loop], Q)
        assert [k for k, _ in obligations] == [
            "loop invariant initialization", "loop invariant preservation",
            "loop exit"]
        assert _obligation(obligations, "loop invariant preservation") == \
            Implies(And(Var("I"), Var("b")), Q)
        assert result == And(Var("I"), Implies(Not(Var("b")), Q))

    def test_continue_re_establishes_the_invariant(self):
        """A continue skips to the next iteration, which starts from I, so
        the rest of the body must not be required to establish anything."""
        loop = While(Var("b"), [Continue()], invariant=Var("I"))
        _, obligations = wp([loop], Q)
        assert [k for k, _ in obligations] == [
            "loop invariant initialization", "loop invariant preservation",
            "loop exit"]
        assert _obligation(obligations, "loop invariant preservation") == \
            Implies(And(Var("I"), Var("b")), Var("I"))

    def test_statements_after_break_are_unreachable(self):
        """The assignment after the break is dead code: its wp is discarded,
        which is visible because it would turn I into a false obligation."""
        loop = While(Var("b"),
                     [Break(), Assign("x", IntVal(1))],
                     invariant=Eq(Var("x"), IntVal(0)))
        _, obligations = wp([loop], Q)
        assert _obligation(obligations, "loop invariant preservation") == \
            Implies(And(Eq(Var("x"), IntVal(0)), Var("b")), Q)

    def test_statements_after_continue_are_unreachable(self):
        """Same for continue: without the rule the assignment would make the
        preservation obligation  .. -> (1 == 0)."""
        loop = While(Var("b"),
                     [Continue(), Assign("x", IntVal(1))],
                     invariant=Eq(Var("x"), IntVal(0)))
        _, obligations = wp([loop], Q)
        assert _obligation(obligations, "loop invariant preservation") == Implies(
            And(Eq(Var("x"), IntVal(0)), Var("b")), Eq(Var("x"), IntVal(0)))

    def test_break_only_affects_its_own_branch(self):
        loop = While(
            Var("b"),
            [If(Var("c"), [Break()], [Assign("x", IntVal(1))])],
            invariant=Var("I"))
        _, obligations = wp([loop], Q)
        assert _obligation(obligations, "loop invariant preservation") == Implies(
            And(Var("I"), Var("b")),
            And(Implies(Var("c"), Q), Implies(Not(Var("c")), Var("I"))))

    def test_break_targets_the_innermost_loop(self):
        """In a nested loop the inner break lands on the inner loop's
        postcondition -- which is the outer body's I1 -- and never on Q."""
        inner = While(Var("b2"), [Break()], invariant=Var("I2"))
        outer = While(Var("b1"), [inner], invariant=Var("I1"))
        _, obligations = wp([outer], Q)
        preserve = [f for k, f in obligations
                    if k.startswith("loop invariant preservation")]
        assert len(preserve) == 2
        # the inner loop's obligation assumes the outer invariant too
        assert preserve[0] == Implies(
            And(And(Var("I1"), Var("I2")), Var("b2")), Var("I1"))
        assert preserve[1] == Implies(
            And(Var("I1"), Var("b1")),
            And(Var("I2"), Implies(Not(Var("b2")), Var("I1"))))

    def test_break_reads_the_postcondition_in_the_ssa_names_at_the_break(self):
        """`while b { x!1 = 1; break }` against `x == 1`: the break's exit is
        stated over `x!1`, the name the break path assigns, so the assignment
        turns it into `True` and the preservation obligation is discharged.

        Stated over the loop-entry `x` instead, the assignment would not touch
        it and preservation would be `(True and b) -> (x == 1)` - not
        provable, which is the false failure this pins away."""
        loop = While(Var("b"), [Assign("x!1", IntVal(1)), Break()],
                     invariant=BoolVal(True))
        _, obligations = wp([loop], Eq(Var("x"), IntVal(1)))
        assert _obligation(obligations, "loop invariant preservation") == \
            Implies(And(BoolVal(True), Var("b")), BoolVal(True))

    def test_a_break_that_violates_the_postcondition_is_false_not_verified(
            self):
        """Same loop assigning 2: the exit is `x!1 == 1` and `x!1 = 2` makes
        it false, so preservation is `(True and b) -> False` - never True."""
        loop = While(Var("b"), [Assign("x!1", IntVal(2)), Break()],
                     invariant=BoolVal(True))
        _, obligations = wp([loop], Eq(Var("x"), IntVal(1)))
        assert _obligation(obligations, "loop invariant preservation") == \
            Implies(And(BoolVal(True), Var("b")), BoolVal(False))

    def test_nested_loops_are_attributed_to_their_own_loop(self):
        """Each loop's obligations carry its own label, and the inner one is
        discharged from the inner invariant with the outer one ambient."""
        inner = While(Var("b2"), [], invariant=Var("I2"), label="line 6")
        outer = While(Var("b1"), [inner], invariant=Var("I1"), label="line 3")
        _, obligations = wp([outer], Q)
        preserve = [f for k, f in obligations
                    if k.startswith("loop invariant preservation")]
        assert len(preserve) == 2
        assert [k for k, _ in obligations if "preservation" in k] == [
            "loop invariant preservation (line 6)",
            "loop invariant preservation (line 3)"]
        assert preserve[0] == Implies(
            And(And(Var("I1"), Var("I2")), Var("b2")), Var("I2"))
        assert preserve[1] == Implies(
            And(Var("I1"), Var("b1")),
            And(Var("I2"), Implies(Not(Var("b2")), Var("I1"))))

    def test_nested_variant_obligations_are_attributed(self):
        inner = While(Var("b2"), [], invariant=Var("I2"),
                      variant=Var("v2"), label="line 6")
        outer = While(Var("b1"), [inner], invariant=Var("I1"),
                      variant=Var("v1"), label="line 3")
        _, obligations = wp([outer], Q)
        kinds = [k for k, _ in obligations]
        assert kinds.count("termination variant (line 6)") == 1
        assert kinds.count("termination variant (line 3)") == 1

    def test_break_outside_a_loop_is_reported(self):
        result, obligations = wp([Break()], Q)
        assert result == Q
        assert obligations == [("unsupported construct", BoolVal(False))]

    def test_continue_outside_a_loop_is_reported(self):
        result, obligations = wp([Continue()], Q)
        assert result == Q
        assert obligations == [("unsupported construct", BoolVal(False))]


class TestWpWhileElse:
    """`while cond: body else: tail` -- the tail runs on the normal exit only."""

    def test_normal_exit_runs_the_tail(self):
        """The `not cond` exit is continued by the tail: both the exit
        obligation and the returned wp carry  wp(tail, Q), while the body's
        own path is unchanged."""
        loop = While(Var("b"), [Assign("x", IntVal(2))],
                     invariant=Eq(Var("x"), Var("z")),
                     orelse=[Assign("x", IntVal(1))])
        result, obligations = wp([loop], Eq(Var("x"), Var("y")))
        assert _obligation(obligations, "loop invariant preservation") == \
            Implies(And(Eq(Var("x"), Var("z")), Var("b")),
                    Eq(IntVal(2), Var("z")))
        assert _obligation(obligations, "loop exit") == \
            Implies(And(Eq(Var("x"), Var("z")), Not(Var("b"))),
                    Eq(IntVal(1), Var("y")))
        assert result == And(Eq(Var("x"), Var("z")),
                             Implies(Not(Var("b")), Eq(IntVal(1), Var("y"))))

    def test_break_skips_the_tail(self):
        """The two exits, side by side: a break lands on Q itself (the
        preservation obligation), the normal exit lands on the tail's wp."""
        loop = While(Var("b"), [Break()],
                     invariant=Var("I"),
                     orelse=[Assign("x", IntVal(1))])
        result, obligations = wp([loop], Eq(Var("x"), Var("y")))
        # break: Q, not the tail's Eq(1, y)
        assert _obligation(obligations, "loop invariant preservation") == \
            Implies(And(Var("I"), Var("b")), Eq(Var("x"), Var("y")))
        # normal exit: the tail ran
        assert _obligation(obligations, "loop exit") == \
            Implies(And(Var("I"), Not(Var("b"))), Eq(IntVal(1), Var("y")))
        assert result == And(Var("I"),
                             Implies(Not(Var("b")), Eq(IntVal(1), Var("y"))))

    def test_continue_does_not_run_the_tail(self):
        loop = While(Var("b"), [Continue()],
                     invariant=Var("I"),
                     orelse=[Assign("x", IntVal(1))])
        _, obligations = wp([loop], Eq(Var("x"), Var("y")))
        assert _obligation(obligations, "loop invariant preservation") == \
            Implies(And(Var("I"), Var("b")), Var("I"))

    def test_tail_break_belongs_to_the_enclosing_loop(self):
        """The tail runs after the loop, so a `break` written in it targets
        the *enclosing* loop's postcondition (Q here), not the inner
        invariant I2."""
        inner = While(Var("b2"), [], invariant=Var("I2"),
                      orelse=[Break()])
        outer = While(Var("b1"), [inner], invariant=Var("I1"))
        _, obligations = wp([outer], Q)
        exits = [f for k, f in obligations if k.startswith("loop exit")]
        assert len(exits) == 2
        assert exits[0] == Implies(And(And(Var("I1"), Var("I2")),
                                      Not(Var("b2"))), Q)


# ---------------------------------------------------------------------------
# safety obligations
# ---------------------------------------------------------------------------

class TestSafetyObligations:
    def test_no_obligations_for_safe_program(self):
        stmts = [Assign("x", Add(Var("x"), IntVal(1))), Return(Var("x"))]
        assert safety_obligations(stmts) == []

    def test_the_safety_walk_stops_at_a_return(self):
        """Dead code after a return cannot raise, so it gets no obligation."""
        stmts = [Return(IntVal(1)),
                 Assign("r", FloorDiv(Var("x"), IntVal(0)))]
        assert safety_obligations(stmts) == []
        # the same assignment before the return is still checked
        live = [Assign("r", FloorDiv(Var("x"), IntVal(0))),
                Return(IntVal(1))]
        assert len(safety_obligations(live)) == 1

    def test_floordiv_by_variable_needs_nonzero_guard(self):
        stmts = [Assign("r", FloorDiv(Var("x"), Var("y")))]
        obligations = safety_obligations(stmts)
        assert obligations == [("division safety",
                                Implies(BoolVal(True), Not(Eq(Var("y"), IntVal(0)))))]

    def test_mod_by_variable_needs_nonzero_guard(self):
        stmts = [Assign("r", Mod(Var("x"), Var("y")))]
        obligations = safety_obligations(stmts)
        assert obligations[0][0] == "division safety"

    def test_nonzero_constant_divisor_is_safe(self):
        stmts = [Assign("r", FloorDiv(Var("x"), IntVal(7)))]
        assert safety_obligations(stmts) == []

    def test_zero_constant_divisor_still_needs_guard(self):
        stmts = [Assign("r", FloorDiv(Var("x"), IntVal(0)))]
        obligations = safety_obligations(stmts)
        assert len(obligations) == 1
        assert obligations[0][0] == "division safety"

    def test_augassign_division_checked(self):
        stmts = [AugAssign("x", "//", Var("y"))]
        obligations = safety_obligations(stmts)
        assert obligations == [("division safety",
                                Implies(BoolVal(True), Not(Eq(Var("y"), IntVal(0)))))]

    def test_augassign_mod_checked(self):
        stmts = [AugAssign("x", "%", Var("y"))]
        assert [k for k, _ in safety_obligations(stmts)] == ["division safety"]

    def test_augassign_plus_needs_no_guard(self):
        assert safety_obligations([AugAssign("x", "+", Var("y"))]) == []
        assert safety_obligations([AugAssign("x", "*", Var("y"))]) == []

    def test_index_bounds_obligation(self):
        stmts = [Assign("v", ListElem("xs", Var("i")))]
        obligations = safety_obligations(stmts)
        assert obligations == [("index bounds",
                                Implies(BoolVal(True),
                                        And(Le(IntVal(0), Var("i")),
                                            Lt(Var("i"), ListLen("xs")))))]

    def test_division_and_index_collected_in_order(self):
        stmts = [Assign("r", FloorDiv(ListElem("xs", Var("i")), Var("y")))]
        assert [k for k, _ in safety_obligations(stmts)] == [
            "division safety", "index bounds"]

    def test_nested_index_expression_recurse(self):
        stmts = [Assign("v", ListElem("xs", ListElem("ys", Var("j"))))]
        obligations = safety_obligations(stmts)
        assert [k for k, _ in obligations] == ["index bounds", "index bounds"]
        # the outer obligation guards the inner list element as the index:
        #   Implies(True, And(Le(0, idx), Lt(idx, len(xs))))
        guard = obligations[0][1].right
        assert guard.left.right == ListElem("ys", Var("j"))
        assert guard.right.left == ListElem("ys", Var("j"))
        assert guard.right.right == ListLen("xs")

    def test_arithmetic_recursion_into_operands(self):
        stmts = [Assign("v", Add(ListElem("xs", Var("i")), IntVal(1)))]
        assert [k for k, _ in safety_obligations(stmts)] == ["index bounds"]

    def test_unary_recursion(self):
        stmts = [Assign("v", S.Neg(ListElem("xs", Var("i"))))]
        assert [k for k, _ in safety_obligations(stmts)] == ["index bounds"]

    def test_nested_division_in_divisor(self):
        stmts = [Assign("r", FloorDiv(Var("x"), FloorDiv(Var("y"), IntVal(2))))]
        obligations = safety_obligations(stmts)
        assert len(obligations) == 1
        assert obligations[0][1] == Implies(
            BoolVal(True), Not(Eq(FloorDiv(Var("y"), IntVal(2)), IntVal(0))))

    def test_if_guards_then_branch(self):
        stmts = [If(Var("c"), [Assign("v", ListElem("xs", Var("i")))], [])]
        obligations = safety_obligations(stmts)
        assert obligations[0][1] == Implies(
            Var("c"), And(Le(IntVal(0), Var("i")), Lt(Var("i"), ListLen("xs"))))

    def test_if_guards_else_branch_with_negated_condition(self):
        stmts = [If(Var("c"), [], [Assign("v", ListElem("xs", Var("i")))])]
        obligations = safety_obligations(stmts)
        assert obligations[0][1].left == Not(Var("c"))

    def test_while_guards_body_with_invariant_and_condition(self):
        stmts = [While(Var("b"), [Assign("v", ListElem("xs", Var("i")))],
                       invariant=Var("I"))]
        obligations = safety_obligations(stmts)
        assert obligations[0][1].left == And(Var("I"), Var("b"))

    def test_assert_is_skipped(self):
        assert safety_obligations([Assert(Var("p"))]) == []

    def test_assert_false_stops_the_safety_walk(self):
        """Nothing after `assert False` executes, so an unreachable division
        or subscript is no obligation."""
        stmts = [Assert(BoolVal(False)),
                 Assign("v", ListElem("xs", Var("i"))),
                 Assign("w", FloorDiv(Var("a"), Var("b")))]
        assert safety_obligations(stmts) == []

    def test_a_symbolic_assert_does_not_stop_the_safety_walk(self):
        stmts = [Assert(Var("p")), Assign("v", ListElem("xs", Var("i")))]
        assert [k for k, _ in safety_obligations(stmts)] == ["index bounds"]

    def test_return_value_is_checked(self):
        stmts = [Return(ListElem("xs", Var("i")))]
        assert [k for k, _ in safety_obligations(stmts)] == ["index bounds"]

    def test_fail_is_ignored(self):
        """Fail has no branch in the safety walker and is skipped."""
        assert safety_obligations([Fail("unsupported")]) == []

    def test_branching_program_uses_narrowed_guards(self):
        stmts = [
            If(Var("c"),
               [Assign("v", ListElem("xs", Var("i")))],
               [Assign("w", FloorDiv(Var("a"), Var("b")))]),
        ]
        obligations = safety_obligations(stmts)
        assert [k for k, _ in obligations] == ["index bounds", "division safety"]
        assert obligations[0][1].left == Var("c")
        assert obligations[1][1].left == Not(Var("c"))
