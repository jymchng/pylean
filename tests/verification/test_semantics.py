"""Unit tests for pylean.verification.semantics.

Covers the Sym expression constructors, operator overloads, the ``c``
lifting helper, structural equality/hashing of the frozen dataclasses,
``free_vars``, ``subst`` (including single-pass/no-capture behaviour),
``simplify`` constant folding and identities, and ``to_string``.
"""

import dataclasses

import pytest

from pylean.verification import semantics as S
from pylean.verification.semantics import (
    Add,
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
    Mul,
    Neg,
    Not,
    Or,
    Sub,
    Sym,
    Var,
    c,
    free_vars,
    simplify,
    subst,
    to_string,
)


# ---------------------------------------------------------------------------
# constructors / lifting
# ---------------------------------------------------------------------------

class TestConstructors:
    def test_leaf_constructors(self):
        """Leaf nodes hold the wrapped value under their field name."""
        assert IntVal(3).value == 3
        assert BoolVal(True).value is True
        assert Var("x").name == "x"
        assert ListLen("xs").name == "xs"
        assert ListElem("xs", IntVal(0)).index == IntVal(0)

    def test_ite_constructor(self):
        node = Ite(Var("c"), IntVal(1), IntVal(2))
        assert node.cond == Var("c")
        assert node.then == IntVal(1)
        assert node.orelse == IntVal(2)

    def test_node_repr(self):
        """Dataclass reprs expose the field values."""
        assert repr(IntVal(3)) == "IntVal(value=3)"
        assert repr(Var("x")) == "Var(name='x')"

    def test_nodes_are_frozen(self):
        """Sym nodes are immutable frozen dataclasses."""
        with pytest.raises(dataclasses.FrozenInstanceError):
            IntVal(1).value = 2

    def test_c_lifts_int_and_bool(self):
        """c() wraps plain Python values; bool is checked before int."""
        assert c(5) == IntVal(5)
        assert c(True) == BoolVal(True)
        assert c(False) == BoolVal(False)
        # bool is a subclass of int but must NOT become IntVal
        assert isinstance(c(True), BoolVal)
        assert c(0) == IntVal(0)

    def test_c_passes_sym_through_unchanged(self):
        """A symbolic expression is returned as the very same object."""
        node = Add(Var("x"), IntVal(1))
        assert c(node) is node

    def test_c_rejects_other_values(self):
        """Anything that is not Sym/bool/int cannot be lifted."""
        for bad in ("x", 1.5, None, [1], (1,)):
            with pytest.raises(TypeError, match="cannot lift"):
                c(bad)


# ---------------------------------------------------------------------------
# operator overloads
# ---------------------------------------------------------------------------

class TestOperators:
    def test_arithmetic_builders(self):
        """+ - * // % build the matching binary node."""
        x = Var("x")
        assert x + IntVal(1) == Add(x, IntVal(1))
        assert x - IntVal(1) == Sub(x, IntVal(1))
        assert x * IntVal(2) == Mul(x, IntVal(2))
        assert x // IntVal(2) == FloorDiv(x, IntVal(2))
        assert x % IntVal(2) == Mod(x, IntVal(2))

    def test_reflected_arithmetic_wraps_with_c(self):
        """int op Sym goes through the reflected methods and c()."""
        x = Var("x")
        assert 3 + x == Add(IntVal(3), x)
        assert 3 - x == Sub(IntVal(3), x)
        assert 2 * x == Mul(IntVal(2), x)

    def test_comparisons(self):
        """< <= build Lt/Le; > >= flip the operands."""
        x, y = Var("x"), Var("y")
        assert (x < y) == Lt(x, y)
        assert (x <= y) == Le(x, y)
        assert (x > y) == Lt(y, x)
        assert (x >= y) == Le(y, x)

    def test_logical_builders(self):
        """& builds And, ~ builds Not."""
        x, y = Var("x"), Var("y")
        assert x & y == And(x, y)
        assert BoolVal(True) & x == And(BoolVal(True), x)
        assert ~x == Not(x)

    def test_rand_operand_is_not_coerced(self):
        """Sym.__rand__ does NOT lift its operand (documents current
        behaviour): True & x stores the raw Python bool as the left side."""
        result = True & Var("x")
        assert isinstance(result, And)
        assert result.left is True
        assert result.right == Var("x")


# ---------------------------------------------------------------------------
# structural equality and hashing
# ---------------------------------------------------------------------------

class TestEqualityAndHashing:
    def test_structural_equality(self):
        """Equal-field nodes compare equal regardless of identity."""
        assert Var("x") == Var("x")
        assert Add(Var("x"), IntVal(1)) == Add(Var("x"), IntVal(1))
        assert Var("x") != Var("y")  # dataclass __eq__: simple False

    def test_equality_against_non_sym_is_false(self):
        """Comparing with a plain value yields False, not a proposition."""
        assert (Var("x") == 5) is False
        assert (IntVal(5) == "5") is False

    def test_ne_builds_a_not_eq_proposition(self):
        """Sym.__ne__ is inherited unchanged, so != builds Not(Eq(...))
        even though == is structural -- a documented asymmetry."""
        result = Var("x") != 5
        assert isinstance(result, Not)
        assert result == Not(Eq(Var("x"), 5))

    def test_base_sym_eq_still_builds_eq(self):
        """Only Sym itself (no dataclass) keeps the original __eq__ that
        builds an Eq proposition instead of comparing structurally."""
        a, b = Sym(), Sym()
        assert isinstance(a == b, Eq)
        assert isinstance(a != b, Not)

    def test_value_based_hashing(self):
        """Frozen dataclasses hash by fields, so equal nodes share hashes."""
        assert hash(Var("x")) == hash(Var("x"))
        assert hash(IntVal(4)) == hash(IntVal(4))
        assert len({IntVal(1), IntVal(1), IntVal(2)}) == 2

    def test_sym_as_dict_key(self):
        """Nodes are usable as dictionary keys."""
        table = {Var("x"): "v", IntVal(1): "n"}
        assert table[Var("x")] == "v"
        assert table[IntVal(1)] == "n"

    def test_base_sym_uses_identity_hash(self):
        """Sym itself is not a dataclass, so its hash is object identity
        (the dataclass subclasses override this with value hashing)."""
        node = Sym()
        assert hash(node) == id(node)


# ---------------------------------------------------------------------------
# free_vars
# ---------------------------------------------------------------------------

class TestFreeVars:
    def test_leaf_expressions(self):
        assert free_vars(Var("x")) == ["x"]
        assert free_vars(IntVal(3)) == []
        assert free_vars(BoolVal(True)) == []

    def test_binary_operators_recurse(self):
        expr = Implies(Var("p"), And(Var("q"), Var("r")))
        assert free_vars(expr) == ["p", "q", "r"]

    def test_unary_operators_recurse(self):
        assert free_vars(Neg(Var("x"))) == ["x"]
        assert free_vars(Not(Var("p"))) == ["p"]

    def test_duplicates_are_removed_first_seen_order(self):
        expr = Add(Var("x"), Add(Var("y"), Var("x")))
        assert free_vars(expr) == ["x", "y"]

    def test_listlen_contributes_no_vars(self):
        """The list identifier of ListLen is not a free variable."""
        assert free_vars(ListLen("xs")) == []

    def test_listelem_recurse_into_index_only(self):
        """ListElem recurses into the index; the list name is not a Var."""
        expr = ListElem("xs", Add(Var("i"), IntVal(1)))
        assert free_vars(expr) == ["i"]

    def test_ite_recurses_into_all_three_parts(self):
        assert free_vars(Ite(Var("c"), Var("a"), Var("b"))) == ["c", "a", "b"]

    def test_unknown_node_type_has_no_vars(self):
        assert free_vars(Sym()) == []


# ---------------------------------------------------------------------------
# subst
# ---------------------------------------------------------------------------

class TestSubst:
    def test_substitute_var(self):
        assert subst(Var("x"), {"x": IntVal(3)}) == IntVal(3)

    def test_unmapped_var_unchanged(self):
        assert subst(Var("y"), {"x": IntVal(3)}) == Var("y")

    def test_constants_unchanged(self):
        assert subst(IntVal(1), {"x": Var("y")}) == IntVal(1)
        assert subst(BoolVal(True), {"x": Var("y")}) == BoolVal(True)
        assert subst(ListLen("xs"), {"xs": Var("y")}) == ListLen("xs")

    def test_binary_nodes_rebuilt(self):
        expr = FloorDiv(Var("a"), Mod(Var("b"), Var("c")))
        expected = FloorDiv(IntVal(1), Mod(IntVal(2), IntVal(3)))
        assert subst(expr, {"a": IntVal(1), "b": IntVal(2), "c": IntVal(3)}) == expected

    def test_unary_nodes_rebuilt(self):
        assert subst(Not(Var("p")), {"p": BoolVal(True)}) == Not(BoolVal(True))
        assert subst(Neg(Var("x")), {"x": IntVal(2)}) == Neg(IntVal(2))

    def test_listelem_substitutes_index_only(self):
        """The list name stays; the index expression is substituted."""
        expr = ListElem("xs", Var("i"))
        assert subst(expr, {"i": IntVal(0), "xs": Var("ys")}) == ListElem("xs", IntVal(0))

    def test_single_pass_no_capture(self):
        """Substitution is single-pass: occurrences introduced by the
        replacement are NOT re-substituted."""
        expr = Add(Var("x"), Var("x"))
        result = subst(expr, {"x": Add(Var("x"), IntVal(1))})
        assert result == Add(Add(Var("x"), IntVal(1)), Add(Var("x"), IntVal(1)))
        # the x nested inside the replacement is untouched
        assert result.left.left == Var("x")

    def test_self_mapping_is_identity(self):
        expr = Mul(Var("n"), IntVal(2))
        assert subst(expr, {"n": Var("n")}) == expr

    def test_ite_rebuilt(self):
        expr = Ite(Var("c"), Var("a"), Var("b"))
        assert subst(expr, {"a": IntVal(1), "b": IntVal(2)}) == \
            Ite(Var("c"), IntVal(1), IntVal(2))

    def test_unknown_node_type_returned_as_is(self):
        node = Sym()
        assert subst(node, {"x": IntVal(1)}) is node


# ---------------------------------------------------------------------------
# simplify
# ---------------------------------------------------------------------------

class TestSimplify:
    def test_integer_constant_folding(self):
        assert simplify(Add(IntVal(2), IntVal(3))) == IntVal(5)
        assert simplify(Sub(IntVal(2), IntVal(5))) == IntVal(-3)
        assert simplify(Mul(IntVal(2), IntVal(3))) == IntVal(6)
        assert simplify(FloorDiv(IntVal(7), IntVal(2))) == IntVal(3)
        assert simplify(Mod(IntVal(7), IntVal(2))) == IntVal(1)

    def test_python_floor_division_convention(self):
        """Negative operands follow Python floor semantics."""
        assert simplify(FloorDiv(IntVal(-7), IntVal(2))) == IntVal(-4)
        assert simplify(Mod(IntVal(-7), IntVal(2))) == IntVal(1)

    def test_division_by_zero_is_left_symbolic(self):
        """Constant folding must not evaluate a division by zero."""
        node = FloorDiv(IntVal(1), IntVal(0))
        assert simplify(node) == node
        mod_node = Mod(IntVal(1), IntVal(0))
        assert simplify(mod_node) == mod_node

    def test_comparisons_of_constants(self):
        assert simplify(Eq(IntVal(2), IntVal(2))) == BoolVal(True)
        assert simplify(Eq(IntVal(2), IntVal(3))) == BoolVal(False)
        assert simplify(Lt(IntVal(1), IntVal(2))) == BoolVal(True)
        assert simplify(Lt(IntVal(2), IntVal(1))) == BoolVal(False)
        assert simplify(Le(IntVal(2), IntVal(2))) == BoolVal(True)

    def test_boolean_constant_folding(self):
        assert simplify(And(BoolVal(True), BoolVal(False))) == BoolVal(False)
        assert simplify(Or(BoolVal(False), BoolVal(True))) == BoolVal(True)
        assert simplify(Eq(BoolVal(True), BoolVal(False))) == BoolVal(False)

    def test_and_or_identities(self):
        assert simplify(And(BoolVal(True), Var("p"))) == Var("p")
        assert simplify(And(Var("p"), BoolVal(True))) == Var("p")
        assert simplify(Or(BoolVal(False), Var("p"))) == Var("p")
        assert simplify(Or(Var("p"), BoolVal(False))) == Var("p")

    def test_and_false_and_or_true_are_kept(self):
        """There are no annihilator rules: And(False, p) and Or(True, p)
        are returned unchanged (documented current behaviour)."""
        assert simplify(And(BoolVal(False), Var("p"))) == And(BoolVal(False), Var("p"))
        assert simplify(Or(BoolVal(True), Var("p"))) == Or(BoolVal(True), Var("p"))

    def test_add_zero_identity(self):
        assert simplify(Add(IntVal(0), Var("x"))) == Var("x")
        assert simplify(Add(Var("x"), IntVal(0))) == Var("x")
        assert simplify(Add(IntVal(1), Var("x"))) == Add(IntVal(1), Var("x"))

    def test_mul_identities(self):
        assert simplify(Mul(IntVal(1), Var("x"))) == Var("x")
        assert simplify(Mul(Var("x"), IntVal(1))) == Var("x")
        assert simplify(Mul(IntVal(0), Var("x"))) == IntVal(0)
        assert simplify(Mul(Var("x"), IntVal(0))) == IntVal(0)

    def test_neg_folding(self):
        assert simplify(Neg(IntVal(5))) == IntVal(-5)
        assert simplify(Neg(IntVal(-5))) == IntVal(5)
        assert simplify(Neg(Var("x"))) == Neg(Var("x"))

    def test_not_folding_and_double_negation(self):
        assert simplify(Not(BoolVal(True))) == BoolVal(False)
        assert simplify(Not(BoolVal(False))) == BoolVal(True)
        assert simplify(Not(Not(Var("p")))) == Var("p")

    def test_nested_folding(self):
        expr = Add(Add(IntVal(1), IntVal(2)), Add(Var("x"), IntVal(0)))
        assert simplify(expr) == Add(IntVal(3), Var("x"))

    def test_implies_is_not_simplified(self):
        """simplify has no Implies rules -- the node survives as-is."""
        node = Implies(BoolVal(True), Var("p"))
        assert simplify(node) == node

    def test_ite_folds_a_known_condition(self):
        assert simplify(Ite(BoolVal(True), IntVal(1), IntVal(2))) == IntVal(1)
        assert simplify(Ite(BoolVal(False), IntVal(1), IntVal(2))) == IntVal(2)

    def test_ite_with_equal_branches_is_the_branch(self):
        assert simplify(Ite(Var("c"), IntVal(1), IntVal(1))) == IntVal(1)

    def test_ite_with_a_symbolic_condition_is_kept(self):
        node = Ite(Var("c"), IntVal(1), IntVal(2))
        assert simplify(node) == node

    def test_simplify_of_var_and_unknown_nodes(self):
        assert simplify(Var("x")) == Var("x")
        node = Sym()
        assert simplify(node) is node


# ---------------------------------------------------------------------------
# to_string
# ---------------------------------------------------------------------------

class TestToString:
    def test_leaves(self):
        assert to_string(IntVal(3)) == "3"
        assert to_string(BoolVal(True)) == "True"
        assert to_string(BoolVal(False)) == "False"
        assert to_string(Var("x")) == "x"
        assert to_string(ListLen("xs")) == "len(xs)"
        assert to_string(ListElem("xs", IntVal(0))) == "xs[0]"

    def test_binary_operators(self):
        x, y = Var("x"), Var("y")
        assert to_string(Add(x, IntVal(1))) == "(x + 1)"
        assert to_string(Sub(x, IntVal(1))) == "(x - 1)"
        assert to_string(Mul(x, IntVal(2))) == "(x * 2)"
        assert to_string(FloorDiv(x, y)) == "(x // y)"
        assert to_string(Mod(x, y)) == "(x % y)"
        assert to_string(Eq(x, IntVal(1))) == "(x == 1)"
        assert to_string(Lt(x, IntVal(2))) == "(x < 2)"
        assert to_string(Le(x, IntVal(2))) == "(x <= 2)"
        assert to_string(And(Var("p"), Var("q"))) == "(p and q)"
        assert to_string(Or(Var("p"), Var("q"))) == "(p or q)"
        assert to_string(Implies(Var("p"), Var("q"))) == "(p -> q)"

    def test_unary_operators(self):
        assert to_string(Neg(Var("x"))) == "(-x)"
        assert to_string(Not(Var("p"))) == "(not p)"

    def test_ite_uses_the_python_spelling(self):
        assert to_string(Ite(Var("c"), IntVal(1), IntVal(2))) == "(1 if c else 2)"

    def test_nested_expression(self):
        expr = And(Lt(IntVal(0), Var("x")), Eq(ListElem("xs", Var("i")), Mul(Var("x"), IntVal(2))))
        assert to_string(expr) == "((0 < x) and (xs[i] == (x * 2)))"

    def test_unknown_node_type_raises_key_error(self):
        """to_string has no entry for plain Sym and fails loudly."""
        with pytest.raises(KeyError):
            to_string(Sym())
