"""Cross-check: the SMT encoding and the verification semantics agree.

``discharge.smt_of`` encodes an obligation for a solver while
``verification.semantics`` evaluates the same formula symbolically - two
implementations of one meaning.  A disagreement would mean a solver answers
about a different formula than the one being proved, which the "a solver is
never trusted" rule would hide until a reconstruction slice relied on it.

The goals are closed (no free variables), seeded and small, so both sides have
a definite answer: the semantics folds each one to a value, and the SMT-LIB
text is parsed back and decided with sympy.  Every operator ``_smt_term``
supports is exercised: ``+ - * div mod``, unary ``-``, ``= < <=``, and the
connectives ``and or not =>``.

Division and modulo are generated with a positive divisor only: SMT-LIB's
``div``/``mod`` and Python's ``//``/``%`` agree there, while they can differ in
convention for a negative divisor, which would be a documented gap rather than
an encoding bug.  Nothing here is skipped silently: without sympy the whole
module is skipped by ``importorskip``, and a goal the parser cannot decide
fails the test.
"""

import random
import re

import pytest

sympy = pytest.importorskip("sympy")

from pylean.verification.discharge import smt_of
from pylean.verification.semantics import (
    Add,
    And,
    BoolVal,
    Eq,
    FloorDiv,
    Implies,
    IntVal,
    Le,
    Lt,
    Mod,
    Mul,
    Neg,
    Not,
    Or,
    Sub,
    simplify,
)

SEED = 20261223
TERMS = 24
BOOL_GOALS = 24
DEPTH = 3


# ---------------------------------------------------------------------------
# the semantic side
# ---------------------------------------------------------------------------

def _eval(e):
    """Evaluate a closed goal with the verification semantics.

    ``simplify`` is the semantics' own constant folding and decides every
    arithmetic atom. The connectives are folded here from their evaluated
    sides - ``simplify`` only folds ``and``/``or`` when both children are
    already boolean constants and leaves ``not``/``=>`` to their constructors -
    which is the semantics' definition of each connective, not a second one.
    """
    if isinstance(e, Implies):
        left, right = _eval(e.left), _eval(e.right)
        return BoolVal((not left.value) or right.value)
    if isinstance(e, And):
        left, right = _eval(e.left), _eval(e.right)
        return BoolVal(left.value and right.value)
    if isinstance(e, Or):
        left, right = _eval(e.left), _eval(e.right)
        return BoolVal(left.value or right.value)
    if isinstance(e, Not):
        inner = _eval(e.inner)
        return BoolVal(not inner.value)
    return simplify(e)


def _value(e):
    v = _eval(e)
    assert isinstance(v, IntVal), "generated term is not closed: %r" % (v,)
    return v.value


def _gen_term(rng, depth):
    """A closed Nat term: every operator keeps the value non-negative."""
    if depth <= 0:
        return IntVal(rng.randint(0, 4))
    kind = rng.choice(["leaf", "add", "sub", "mul", "div", "mod"])
    if kind == "leaf":
        return IntVal(rng.randint(0, 4))
    a = _gen_term(rng, depth - 1)
    if kind in ("div", "mod"):
        b = IntVal(rng.randint(1, 3))
    else:
        b = _gen_term(rng, depth - 1)
    if kind == "add":
        return Add(a, b)
    if kind == "mul":
        return Mul(a, b)
    if kind == "sub":
        if _value(a) < _value(b):
            a, b = b, a
        return Sub(a, b)
    if kind == "div":
        return FloorDiv(a, b)
    return Mod(a, b)


def _gen_bool(rng, depth):
    """A closed boolean goal over the shared fragment."""
    if depth <= 0:
        a, b = _gen_term(rng, 2), _gen_term(rng, 2)
        return rng.choice([Eq, Lt, Le])(a, b)
    kind = rng.choice(["atom", "and", "or", "not", "implies", "neg"])
    if kind == "atom":
        return _gen_bool(rng, 0)
    if kind == "neg":
        # unary minus on an integer, compared with itself: exercises `(- x)`
        t = _gen_term(rng, 2)
        return Eq(Neg(t), Sub(IntVal(0), t))
    if kind == "not":
        return Not(_gen_bool(rng, depth - 1))
    left, right = _gen_bool(rng, depth - 1), _gen_bool(rng, depth - 1)
    if kind == "and":
        return And(left, right)
    if kind == "or":
        return Or(left, right)
    return Implies(left, right)


# ---------------------------------------------------------------------------
# the SMT-LIB side
# ---------------------------------------------------------------------------

_TOKEN = re.compile(r"\(|\)|[^\s()]+")


def _sexprs(text):
    """Parse the S-expression forms of an SMT-LIB script."""
    tokens = _TOKEN.findall(text)
    pos = 0

    def parse():
        nonlocal pos
        tok = tokens[pos]
        pos += 1
        if tok == "(":
            out = []
            while tokens[pos] != ")":
                out.append(parse())
            pos += 1
            return out
        return tok

    forms = []
    while pos < len(tokens):
        forms.append(parse())
    return forms


def _sympy_of(node):
    """Translate one parsed SMT-LIB term into a sympy expression."""
    if isinstance(node, str):
        if node == "true":
            return sympy.true
        if node == "false":
            return sympy.false
        if re.fullmatch(r"-?\d+", node):
            return sympy.Integer(int(node))
        return sympy.Symbol(node)
    op = node[0]
    args = [_sympy_of(a) for a in node[1:]]
    if op == "+":
        return sympy.Add(*args)
    if op == "-":
        if len(args) == 1:
            return -args[0]
        return args[0] - args[1]
    if op == "*":
        return sympy.Mul(*args)
    if op == "div":
        return sympy.floor(args[0] / args[1])
    if op == "mod":
        return sympy.Mod(args[0], args[1])
    if op == "=":
        return sympy.Eq(*args)
    if op == "<":
        return sympy.Lt(*args)
    if op == "<=":
        return sympy.Le(*args)
    if op == "and":
        return sympy.And(*args)
    if op == "or":
        return sympy.Or(*args)
    if op == "not":
        return sympy.Not(args[0])
    if op == "=>":
        return sympy.Implies(*args)
    raise AssertionError("the test does not know the SMT-LIB operator %r"
                         % (op,))


def _decide(script):
    """True when the script's assertions are satisfiable, False otherwise."""
    asserts = [form[1] for form in _sexprs(script)
               if isinstance(form, list) and form and form[0] == "assert"]
    assert asserts, "the script asserts nothing:\n" + script
    formula = sympy.And(*[_sympy_of(a) for a in asserts])
    answer = sympy.satisfiable(formula)
    if answer is False or answer is sympy.false:
        return False
    assert answer is True or answer is sympy.true or isinstance(answer, dict), \
        "sympy could not decide the ground formula: %r" % (answer,)
    return True


# ---------------------------------------------------------------------------
# the generated goals (seeded: the same goals every run)
# ---------------------------------------------------------------------------

_rng = random.Random(SEED)
TERM_GOALS = [_gen_term(_rng, DEPTH) for _ in range(TERMS)]
TERM_VALUES = [_value(t) for t in TERM_GOALS]
BOOL_GOALS = [_gen_bool(_rng, DEPTH) for _ in range(BOOL_GOALS)]


@pytest.mark.parametrize("index", range(len(TERM_GOALS)),
                         ids=[str(i) for i in range(len(TERM_GOALS))])
def test_numeric_goal_is_satisfiable_with_its_value(index):
    """A term the semantics evaluates to n is sat when asserted = n."""
    term, value = TERM_GOALS[index], TERM_VALUES[index]
    script = smt_of(Eq(term, IntVal(value)))
    assert script is not None, "the shared fragment encoded %r as None" % (term,)
    assert _decide(script) is True, (
        "the semantics evaluates %r to %d, but the SMT encoding of = %d is unsat"
        % (term, value, value))


@pytest.mark.parametrize("index", range(len(TERM_GOALS)),
                         ids=[str(i) for i in range(len(TERM_GOALS))])
def test_false_equality_is_unsat(index):
    """A term equal to a different number is unsat."""
    term, value = TERM_GOALS[index], TERM_VALUES[index]
    other = value + 1 + (index % 3)
    script = smt_of(Eq(term, IntVal(other)))
    assert script is not None
    assert _decide(script) is False, (
        "the semantics evaluates %r to %d, but the SMT encoding of = %d is sat"
        % (term, value, other))


@pytest.mark.parametrize("index", range(len(BOOL_GOALS)),
                         ids=[str(i) for i in range(len(BOOL_GOALS))])
def test_boolean_goal_matches_the_semantics(index):
    """The encoding of a boolean goal is sat exactly when it evaluates true."""
    goal = BOOL_GOALS[index]
    evaluated = _eval(goal)
    assert isinstance(evaluated, BoolVal), \
        "generated boolean goal is not closed: %r" % (evaluated,)
    script = smt_of(goal)
    assert script is not None, "the shared fragment encoded %r as None" % (goal,)
    assert _decide(script) is evaluated.value, (
        "the semantics evaluates %r to %r, but the SMT encoding says %r"
        % (goal, evaluated.value, _decide(script)))
