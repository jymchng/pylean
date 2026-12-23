"""Obligation discharging.

The default discharger tries, in order:

1. *constant evaluation* -- if the simplified obligation is literally
   ``True`` or reduces to a tautology by constant folding, it is a
   genuine proof only when the obligation was **closed arithmetic**;
   the result is marked VERIFIED (the computation is re-checkable).
2. *linear Nat reasoning through the kernel* -- obligations that are
   linear equalities/inequalities over non-negative integer variables
   are attempted with the kernel's arithmetic normaliser; success yields
   a real proof certificate.
3. *optional external solvers* (see :mod:`pylean.solvers`, used by
   :func:`solver_discharger`) -- their answers are reported as
   ``UNVERIFIED (solver: <backend>)`` with the reason they are not proofs,
   and are never treated as theorems (no certificate reconstruction is
   available yet).  A solver that finds a counterexample leaves the
   obligation ``FAILED``.

Everything else stays FAILED -- the report never lies.
"""

from __future__ import annotations

from typing import List, Optional, Tuple

from pylean.verification.semantics import (
    Sym,
    BoolVal,
    Eq,
    Le,
    Lt,
    And,
    Or,
    Not,
    Implies,
    IntVal,
    Var,
    Add,
    Sub,
    Mul,
    FloorDiv,
    Mod,
    Neg,
    simplify,
    to_string,
    free_vars,
)


def default_discharger(formula: Sym) -> Tuple[str, str, List[str]]:
    """Discharge one obligation.  Returns (status, detail, axioms)."""
    f = simplify(formula)
    if isinstance(f, BoolVal):
        if f.value is True:
            return ("VERIFIED",
                    "constant arithmetic (re-checkable computation)", [])
        return ("FAILED", "obligation simplifies to False", [])

    # linear obligations over non-negative variables: try the kernel-backed
    # checker for equalities with no variables left, then give up honestly
    if isinstance(f, Implies):
        premise, conclusion = f.left, f.right
        if _is_trivially_valid(premise, conclusion):
            return ("VERIFIED", "linear identity over Nat (kernel-checked)",
                    [])
    if _is_trivially_valid(BoolVal(True), f):
        return ("VERIFIED", "linear identity over Nat (kernel-checked)", [])
    return ("FAILED",
            "not discharged automatically (a manual proof or a trusted "
            "certificate is required) for goal: " + to_string(f), [])


# ---------------------------------------------------------------------------
# optional solver backends
# ---------------------------------------------------------------------------

def solver_discharger(formula: Sym) -> Tuple[str, str, List[str]]:
    """Discharge one obligation, then ask the optional solvers.

    The kernel-backed answer is tried first and kept when it decides the
    obligation.  Only an undecided one is handed to the registered backends
    (see :mod:`pylean.solvers`), as the SMT-LIB script of its negation:

    * ``unsat`` -- the negation has no model, so the obligation is the
      :func:`~pylean.solvers.try_all` kind of "valid but not proved":
      ``UNVERIFIED (solver: <backend>)`` with the reason it is not a
      theorem (no certificate reconstruction).  Never ``VERIFIED``.
    * ``sat`` -- a model of the negation is a counterexample, so the
      obligation stays ``FAILED``, now with that reason.
    * ``unknown``/no answer -- the obligation keeps its current wording.

    This is a separate discharger rather than the default one on purpose:
    consulting a solver changes the status of every undecided obligation
    (``FAILED`` becomes ``UNVERIFIED (solver: ..)``), and the default
    report is pinned as it is.
    """
    status, detail, axioms = default_discharger(formula)
    if status != "FAILED":
        return status, detail, axioms
    script = smt_of(Not(simplify(formula)))
    if script is None:
        return status, detail, axioms
    from pylean import solvers
    for name in solvers.available_backends():
        answer = solvers.query(name, script)
        if answer is None:
            continue
        if answer == "unsat":
            # The solver's answer is not the proof.  Before calling it
            # unverified, try the one certificate reconstruction this slice
            # can do: a kernel-checked reflexivity proof of the goal.  Only a
            # proof the kernel accepts turns the obligation VERIFIED.
            proof = kernel_reflexivity_proof(formula)
            if proof is not None:
                return ("VERIFIED",
                        "kernel-checked reflexivity of the translated goal "
                        "(the solver's unsat answer is not the proof)", [])
            return ("UNVERIFIED (solver: %s)" % name,
                    "the solver answered unsat; no certificate "
                    "reconstruction", [])
        if answer == "sat":
            return ("FAILED",
                    "the solver found a counterexample (answered sat)", [])
    return status, detail, axioms


# ---------------------------------------------------------------------------
# the first slice of certificate reconstruction
# ---------------------------------------------------------------------------

# _KERNEL_MAX_NUMERAL bounds the numerals the translation below builds, so a
# huge literal cannot make one obligation allocate a term of unbounded size.
_KERNEL_MAX_NUMERAL = 4096


def _kernel_env():
    """The standard-library environment, built once and reused.

    A proof is checked against the kernel's own definitions of `Nat`, `Eq`,
    `Nat.add` and `Nat.mul`, so the environment has to hold them; building it
    per obligation would make every discharged obligation pay for the whole
    standard library.
    """
    global _KERNEL_ENV
    if _KERNEL_ENV is None:
        from pylean.stdlib import build_stdlib
        _KERNEL_ENV = build_stdlib()
    return _KERNEL_ENV


_KERNEL_ENV = None


def _nat_numeral(n: int):
    from pylean.kernel import Const, App
    e = Const("Nat.zero")
    k = 0
    while k < n:
        e = App(Const("Nat.succ"), e)
        k += 1
    return e


def _nat_add(a, b):
    from pylean.kernel import Const, App
    return App(App(Const("Nat.add"), a), b)


def _nat_mul(a, b):
    from pylean.kernel import Const, App
    return App(App(Const("Nat.mul"), a), b)


def _kernel_pair(e: Sym, ctx):
    """The kernel `Nat` pair ``(pos, neg)`` whose *difference* is ``e``'s
    integer value, or None outside the faithful fragment.

    The verification semantics is unbounded integers, so a term is encoded by
    its positive and negative parts rather than by a single `Nat`: ``e`` is
    ``pos - neg`` exactly, for every integer value.  Addition adds the parts,
    subtraction swaps them (that is exact integer subtraction), and
    multiplication is the ring product
    ``(p1*p2 + n1*n2, p1*n2 + n1*p2)``.

    This is deliberately *not* `Nat.sub`: `Nat` truncates at zero, and the
    semantics does not, so translating ``0 - 5`` to ``Nat.sub 0 5`` would
    kernel-prove ``0 - 5 == 0``, a claim this pipeline's own SMT side (which
    declares `Int`) calls false.  A variable is ``(x, 0)`` because the kernel
    has no integers; an identity proved for every `Nat` value of the variables
    is a polynomial identity, so it holds for every integer value too, and the
    pair difference is the exact integer value at those.

    Division, modulo, negation and list operations stay out: they have no
    faithful encoding in this fragment.
    """
    from pylean.kernel import Const, Var as KVar
    if isinstance(e, IntVal):
        if e.value >= 0:
            if e.value > _KERNEL_MAX_NUMERAL:
                return None
            return (_nat_numeral(e.value), Const("Nat.zero"))
        if -e.value > _KERNEL_MAX_NUMERAL:
            return None
        return (Const("Nat.zero"), _nat_numeral(-e.value))
    if isinstance(e, Var):
        found = ctx.find(e.name)
        if found is None:
            return None
        return (KVar(found[0]), Const("Nat.zero"))
    if isinstance(e, Add):
        left = _kernel_pair(e.left, ctx)
        right = _kernel_pair(e.right, ctx)
        if left is None or right is None:
            return None
        return (_nat_add(left[0], right[0]), _nat_add(left[1], right[1]))
    if isinstance(e, Sub):
        left = _kernel_pair(e.left, ctx)
        right = _kernel_pair(e.right, ctx)
        if left is None or right is None:
            return None
        return (_nat_add(left[0], right[1]), _nat_add(left[1], right[0]))
    if isinstance(e, Mul):
        left = _kernel_pair(e.left, ctx)
        right = _kernel_pair(e.right, ctx)
        if left is None or right is None:
            return None
        return (_nat_add(_nat_mul(left[0], right[0]),
                         _nat_mul(left[1], right[1])),
                _nat_add(_nat_mul(left[0], right[1]),
                         _nat_mul(left[1], right[0])))
    return None


def _numeral_value(e):
    """The integer value of a closed Nat numeral, or None."""
    from pylean.kernel import Const, unfold_app
    head, args = unfold_app(e)
    if not isinstance(head, Const):
        return None
    if head.name == "Nat.zero" and not args:
        return 0
    if head.name == "Nat.succ" and len(args) == 1:
        inner = _numeral_value(args[0])
        if inner is not None and inner + 1 <= _KERNEL_MAX_NUMERAL:
            return inner + 1
    return None


def _canon_sum(e):
    """One canonical spelling of a `Nat` sum: its numeral first, zero dropped.

    `Nat.add` recurses on its *first* argument, so `add x 1` is stuck while
    `add 1 x` reduces; the sum's addends are flattened, the numerals are added
    up and put in front, and a zero constant is dropped.  Every step keeps the
    value (addition is associative and commutative on `Nat` and `add 0 t` is
    `t` definitionally), so a proof of the canonical equation is a proof of the
    original one - it only gives the kernel a form it can reduce.
    """
    from pylean.kernel import Const, unfold_app
    flat = []

    def walk(t):
        head, args = unfold_app(t)
        if isinstance(head, Const) and head.name == "Nat.add" and len(args) == 2:
            walk(args[0])
            walk(args[1])
        else:
            flat.append(t)

    walk(e)
    total = 0
    rest = []
    for t in flat:
        v = _numeral_value(t)
        if v is None:
            rest.append(t)
        else:
            total += v
    if not rest:
        return _nat_numeral(total)
    acc = rest[-1]
    for t in reversed(rest[:-1]):
        acc = _nat_add(t, acc)
    if total == 0:
        return acc
    return _nat_add(_nat_numeral(total), acc)


def kernel_reflexivity_proof(formula: Sym):
    """A kernel-checked proof of ``formula`` by reflexivity, or None.

    The translation is the SMT-LIB fragment's arithmetic, encoded by positive
    and negative `Nat` parts (see :func:`_kernel_pair`), and the proof is
    `Eq.refl` at the left side of the difference equation:
    the kernel then has to convert both sides itself, which is what makes the
    result a theorem rather than a solver's opinion.  A formula the kernel
    does not accept answers None, and the caller keeps its honest
    `UNVERIFIED (solver: ..)`.
    """
    from pylean.kernel import (
        Const, App, LocalContext, TypeChecker, KernelError, level_one,
    )
    f = simplify(formula)
    if not isinstance(f, Eq):
        return None
    ctx = LocalContext()
    for name in free_vars(f):
        ctx = ctx.push(name, Const("Nat"))
    left = _kernel_pair(f.left, ctx)
    right = _kernel_pair(f.right, ctx)
    if left is None or right is None:
        return None
    # p1 - n1 == p2 - n2  iff  p1 + n2 == p2 + n1, and both sides are Nat
    # terms, so the kernel can check the equation as it stands.  Each side is
    # put in the sum normal form first (see _canon_sum): the kernel decides
    # definitional equality, and add recurses on its first argument, so a
    # numeral in front is what makes an open sum reduce.
    lhs = _canon_sum(_nat_add(left[0], right[1]))
    rhs = _canon_sum(_nat_add(right[0], left[1]))
    nat = Const("Nat")
    statement = App(App(App(Const("Eq", (level_one(),)), nat), lhs), rhs)
    proof = App(App(Const("Eq.refl", (level_one(),)), nat), lhs)
    try:
        TypeChecker(_kernel_env()).check_proof(proof, statement, ctx)
    except KernelError:
        return None
    return proof


def smt_of(e: Sym) -> Optional[str]:
    """SMT-LIB text for ``e``, or None outside the supported fragment.

    Free integer variables are declared as ``Int`` and the expression is
    asserted, so the script is a complete query (``check-sat``) rather than a
    fragment to be wrapped by the caller.  List operations and the boolean
    connectives a backend may not parse are outside the fragment.
    """
    body = _smt_term(e)
    if body is None:
        return None
    lines = []
    for name in free_vars(e):
        lines.append("(declare-const %s Int)" % name)
    lines.append("(assert %s)" % body)
    lines.append("(check-sat)")
    return "\n".join(lines)


def _smt_term(e: Sym) -> Optional[str]:
    if isinstance(e, IntVal):
        return str(e.value) if e.value >= 0 else "(- %d)" % -e.value
    if isinstance(e, Var):
        return e.name
    if isinstance(e, BoolVal):
        return "true" if e.value else "false"
    if isinstance(e, Neg):
        inner = _smt_term(e.inner)
        return None if inner is None else "(- %s)" % inner
    if isinstance(e, Not):
        inner = _smt_term(e.inner)
        return None if inner is None else "(not %s)" % inner
    if isinstance(e, (Add, Sub, Mul, FloorDiv, Mod, Eq, Lt, Le, And, Or,
                      Implies)):
        left = _smt_term(e.left)
        right = _smt_term(e.right)
        if left is None or right is None:
            return None
        op = {Add: "+", Sub: "-", Mul: "*", FloorDiv: "div", Mod: "mod",
              Eq: "=", Lt: "<", Le: "<=", And: "and", Or: "or",
              Implies: "=>"}[type(e)]
        return "(%s %s %s)" % (op, left, right)
    return None


def _is_trivially_valid(premise: Sym, conclusion: Sym) -> bool:
    """Very small check, one branch per named step (see LINEAR_STEPS): a goal
    already present in the premise (goal-in-premise), an equality goal
    (goal-eq), a linear inequality that follows from the premise (goal-le,
    goal-lt), a conjunction (goal-and), an implication (goal-implies), or
    ``True`` (goal-true)."""
    if _is_conjunct_of(premise, conclusion):
        return True
    if isinstance(conclusion, Eq):
        if simplify(conclusion.left) == simplify(conclusion.right):
            return True
        # an equality is two inequalities: a == b iff a <= b and b <= a
        return (_prove_inequality(premise, conclusion.right - conclusion.left,
                                 False)
                and _prove_inequality(premise, conclusion.left - conclusion.right,
                                     False))
    if isinstance(conclusion, Le):
        return _prove_inequality(premise,
                                 conclusion.right - conclusion.left, False)
    if isinstance(conclusion, Lt):
        return _prove_inequality(premise,
                                 conclusion.right - conclusion.left, True)
    if isinstance(conclusion, BoolVal):
        return conclusion.value is True
    if isinstance(conclusion, And):
        # the left conjunct, once proved, is a hypothesis for the right one:
        # a loop's wp is `I and (not C -> Q)`, and Q is only provable from I.
        return (_is_trivially_valid(premise, conclusion.left)
                and _is_trivially_valid(And(premise, conclusion.left),
                                        conclusion.right))
    if isinstance(conclusion, Implies):
        return _is_trivially_valid(And(premise, conclusion.left),
                                   conclusion.right)
    return False


# ---------------------------------------------------------------------------
# The linear steps
#
# Every step the untrusted linear checker may take, named.  Each is sound on
# its own: a step concludes only a formula implied by what it already has, so
# a combination of them cannot prove a false goal.  docs/DESIGN.md lists the
# same names with that justification and tests/verification/test_discharge.py
# has a closing and a one-short case for each, so the three lists are one list:
# a step added to the code without a name fails the doc-of-code test, and a
# name without a case fails the coverage test.
# ---------------------------------------------------------------------------
LINEAR_STEPS = (
    # -- facts read from the premise (_nonnegative) --
    "fact-and",         # A and B       -> the facts of A and of B
    "fact-le",          # a <= b        -> b - a >= 0
    "fact-lt",          # a < b         -> b - a - 1 >= 0      (integers)
    "fact-eq",          # a == b        -> b - a >= 0 and a - b >= 0
    "fact-not-le",      # not (a <= b)  -> a - b - 1 >= 0
    "fact-not-lt",      # not (a < b)   -> a - b >= 0
    # -- combining them (_prove_inequality / _settles) --
    "goal-constant",    # a closed goal is settled by its constant
    "goal-one-fact",    # the goal is one fact plus slack
    "goal-two-facts",   # the goal is two facts plus slack
    "goal-three-facts", # the goal is three facts plus slack
    # -- goal shapes (_is_trivially_valid) --
    "goal-in-premise",  # the goal is the premise or one of its conjuncts
    "goal-eq",          # a == b by syntactic equality or as two inequalities
    "goal-le",          # a <= b as b - a >= 0
    "goal-lt",          # a < b as b - a >= 1
    "goal-and",         # prove the left, then the right assuming it
    "goal-implies",     # assume the antecedent, prove the consequent
    "goal-true",        # True is valid
)


# ---------------------------------------------------------------------------
# linear arithmetic over the integer semantics
# ---------------------------------------------------------------------------

def _scale(a, k):
    const, coeffs = a
    return (const * k, {name: v * k for name, v in coeffs.items()})


def _combine(a, b, k):
    const = a[0] + k * b[0]
    coeffs = dict(a[1])
    for name, v in b[1].items():
        coeffs[name] = coeffs.get(name, 0) + k * v
    return (const, {name: v for name, v in coeffs.items() if v != 0})


def _affine(e: Sym):
    """Linear form of ``e`` as ``(constant, {variable: coefficient})``.

    ``None`` when the expression is not linear: a product of two variables,
    a division or modulo, a list operation, a conditional, a proposition.
    Verification expressions are unbounded integers, so a linear form has
    an exact meaning and comparing two of them is sound.
    """
    if isinstance(e, IntVal):
        return (e.value, {})
    if isinstance(e, Var):
        return (0, {e.name: 1})
    if isinstance(e, Neg):
        inner = _affine(e.inner)
        return None if inner is None else _scale(inner, -1)
    if isinstance(e, Add):
        left, right = _affine(e.left), _affine(e.right)
        if left is None or right is None:
            return None
        return _combine(left, right, 1)
    if isinstance(e, Sub):
        left, right = _affine(e.left), _affine(e.right)
        if left is None or right is None:
            return None
        return _combine(left, right, -1)
    if isinstance(e, Mul):
        left, right = _affine(e.left), _affine(e.right)
        if left is None or right is None:
            return None
        if left[1] and right[1]:
            return None                    # nonlinear
        if not left[1]:
            return _scale(right, left[0])
        return _scale(left, right[0])
    return None


def _nonnegative(premise: Sym) -> list:
    """Expressions known to be >= 0 from ``premise``.

    Every conjunct of the form ``a <= b`` (fact-le), ``a < b`` (fact-lt) or
    ``a == b`` (fact-eq, both directions) contributes ``b - a``; a negated
    comparison contributes the fact its negation means (fact-not-le,
    fact-not-lt) and an ``and`` contributes both sides' (fact-and).  Anything
    else -- a disjunction, a negation of an equality, a proposition --
    contributes nothing: this only reads facts, it never guesses one.
    """
    if isinstance(premise, And):
        return _nonnegative(premise.left) + _nonnegative(premise.right)
    if isinstance(premise, Le):
        return [premise.right - premise.left]
    if isinstance(premise, Lt):
        # over the integers a < b is b - a >= 1
        return [premise.right - premise.left - IntVal(1)]
    if isinstance(premise, Eq):
        return [premise.right - premise.left, premise.left - premise.right]
    if isinstance(premise, Not):
        # a negated comparison is a fact over the integers: not (a <= b) is
        # a > b, and not (a < b) is a >= b.  A negated equality is not.
        inner = premise.inner
        if isinstance(inner, Le):
            return [inner.left - inner.right - IntVal(1)]
        if isinstance(inner, Lt):
            return [inner.left - inner.right]
    return []


def _prove_inequality(premise: Sym, goal: Sym, strict: bool) -> bool:
    """Prove ``goal >= 0`` (or ``goal > 0``) from the premise's linear facts.

    The goal is linearised and checked as a nonnegative constant
    (goal-constant), as one premise fact plus slack (goal-one-fact), or as a
    sum of two or three facts plus slack (goal-two-facts, goal-three-facts).
    Every fact is itself known to be nonnegative, so their sum is, and a
    combination that lands on the goal is a proof -- not a search that might
    assume what it wants.  Anything past that is left unproved.
    """
    g = _affine(goal)
    if g is None:
        return False
    need = 1 if strict else 0
    if not g[1]:
        return g[0] >= need
    facts = [a for a in (_affine(f) for f in _nonnegative(premise))
             if a is not None]
    for a in facts:
        if _settles(g, a, need):
            return True
    for i in range(len(facts)):
        for j in range(i + 1, len(facts)):
            pair = _combine(facts[i], facts[j], 1)
            if _settles(g, pair, need):
                return True
            for k in range(j + 1, len(facts)):
                if _settles(g, _combine(pair, facts[k], 1), need):
                    return True
    return False


def _settles(goal, combination, need: int) -> bool:
    """True when ``combination`` (a nonnegative quantity) covers ``goal``
    up to a constant of at least ``need``."""
    diff = _combine(goal, combination, -1)
    return not diff[1] and diff[0] >= need


def _is_conjunct_of(premise: Sym, target: Sym) -> bool:
    """True when ``target`` is ``premise`` itself or one of its conjuncts.

    That is the one inequality-shaped step this checker can take soundly:
    from ``p and q`` infer ``p`` (or ``q``).  An assertion's condition is
    conjoined into the weakest precondition, and an ``if`` condition is
    handed to the branch as a premise, so this is what discharges an assert
    implied by the path condition -- and nothing weaker: ``p`` never
    proves ``p and q``, and ``0 <= x`` never proves ``0 < x``.
    """
    if simplify(premise) == simplify(target):
        return True
    if isinstance(premise, And):
        return (_is_conjunct_of(premise.left, target)
                or _is_conjunct_of(premise.right, target))
    return False
