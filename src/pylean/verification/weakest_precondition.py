"""Weakest-precondition calculus for the verified Python subset.

Statements are a small imperative language.  ``wp(stmt, Q)`` computes the
weakest precondition symbolically.  Loops require explicit invariants
(passed as ``invariant`` clauses) -- the generator never assumes
termination: total correctness requires a separate variant obligation.

Python semantics modelled:

* unbounded integers (arbitrary precision, as in real Python),
* floor division / modulo with the Python sign convention,
* division and modulo by zero raise ``ZeroDivisionError`` (a safety
  obligation is generated for the divisor),
* subscript on a list of known length raises ``IndexError`` for out-of
  range indices (a bounds obligation is generated).

``break`` and ``continue`` are handled compositionally rather than by
unrolling: inside a loop body ``continue`` has the invariant as its
postcondition (the rest of the body is skipped and the next iteration
starts from the invariant) and ``break`` has the loop's own
postcondition (the rest of the loop is skipped and the state at the
break has to satisfy what follows the loop).  Both are folded into the
loop-invariant preservation obligation, so a break path that cannot
establish the postcondition is reported as FAILED, never accepted.

``while ... else`` keeps Python's two exits apart: the ``else`` tail is the
continuation of the normal exit (guard false), so the exit obligation and
the returned precondition use ``wp(tail, Q)``, while a ``break`` still
lands on ``Q`` directly and therefore never runs the tail.

Statements after a ``return`` in the same block are unreachable, so they
are dropped before analysis: ``wp([return e, ...rest], Q)`` is
``wp([return e], Q)``, and the safety walk stops at the return as well, so
dead code cannot add a division or bounds obligation.  The drop is per
sequence and only for a ``return`` written directly in it: a ``return``
inside an ``if`` branch does not prove the code after the ``if`` dead (the
other branch may fall through), so that code is still analysed.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple

from pylean.verification import semantics as _sem
from pylean.verification.semantics import (
    Sym,
    And,
    Or,
    Not,
    Implies,
    Eq,
    Le,
    Lt,
    BoolVal,
    IntVal,
    Ite,
    Var,
    ListLen,
    c,
    free_vars,
    subst,
    simplify,
    to_string,
    negate,
)

Add = _sem.Add
Sub = _sem.Sub
Mul = _sem.Mul
FloorDiv = _sem.FloorDiv
Mod = _sem.Mod
ListElem = _sem.ListElem
Neg = _sem.Neg


# ---------------------------------------------------------------------------
# statements
# ---------------------------------------------------------------------------

@dataclass
class Assign:
    name: str
    value: Sym


@dataclass
class AugAssign:
    name: str
    op: str            # "+", "-", "*", "//", "%"
    value: Sym


@dataclass
class If:
    cond: Sym
    then: List
    orelse: List


@dataclass
class While:
    cond: Sym
    body: List
    invariant: Sym
    variant: Optional[Sym] = None     # termination measure (decreases)
    # Where the loop is written, used to attribute its obligations in the
    # report ("line 12").  Empty for a hand-built statement, which keeps the
    # bare obligation names.
    label: str = ""
    # Python's `while ... else`: the tail runs when the loop exits because the
    # guard failed, and never when it exits through `break`.
    orelse: List = field(default_factory=list)


@dataclass
class Assert:
    cond: Sym
    message: str = ""


@dataclass
class Return:
    value: Sym


@dataclass
class Break:
    """Exit the innermost loop.

    Its wp is that loop's postcondition: the state at a ``break`` has to
    satisfy whatever the code after the loop expects.  (The loop invariant
    also holds there, but it is already guaranteed by the path condition, so
    requiring it again would only weaken what the discharger is handed.)

    ``post`` is that postcondition read in the SSA names live at this
    ``break``, filled in by the ``While`` rule (see ``_annotate_breaks``).
    ``None`` keeps the historical reading, the loop's postcondition over the
    names at loop entry, which is what a hand-built statement gets.

    ``scope`` is the name binding at the exit, for a ``break`` of an unrolled
    ``for``: its wp maps the postcondition from the loop's final names to
    these, so the path is checked in the state it really leaves.  It is None
    for a ``while``'s break, where the invariant is the summary instead.
    """

    scope: Optional[Dict[str, Sym]] = None
    post: Optional[Sym] = None


@dataclass
class Continue:
    """Jump to the next iteration of the innermost loop.

    Its wp is that loop's invariant: the rest of the body is skipped, and the
    state must satisfy the invariant the next iteration starts from.

    ``scope`` is the name binding at the jump, for a ``continue`` of an
    unrolled ``for`` (see ``Break``).
    """

    scope: Optional[Dict[str, Sym]] = None


@dataclass
class UnrolledFor:
    """A ``for`` over a literal, unrolled into one copy per element.

    ``copies[k]`` is the translated body of the k-th copy, ``entry_scopes[k]``
    the name binding at its start and ``final_scope`` the binding after the
    last copy.  A ``break`` leaves the whole statement and a ``continue`` goes
    to the next copy, but each exit is only on its own path: the scopes are
    what lets the wp below restate a postcondition in the names live at that
    exit, so a branch that exits and a branch that continues are both checked
    in the state they really leave.
    """

    copies: List[List]
    entry_scopes: List[Dict[str, Sym]]
    final_scope: Dict[str, Sym]
    # The invariant checks as (label, condition, copies before it): one per
    # iteration plus the exit.  They are kept apart from the copies so each is
    # an obligation of its own kind instead of a conjunct of the postcondition.
    checks: List[Tuple[str, Sym, int]]


@dataclass
class Noop:
    """An expression statement that changes no state (``print(...)``).

    Its wp is its continuation, but its operands are still evaluated, so the
    safety walk has to see them: ``print(a[i])`` has the same index-bounds
    obligation as any other ``a[i]``.  Keeping the translated operands in the
    statement is what lets the walk find them after the print itself is gone.
    """

    exprs: List[Sym] = field(default_factory=list)


@dataclass
class Raise:
    """An exception exit (``raise ValueError(...)``).

    It ends the path: the wp of the continuation is ``False``, because nothing
    after it runs (``_live_prefix`` drops the rest).  ``exception`` labels the
    obligation the rule records - the path is never silently assumed away -
    and ``exprs`` are the arguments, which are evaluated before the raise and
    so still belong to the safety walk.

    A branch that ends in a raise is an exceptional exit, not a normal one:
    the ``if`` rule does not ask it to establish the postcondition (the
    function does not return normally there), while the recorded obligation
    is what keeps it from being treated as proved.
    """

    exception: str
    exprs: List[Sym] = field(default_factory=list)
    # The statements of a matching handler, when this raise is caught (see
    # the `try` translation): the raise path is then the handler's wp instead
    # of an unproved exit.  None means nothing catches it.
    handler: Optional[List] = None


@dataclass
class Fail:                        # an unsupported construct
    reason: str


@dataclass
class _Loop:
    """What `break` and `continue` mean inside one loop body.

    ``invariant`` is the loop's invariant (where `continue` lands) and
    ``post`` is the loop's own postcondition (where `break` lands).  The
    While rule puts one of these in scope for its body, replacing any
    context of an enclosing loop, so a `break` always exits the innermost
    one.

    ``ambient`` is the conjunction of this loop's invariant with every
    enclosing loop's invariant: those hold at this point, so a nested loop's
    preservation obligation may assume them.  It is what keeps an inner
    loop's obligation from being discharged (or blamed) using only the
    outer bookkeeping.
    """
    invariant: Sym
    post: Sym
    ambient: Sym
    # The name bindings `invariant` and `post` are written in, for an unrolled
    # `for` whose exits carry their own scope.  None for a `While`, whose
    # invariant is the summary and whose exits need no renaming.
    invariant_scope: Optional[Dict[str, Sym]] = None
    post_scope: Optional[Dict[str, Sym]] = None


def wp(stmts: List, Q: Sym) -> Tuple[Sym, List[Tuple[str, Sym]]]:
    """Weakest precondition of a statement list w.r.t. postcondition ``Q``.

    Returns ``(wp, side_obligations)`` where side obligations are the
    safety conditions (division by zero, index bounds) encountered.
    """
    obligations: List[Tuple[str, Sym]] = []
    # `post` is the function's own postcondition, threaded through the walk
    # unchanged. A `return` is a terminal statement: its weakest precondition is
    # the postcondition at that exit, NOT the wp of the statements after it,
    # which are unreachable from there. Computing it from the running
    # continuation loses every return but the last (the continuation has already
    # substituted `__result__` away), which is exactly how an early return could
    # escape a postcondition or a function invariant.
    result = _wp_seq(stmts, Q, obligations, None, Q)
    return result, obligations


def _live_prefix(stmts: List) -> List:
    """The statements of one sequence that can execute.

    A ``return`` leaves the function, a ``raise`` leaves it abnormally and
    ``assert False`` can never succeed, so everything after them in the same
    block is unreachable.  Only one written directly in the sequence counts:
    a return, a raise or a dead assert inside an ``if`` branch does not prove
    the tail dead, because the other branch may fall through.
    """
    for i, stmt in enumerate(stmts):
        if isinstance(stmt, (Return, Raise)) or _is_dead_assert(stmt):
            return stmts[:i + 1]
    return stmts


def _refuted(guard: Sym) -> Sym:
    """A goal saying ``guard`` does not hold, in a shape a proof can read.

    The linear discharger reasons about comparisons, not ``Not``, so the
    negation of a comparison is written as the opposite comparison:
    ``not (a < b)`` is ``b <= a`` and ``not (a <= b)`` is ``b < a``.  A
    ``Not`` is unwrapped (double negation), and anything else stays
    ``Not(guard)``.
    """
    if isinstance(guard, Lt):
        return Le(guard.right, guard.left)
    if isinstance(guard, Le):
        return Lt(guard.right, guard.left)
    if isinstance(guard, Not):
        return guard.inner
    return Not(guard)


def _refute_exception_paths(obligations, mark: int, guard: Sym) -> None:
    """Restate the exception obligations a raise-ending branch generated.

    The branch is entered only when ``guard`` holds, so "this exception path
    is not taken" is ``not guard``.  The Raise rule states it as ``False``
    (always FAILED); with the branch's guard the discharger can VERIFY it when
    the precondition refutes the guard, and it stays FAILED otherwise - the
    raise is never silently dropped either way.
    """
    for i in range(mark, len(obligations)):
        label, formula = obligations[i]
        if label.startswith("exception path") and formula == BoolVal(False):
            obligations[i] = (label, _refuted(guard))


def _ends_with_raise(stmts: List) -> bool:
    """True when every path of ``stmts`` ends in a raise.

    After ``_live_prefix`` the only statement left at the end is the first
    one that cannot fall through; a raise there means the sequence leaves the
    function abnormally, so an ``if`` branch holding it has no normal exit to
    establish the postcondition for.  A raise that a handler catches is not
    such an exit: the handler is the continuation, so it stays in the normal
    path.
    """
    live = _live_prefix(stmts)
    return (bool(live) and isinstance(live[-1], Raise)
            and live[-1].handler is None)


def _is_dead_assert(stmt) -> bool:
    """True for an ``assert`` whose condition is the constant ``False``.

    Its path can never continue: the assertion itself is the only thing left
    to check, and the code after it is unreachable.
    """
    if not isinstance(stmt, Assert):
        return False
    cond = simplify(stmt.cond)
    return isinstance(cond, BoolVal) and not cond.value


def _wp_seq(stmts: List, Q: Sym, obligations, loop=None,
            post: Sym = None) -> Sym:
    if post is None:
        post = Q
    result = Q
    for stmt in reversed(_live_prefix(stmts)):
        mark = len(obligations)
        result = _wp(stmt, result, obligations, loop, post)
        # An initialization obligation is stated in the state where its loop
        # is entered.  The statements before that loop are part of that
        # state, so their weakest precondition is pushed into the formula.
        # Obligations `stmt` itself just generated are already stated at its
        # own entry and are left alone (only indices below `mark` are ours).
        i = 0
        while i < mark:
            label, formula = obligations[i]
            if _is_init_label(label) or _is_check_label(label):
                obligations[i] = (label,
                                  simplify(_wp(stmt, formula, [], loop)))
            i = i + 1
    return simplify(result)


def _bind_wp(name: str, value: Sym, Q: Sym) -> Sym:
    """Weakest precondition of ``name := value`` with respect to ``Q``.

    A conditional expression is case-split rather than substituted as a
    value: ``wp(x := a if c else b, Q)`` is
    ``(c -> Q[a/x]) and (not c -> Q[b/x])``, the same conjunction the if
    statement produces, and never a disjunction that would let one branch
    stand in for the other.
    """
    if isinstance(value, Ite):
        return simplify(And(
            Implies(value.cond, _bind_wp(name, value.then, Q)),
            Implies(Not(value.cond), _bind_wp(name, value.orelse, Q))))
    return simplify(subst(Q, {name: value}))


def _wp(stmt, Q: Sym, obligations, loop=None, post: Sym = None) -> Sym:
    if isinstance(stmt, Assign):
        return _bind_wp(stmt.name, stmt.value, Q)

    if isinstance(stmt, AugAssign):
        # `x op= e` is `x = x op e`, so its weakest precondition is the
        # assignment's with the expanded right-hand side.  Only the operators
        # the semantics models have an expansion; anything else is the same
        # unsupported-construct obligation `Fail` records, so it is never
        # silently treated as a no-op or reported as proved.
        op_fn = {"+": Add_of, "-": lambda a, b: a - b, "*": lambda a, b: a * b,
                 "//": lambda a, b: a // b, "%": lambda a, b: a % b}.get(
                     stmt.op)
        if op_fn is None:
            obligations.append(("unsupported construct", BoolVal(False)))
            return Q
        value = c(op_fn(Var(stmt.name), stmt.value))
        return simplify(subst(Q, {stmt.name: value}))

    if isinstance(stmt, If):
        # Both branches must establish Q under their respective guards:
        # conjoining the branch obligations never drops a branch.  A branch
        # that ends in a raise is the exception: it leaves the function
        # abnormally, so the normal postcondition is vacuous there.  Its
        # raise obligation (recorded by the Raise rule) is what keeps the
        # path from being assumed away.
        mark = len(obligations)
        then_wp = _wp_seq(stmt.then, Q, obligations, loop, post)
        if _ends_with_raise(stmt.then):
            then_wp = BoolVal(True)
            _refute_exception_paths(obligations, mark, stmt.cond)
        mark = len(obligations)
        else_wp = _wp_seq(stmt.orelse, Q, obligations, loop, post)
        if _ends_with_raise(stmt.orelse):
            else_wp = BoolVal(True)
            _refute_exception_paths(obligations, mark, negate(stmt.cond))
        return simplify(And(Implies(stmt.cond, then_wp),
                            Implies(Not(stmt.cond), else_wp)))

    if isinstance(stmt, (Break, Continue)):
        # `break` leaves the loop, so the rest of the body (and of the loop)
        # is replaced by the loop's postcondition; `continue` skips to the
        # next iteration, whose precondition is the invariant.  Neither can
        # occur outside a loop in a program the translator accepts, but the
        # statement list is a public dataclass language, so an unhandled one
        # is reported rather than silently treated as a no-op.
        if loop is None:
            obligations.append(("unsupported construct", BoolVal(False)))
            return Q
        if isinstance(stmt, Break):
            # An unrolled `for`'s break carries its exit scope; a While's
            # break is annotated with its postcondition in live SSA names,
            # and a hand-built one keeps the loop-entry reading.
            if stmt.scope is not None:
                return _exit_state(stmt.scope, loop.post, loop.post_scope)
            return stmt.post if stmt.post is not None else loop.post
        if stmt.scope is not None:
            return _exit_state(stmt.scope, loop.invariant,
                               loop.invariant_scope)
        return loop.invariant

    if isinstance(stmt, UnrolledFor):
        # The unrolled loop is a sequence of copies, but a `break`/`continue`
        # in one of them is an exit *on its path only*: the wp of copy k is
        # taken with the copies after it as the continuation, and with the
        # postcondition/next-copy restated in the names live where the exit
        # happens.  `entry_scopes` and `final_scope` are exactly that
        # restatement, one copy at a time, and the `If` rule around a branch
        # that exits already conjoins its two paths - so the other path still
        # runs the later copies.
        outer = loop.ambient if loop is not None else BoolVal(True)
        cont = Q
        for k in range(len(stmt.copies) - 1, -1, -1):
            entry = stmt.entry_scopes[k]
            next_scope = (stmt.entry_scopes[k + 1]
                          if k + 1 < len(stmt.copies) else stmt.final_scope)
            inner = _Loop(cont, Q, outer,
                          invariant_scope=next_scope,
                          post_scope=stmt.final_scope)
            cont = _wp_seq(stmt.copies[k], cont, obligations, inner, post)
        for label, cond, upto in stmt.checks:
            obligations.append(
                (label, _check_wp(stmt, cond, upto, outer)))
        return cont

    if isinstance(stmt, While):
        # invariant init:   I  must hold before the loop
        # invariant preservation:  I and cond -> wp(body, I)
        # exit:             I and not cond -> Q
        #
        # Inside the body `continue` re-establishes I and `break` has to
        # establish Q, so both exits are folded into the preservation
        # obligation: a break path whose state cannot satisfy the
        # postcondition makes that obligation FAILED rather than silently
        # leaving the loop.
        inv = stmt.invariant
        outer = loop.ambient if loop is not None else BoolVal(True)
        ambient = simplify(And(outer, inv))
        inner = _Loop(inv, Q, ambient)
        # The body is analysed with the invariant as its own postcondition
        # (that is what `continue` re-establishes), but `post` is handed down
        # unchanged as well: a `return` written inside the loop leaves the
        # *function*, so it is checked against the function postcondition, not
        # against the invariant it happens to satisfy.
        #
        # A `break` exits here too, and its state is the one the body built at
        # that point - not the loop-entry one.  Annotating the breaks first
        # states each one over the SSA names live on its path, so the
        # postcondition is not read against names a skipped assignment would
        # have defined.
        body = _annotate_breaks(stmt.body, Q)
        body_wp = _wp_seq(body, inv, obligations, inner, post)

        # initialization: the invariant has to hold on entry.  The formula is
        # stated at the loop and `_wp_seq` pushes the preceding statements into
        # it, so it is wp(init, I) and not merely I in the final state.
        obligations.append((_loop_kind("loop invariant initialization", stmt),
                            inv))
        preserve = simplify(Implies(And(ambient, stmt.cond), body_wp))
        obligations.append((_loop_kind("loop invariant preservation", stmt),
                            preserve))
        if stmt.variant is not None:
            # termination: the variant stays >= 0 and strictly decreases.
            # The post-body value is the variant symbolically executed
            # through the body, not the pre-state expression under a
            # self-mapping: the latter compares the variant with itself
            # (`x < x`) and can never be discharged.
            after = _variant_after(stmt.body, stmt.variant)
            if after is None:
                # A branch, a nested loop or an exit statement: the value
                # after the body cannot be tracked exactly, so the
                # obligation is reported as unproved rather than as a false
                # decrease.
                obligations.append((_loop_kind("termination variant", stmt),
                                    BoolVal(False)))
            else:
                post, facts = after
                premise = And(ambient, stmt.cond)
                for fact in facts:
                    # The equalities that define the post-body names; they
                    # are what lets the discharger relate post to pre.
                    premise = And(premise, fact)
                decrease = simplify(Implies(
                    premise,
                    And(Le(IntVal(0), stmt.variant),
                        Lt(post, stmt.variant))))
                obligations.append((_loop_kind("termination variant", stmt),
                                    decrease))
        # exit: on leaving the loop the state satisfies the invariant and the
        # negated guard, and that is what has to establish Q.  It is its own
        # obligation (with the invariant in the premise) because the main
        # postcondition alone would check Q without assuming I, reporting a
        # true postcondition as FAILED -- or, if Q were dropped, accepting a
        # loop whose exit state does not satisfy it.
        #
        # `while ... else`: the tail belongs to the normal exit only.  It is
        # the continuation of the `not cond` path (so the exit obligation and
        # the returned wp use wp(tail, Q)), while a `break` still lands on Q
        # directly through the preservation obligation above - that is the
        # whole difference between the two exits, and it is what makes a
        # `break` skip the tail.
        #
        # The guard is a short-circuit expression, so leaving the loop is
        # `not (a and b)`, pushed to `not a or not b` by `negate`: the second
        # operand was never evaluated when the first failed.
        tail_wp = Q
        if stmt.orelse:
            tail_wp = _wp_seq(stmt.orelse, Q, obligations, loop, post)
        exit_wp = simplify(Implies(And(ambient, negate(stmt.cond)), tail_wp))
        # The exit after an iteration reads the final SSA names instead: the
        # guard failed *after* the body ran, so `result` is the value the last
        # iteration gave it.  The zero-iteration exit stays checked by the
        # wp below (`I and (not C -> Q)`), which is substituted through the
        # statements before the loop.
        after_exit = _after_iteration(stmt, tail_wp)
        if after_exit is not None:
            exit_wp = simplify(after_exit)
        obligations.append((_loop_kind("loop exit", stmt), exit_wp))
        return simplify(And(inv, Implies(negate(stmt.cond), tail_wp)))

    if isinstance(stmt, Noop):
        # The operands were evaluated, but nothing is bound: the state after
        # it is the state before it.  Their safety obligations are the
        # separate walk's (see safety_obligations), not this one's.
        return Q

    if isinstance(stmt, Assert):
        # wp(assert cond, Q) = cond and (cond -> Q): the condition has to
        # hold here, and the continuation may assume it.  Keeping the
        # implication instead of simplifying to Q is deliberate -- it is
        # what hands `cond` to the discharger as a hypothesis while proving
        # Q, so an assertion implied by the path condition is provable and
        # one that is not stays FAILED.  No separate side obligation is
        # emitted: it could not see the path condition and would report a
        # symbolic `cond` as unprovable even when the main obligation is
        # discharged.
        #
        # `assert False` is the case stated exactly: nothing below it can
        # run, so its wp is `False` itself, not `False and Q` - the shape of
        # Q (and whatever obligations the unreachable code would generate)
        # must not survive.  The sequence walk already drops that code (see
        # _live_prefix), so this is the same fact at the statement level.
        cond = simplify(stmt.cond)
        if isinstance(cond, BoolVal) and not cond.value:
            return BoolVal(False)
        return simplify(And(cond, Implies(cond, Q)))

    if isinstance(stmt, Return):
        # The function's postcondition, not the continuation: see wp().
        if post is None:
            post = Q
        return _bind_wp("__result__", stmt.value, post)

    if isinstance(stmt, Raise):
        # A caught raise runs its handler: the exceptional path and the
        # handler join exactly, and the handler's own obligations are
        # generated here, under the guard the raise sits in.
        if stmt.handler is not None:
            return _wp_seq(stmt.handler, Q, obligations, loop, post)
        # An uncaught exception exit ends the path: there is no continuation
        # state to satisfy Q in.  The obligation states that the path is not
        # proved - its formula is False - so a reachable raise is reported,
        # never accepted.  The exception's name is in the label because that
        # is what a reader has to act on.
        obligations.append(("exception path (%s)" % stmt.exception,
                            BoolVal(False)))
        return BoolVal(False)

    if isinstance(stmt, Fail):
        # The reason is part of the obligation's name: a report that says only
        # "unsupported construct" leaves the reader with no idea which
        # construct to add next, and a contract that failed to translate is
        # exactly the case where the reason is all there is.
        obligations.append(("unsupported construct: " + stmt.reason,
                            BoolVal(False)))
        return Q

    raise TypeError("unknown statement: " + repr(stmt))


def Add_of(a, b):
    from pylean.verification.semantics import Add as SAdd
    return SAdd(a, b) if isinstance(a, Sym) else a


def _check_wp(stmt: "UnrolledFor", cond: Sym, upto: int,
              ambient: Sym) -> Sym:
    """The obligation of one invariant check of an unrolled loop.

    ``cond`` is written in the names at the check, after ``upto`` copies (the
    loop variable already bound to its element).  Walking the copies before
    it substitutes those names back to the function's parameters, so the
    discharger sees the values that really reach the check.

    A ``break`` leaves the loop: a later iteration's check is never reached,
    so its postcondition here is ``True`` and the break path drops out
    instead of being blamed on that check.  The exit check *is* reached by a
    break, so there the break's postcondition is the check itself, restated
    in the names live at the break.  A ``continue`` reaches it either way,
    and is the wp of the remaining copies, restated in the names live at the
    jump.  A ``return`` leaves the function, so it is ``True`` - the
    postcondition is the main obligation's.
    """
    at_exit = upto == len(stmt.copies)
    cont = cond
    for j in range(upto - 1, -1, -1):
        next_scope = (stmt.entry_scopes[j + 1]
                      if j + 1 < len(stmt.entry_scopes)
                      else stmt.final_scope)
        inner = _Loop(cont, cond if at_exit else BoolVal(True), ambient,
                      invariant_scope=next_scope,
                      post_scope=stmt.final_scope if at_exit else None)
        cont = _wp_seq(stmt.copies[j], cont, [], inner, BoolVal(True))
    return cont


def _rename_scope(from_scope: Dict[str, Sym],
                  to_scope: Dict[str, Sym]) -> Dict[str, Sym]:
    """Substitute the names of ``from_scope`` by the ones ``to_scope`` has.

    Both bind the same source variables; a name missing from ``to_scope``
    falls back to its plain spelling, the same fallback the translator uses
    for a variable that was never assigned.
    """
    mapping: Dict[str, Sym] = {}
    for name, sym in from_scope.items():
        if isinstance(sym, Var):
            mapping[sym.name] = to_scope.get(name, Var(name))
    return mapping


def _exit_state(scope: Optional[Dict[str, Sym]], formula: Sym,
                formula_scope: Optional[Dict[str, Sym]]) -> Sym:
    """``formula`` read in the state a ``break``/``continue`` leaves.

    ``formula`` is written in ``formula_scope``'s names (the loop's final
    names for a break, the next copy's for a continue) and ``scope`` is the
    binding where the exit occurs: mapping one onto the other states the
    obligation about the values that path really has, instead of about names
    the skipped copies would have assigned.  Without either scope this is the
    plain formula, which is what a ``While``'s exits use.
    """
    if scope is None or formula_scope is None:
        return formula
    return subst(formula, _rename_scope(formula_scope, scope))


def _is_init_label(label: str) -> bool:
    """True for a loop-invariant initialization obligation's name."""
    return label.startswith("loop invariant initialization")


def _is_check_label(label: str) -> bool:
    """True for an unrolled loop's invariant-check obligation's name.

    The checks are `loop invariant (iteration N)` / `loop invariant (exit)`,
    optionally with the source line.  The prefix is what tells them apart
    from a `While`'s `loop invariant initialization`/`preservation`.
    """
    return label.startswith("loop invariant (")


def _loop_kind(kind: str, stmt: "While") -> str:
    """The obligation name, attributed to the loop that produced it.

    A report with two loops otherwise prints two identical
    `loop invariant preservation` lines and a reader cannot tell which one
    failed.  The source line is what `vc_generator` records; a hand-built
    While has no label and keeps the bare name.
    """
    if stmt.label:
        return kind + " (" + stmt.label + ")"
    return kind


def _base_name(name: str) -> str:
    """The source variable behind an SSA name: ``i!3`` -> ``i``."""
    for i in range(len(name)):
        if name[i] == "!":
            return name[0:i]
    return name


def _annotate_breaks(body: List, Q: Sym) -> List:
    """Give every ``break`` in ``body`` its postcondition in live SSA names.

    At loop entry the names a postcondition mentions are the live ones (the
    translator leaves the scope unchanged across a loop), so the walk starts
    from ``Q``'s own free variables and follows the body forward: an
    assignment ``x!2 = e`` makes ``x!2`` the live name of ``x``.  A
    ``break`` then carries ``Q`` with each base name replaced by its live
    name, which is what lets the backward wp substitute the assignments
    written before it.

    A name assigned on only one side of an ``if`` has no single live name
    after the join.  Such a break is annotated with ``false`` instead: the
    path is genuinely undecided here, and ``false`` keeps the preservation
    obligation FAILED rather than letting an unconstrained name stand in for
    the real one.
    """
    cur: Dict[str, Sym] = {}
    ambiguous = set()
    for v in free_vars(Q):
        base = _base_name(v)
        if base in cur and cur[base] != Var(v):
            ambiguous.add(base)
        cur[base] = Var(v)
    return _annotate_seq(body, cur, ambiguous, Q)


def _annotate_seq(stmts: List, cur: Dict[str, Sym], ambiguous: set,
                  Q: Sym) -> List:
    out = []
    local = dict(cur)
    amb = set(ambiguous)
    for stmt in stmts:
        if isinstance(stmt, (Assign, AugAssign)):
            base = _base_name(stmt.name)
            local[base] = Var(stmt.name)
            amb.discard(base)
            out.append(stmt)
        elif isinstance(stmt, If):
            then = _annotate_seq(stmt.then, local, amb, Q)
            orelse = _annotate_seq(stmt.orelse, local, amb, Q)
            for s in stmt.then:
                amb |= _assigned_bases(s)
            for s in stmt.orelse:
                amb |= _assigned_bases(s)
            out.append(If(stmt.cond, then, orelse))
        elif isinstance(stmt, Break):
            rename = {}
            decided = True
            for v in free_vars(Q):
                base = _base_name(v)
                if base in amb:
                    decided = False
                    break
                current = local.get(base)
                if current is not None:
                    rename[v] = current
            out.append(Break(post=subst(Q, rename) if decided
                             else BoolVal(False)))
        else:
            out.append(stmt)
    return out


def _assigned_bases(stmt) -> set:
    """Base names a statement may leave assigned, for the join above.

    A nested loop's assignments do not escape it (the translator keeps the
    enclosing scope), so ``While`` contributes nothing.
    """
    if isinstance(stmt, (Assign, AugAssign)):
        return {_base_name(stmt.name)}
    if isinstance(stmt, If):
        out = set()
        for s in stmt.then:
            out |= _assigned_bases(s)
        for s in stmt.orelse:
            out |= _assigned_bases(s)
        return out
    return set()


def _after_iteration(stmt: "While", Q: Sym):
    """``Q`` read in the state an iteration leaves behind, or ``None``.

    A loop can exit before its body ever runs (the pre-state, which the
    caller's formula already covers) or after an iteration, and in the second
    case every variable the body assigned has its final SSA name.  Stating
    the exit only over the pre-state names asks ``result == n`` of the value
    ``result`` had *before* the loop even when the last iteration set it from
    ``i``; this is the other half, with the same substitution
    ``_variant_after`` makes for the termination variant.

    The premise is the invariant and the guard of the iteration that ran, the
    equalities that define the post-body names, and the post-state guard's
    negation (the loop exits).  ``None`` when the body is not straight-line or
    leaves the guard syntactically unchanged: a branch has no single
    post-state, a ``break`` exit belongs to the preservation obligation, and
    an unchanged guard means the pre-state formula already covers that exit.
    """
    q_after = _variant_after(stmt.body, Q)
    if q_after is None:
        return None
    c_after = _variant_after(stmt.body, stmt.cond)
    qpost, facts = q_after
    cpost, _cfacts = c_after
    if cpost == stmt.cond:
        return None
    premise = And(And(stmt.invariant, stmt.cond), Not(cpost))
    for fact in facts:
        premise = And(premise, fact)
    return Implies(premise, qpost)


def _variant_after(body: List, variant: Sym):
    """The variant's value after the loop body, plus the equalities.

    Returns ``(post, facts)`` where ``post`` is ``variant`` with every
    variable renamed to the final SSA name the body gave it, and ``facts``
    are the equalities ``<final name> == <assigned value>`` that hold at the
    end of the body (straight-line assignments always execute).  Together
    they are the variant substituted through the body: ``post`` is the
    post-state value and the facts relate it to the pre-state one.

    ``None`` when the body is not straight-line -- a branch has two
    different post values, and a nested loop or an exit statement has no
    single one -- so the caller reports the obligation as unproved instead
    of guessing.
    """
    latest = {}
    facts = []
    for stmt in body:
        if isinstance(stmt, Assign):
            latest[_base_name(stmt.name)] = stmt.name
            facts.append(Eq(Var(stmt.name), stmt.value))
        elif isinstance(stmt, AugAssign):
            op_fn = {"+": Add_of, "-": lambda a, b: a - b,
                     "*": lambda a, b: a * b,
                     "//": lambda a, b: a // b,
                     "%": lambda a, b: a % b}.get(stmt.op)
            if op_fn is None:
                return None
            latest[_base_name(stmt.name)] = stmt.name
            facts.append(Eq(Var(stmt.name),
                            c(op_fn(Var(stmt.name), stmt.value))))
        else:
            return None
    rename = {}
    for name in free_vars(variant):
        final = latest.get(_base_name(name))
        if final is not None:
            rename[name] = Var(final)
    return subst(variant, rename), facts


def safety_obligations(stmts: List,
                       assumed: Optional[Sym] = None) -> List[Tuple[str, Sym]]:
    """Collect division-by-zero and index-bounds obligations.

    ``assumed`` is the function's precondition: an entry fact the calculus
    already assumes everywhere else, so a `@requires(0 <= i)` makes `a[i]`
    safe without repeating the bound at the guard. It is only the *entry*
    guard - the walk still updates it as it goes (a branch condition, a
    loop invariant, the left operand of `and`), and an assignment rebinds the
    name to a fresh SSA variable, so a fact about the old value can never be
    read as a fact about the new one.
    """
    obligations: List[Tuple[str, Sym]] = []

    def walk(stmts, guard: Sym):
        for s in stmts:
            if isinstance(s, Assign):
                _expr_safety(s.value, guard, obligations)
            elif isinstance(s, AugAssign):
                if s.op in ("//", "%"):
                    if not _is_nonzero(s.value):
                        obligations.append((
                            "division safety",
                            simplify(Implies(guard,
                                             Not(Eq(s.value, IntVal(0)))))))
                _expr_safety(s.value, guard, obligations)
            elif isinstance(s, If):
                # The condition is evaluated before either branch, and its
                # own index-bounds obligations follow the short-circuit order
                # (`_expr_safety` adds the earlier operand as the guard of
                # the later one), exactly as a loop guard's do.
                _expr_safety(s.cond, guard, obligations)
                walk(s.then, simplify(And(guard, s.cond)))
                walk(s.orelse, simplify(And(guard, Not(s.cond))))
            elif isinstance(s, While):
                # The guard itself can be partial (`i < len(a) and a[i] == 0`),
                # and Python evaluates it left to right: `_expr_safety` adds
                # the earlier operand as the guard of the later one. The
                # invariant holds at every evaluation of it (it is
                # established before the loop and preserved by the body).
                _expr_safety(s.cond, simplify(And(guard, s.invariant)),
                             obligations)
                walk(s.body, simplify(And(guard, And(s.invariant, s.cond))))
            elif isinstance(s, UnrolledFor):
                # Every copy is walked under the same guard: a `break` can
                # only stop the later ones, so checking them too is the safe
                # direction (an unreachable division is reported, never
                # missed).  The invariant checks are conditions too, so their
                # own subscripts and divisors are obligations.
                for copy in s.copies:
                    walk(copy, guard)
                for _label, cond, _upto in s.checks:
                    _expr_safety(cond, guard, obligations)
            elif isinstance(s, Noop):
                # The operands of a no-op are still evaluated, left to right,
                # so their subscripts and divisors are obligations even though
                # the statement itself changes nothing.
                for expr in s.exprs:
                    _expr_safety(expr, guard, obligations)
            elif isinstance(s, Assert):
                # `assert cond` evaluates cond on this path before it can
                # fail, so its safety obligations are the condition's, in
                # evaluation order.
                _expr_safety(s.cond, guard, obligations)
                if _is_dead_assert(s):
                    # `assert False` stops the path: nothing after it runs,
                    # so an unreachable division or subscript is no
                    # obligation.
                    return
            elif isinstance(s, Raise):
                # The arguments are evaluated before the exception leaves,
                # so they are walked; the raise then stops the path.
                for expr in s.exprs:
                    _expr_safety(expr, guard, obligations)
                return
            elif isinstance(s, Return):
                _expr_safety(s.value, guard, obligations)
                # Unreachable tail: nothing after a return in this sequence can
                # execute, so it gets no obligation either.
                return

    walk(stmts, assumed if assumed is not None else BoolVal(True))
    return obligations


def _is_nonzero(e: Sym) -> bool:
    from pylean.verification.semantics import IntVal
    return isinstance(e, IntVal) and e.value != 0


def _expr_safety(e: Sym, guard: Sym, obligations) -> None:
    if isinstance(e, (FloorDiv, Mod)):
        if not _is_nonzero(e.right):
            obligations.append((
                "division safety",
                simplify(Implies(guard, Not(Eq(e.right, IntVal(0)))))))
        _expr_safety(e.left, guard, obligations)
        _expr_safety(e.right, guard, obligations)
    elif isinstance(e, ListElem):
        obligations.append((
            "index bounds",
            simplify(Implies(guard,
                             And(Le(IntVal(0), e.index),
                                 Lt(e.index, ListLen(e.name)))))))
        _expr_safety(e.index, guard, obligations)
    elif isinstance(e, And):
        # Python's `and` is short-circuit: the right operand is evaluated
        # only when the left one is true.
        _expr_safety(e.left, guard, obligations)
        _expr_safety(e.right, simplify(And(guard, e.left)), obligations)
    elif isinstance(e, Or):
        # ... and `or` only when the left one is false.
        _expr_safety(e.left, guard, obligations)
        _expr_safety(e.right, simplify(And(guard, Not(e.left))), obligations)
    elif isinstance(e, (Add, Sub, Mul, Eq, Lt, Le)):
        _expr_safety(e.left, guard, obligations)
        _expr_safety(e.right, guard, obligations)
    elif isinstance(e, (Neg, Not)):
        _expr_safety(e.inner, guard, obligations)
    elif isinstance(e, Ite):
        _expr_safety(e.cond, guard, obligations)
        _expr_safety(e.then, guard, obligations)
        _expr_safety(e.orelse, guard, obligations)
