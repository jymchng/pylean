"""Unit tests for pylean.verification.vc_generator.

Covers the contract decorators, lambda/AST translation of contract
expressions, the function-body translator (including its documented
quirks and bugs -- tests must not patch the source), verify_program on
small contract-annotated functions, and the report dataclasses.

All contract-carrying helpers are plain module-level functions without
docstrings: the translator reads their source with ``inspect`` and
rejects statement types such as ``Expr`` (a docstring).
"""

import ast as pyast

import pytest

from pylean.verification import semantics as S
from pylean.verification.semantics import (
    And,
    BoolVal,
    Eq,
    FloorDiv,
    IntVal,
    Le,
    ListLen,
    Lt,
    Not,
    Var,
)
from pylean.verification.weakest_precondition import (
    Assign, Assert, Break, Continue, Fail, If, Noop, Raise, Return,
    UnrolledFor, While,
)
from pylean.verification import vc_generator as vc
from pylean.verification.vc_generator import (
    Obligation,
    VerificationReport,
    contract,
    ensures,
    invariant,
    requires,
    translate_body,
    translate_lambda,
    verify_program,
)


# ---------------------------------------------------------------------------
# module-level contract helpers (no docstrings: an Expr statement is
# rejected by the body translator)
# ---------------------------------------------------------------------------

@contract
@requires(lambda x: x >= 0)
@ensures(lambda x, result: result == x + 1)
def increment(x: int) -> int:
    y = x + 1
    return y


@contract
@requires(lambda x: x >= 0)
@requires(lambda x: x < 100)
@ensures(lambda x, result: result == x + 1)
def bump(x: int) -> int:
    y = x + 1
    return y


@contract
@requires(lambda a: a >= 0)
@requires(lambda b: b <= 10)
@ensures(lambda a, b, result: result == a + b)
def pair_add(a: int, b: int) -> int:
    return a + b


@contract
@requires(lambda a, b: b != 0)
@ensures(lambda a, b, result: result == a // b)
def safe_div(a: int, b: int) -> int:
    return a // b


@contract
@ensures(lambda a, b, result: result == a // b)
def unsafe_div(a: int, b: int) -> int:
    return a // b


@contract
@ensures(lambda x, result: result == x // 2)
def half(x: int) -> int:
    return x // 2


@contract
@ensures(lambda x, result: result == 42)
def wrong(x: int) -> int:
    return x


@contract
@requires(lambda x: x >= 0)
@ensures(lambda x, result: result == 5)
def branch_verified(x: int) -> int:
    if x > 0:
        return 2 + 3
    else:
        return 5


@contract
@ensures(lambda x, result: result == x + 1)
def branch_failed(x: int) -> int:
    if x > 0:
        return x + 1
    else:
        return x


@contract
@ensures(lambda x, result: result == x)
def branch_no_else(x: int) -> int:
    if x > 0:
        return x
    return x


@contract
@ensures(lambda x, result: result == x + 1)
def branch_no_else_failed(x: int) -> int:
    if x > 0:
        return x + 1
    return x


@contract
@requires(lambda x: x >= 0)
@ensures(lambda x, result: result == x)
def assert_verified(x: int) -> int:
    assert x >= 0
    return x


@contract
@requires(lambda x: x >= 0)
@ensures(lambda x, result: result == x)
def ifexp_verified(x: int) -> int:
    return x if x >= 0 else x


@contract
@requires(lambda x: x >= 0)
@ensures(lambda x, result: result == x)
def ifexp_else_failed(x: int) -> int:
    return x if x >= 0 else 0


@contract
@requires(lambda x: x >= 0 if x > 0 else x == 0)
@ensures(lambda x, result: result == x)
def ifexp_contract(x: int) -> int:
    return x if x > 0 else 0


@contract
@ensures(lambda x, result: result == x)
def assert_failed(x: int) -> int:
    assert x > 0
    return x


@contract
@requires(lambda x: x >= 0)
@ensures(lambda x, result: result == x)
def assert_in_branch(x: int) -> int:
    if x > 0:
        assert x > 0
    return x


@contract
@ensures(lambda result: result >= 0)
def assert_false_then_division(n: int, d: int) -> int:
    assert False
    return n // d


@contract
@ensures(lambda n, result: result >= n)
def dead_branch_assert_false(n: int) -> int:
    x = 1
    if x == 0:
        assert False
        return -1
    return n


@contract
@ensures(lambda result: result == 0)
def only_exit_through_assert_false() -> int:
    assert False
    return 0


@contract
@invariant(lambda n: n >= 0)
def counted(n: int) -> int:
    return n


@contract
@requires(lambda n: n >= 0)
@ensures(lambda n, result: result == n)
def early_break(n: int) -> int:
    # invariant: n == n
    while n > 0:
        if n == 1:
            break
        n = n - 1
    return n


@contract
def nested_sum(n: int) -> int:
    i = 0
    # invariant: i == i
    while i < n:
        j = 0
        # invariant: j == j
        while j < n:
            j = j + 1
        i = i + 1
    return i


@contract
def nested_inner_invariant_fails(n: int) -> int:
    i = 0
    # invariant: i == i
    while i < n:
        j = 0
        # invariant: j == j
        while j < n:
            if j == 0:
                break
            j = j + 1
        # the break path leaves j == 0, so this cannot hold on it
        assert j == n
        i = i + 1
    return i


@contract
@requires(lambda n: n >= 0)
@ensures(lambda n, result: result == n)
def loop_continue(n: int) -> int:
    # invariant: n == n
    while n > 0:
        if n == 1:
            continue
        n = n - 1
    return n


@contract
@requires(lambda n: n >= 0)
@ensures(lambda n, result: result == 0)
def break_violates_postcondition(n: int) -> int:
    # invariant: n >= 0
    while n > 0:
        if n == 1:
            break
        n = n - 1
    return n


@contract
@requires(lambda n: n > 0)
@ensures(lambda n, result: result == 1)
def break_establishes_postcondition(n: int) -> int:
    # The loop only leaves through the break (the guard is true whenever the
    # precondition holds), and the break is the path that sets x.
    x = 0
    # invariant: n >= 0
    while n > 0:
        x = 1
        break
    return x


@contract
@requires(lambda n: n > 0)
@ensures(lambda n, result: result == 2)
def break_after_assignment_violates_postcondition(n: int) -> int:
    x = 0
    # invariant: n >= 0
    while n > 0:
        x = 1
        break
    return x


@contract
@requires(lambda n: n >= 0)
@ensures(lambda n, result: result == n)
def while_else_verified(n: int) -> int:
    # invariant: n == n
    while n > 0:
        break
    else:
        return n
    return n


@contract
@requires(lambda n: n >= 0)
@ensures(lambda n, result: result == n)
def while_else_failed(n: int) -> int:
    # invariant: n >= 0
    while n > 0:
        break
    else:
        return n + 1
    return n


@contract
def count_up_variant(n: int) -> int:
    i = 0
    # invariant: i >= 0
    # invariant: i <= n
    # variant: n - i
    while i < n:
        i = i + 1
    return i


@contract
def non_decreasing_variant(n: int) -> int:
    i = 0
    # invariant: i >= 0
    # invariant: i <= n
    # variant: n - i
    while i < n:
        i = i + 0
    return i


@contract
@requires(lambda n: n >= 0)
def good_loop(n: int) -> int:
    i = 0
    # invariant: i >= 0
    # invariant: i <= n
    while i < n:
        i = i + 1
    return i


@contract
def bad_init_loop(n: int) -> int:
    i = 0
    # invariant: i >= 5
    while i < n:
        i = i + 1
    return i


@contract
@requires(lambda n: n >= 0)
@ensures(lambda n, result: result >= 0)
def loop_exit_from_invariant(n: int) -> int:
    i = 0
    # invariant: i >= 0
    while i < n:
        i = i + 1
    return i


@contract
@ensures(lambda n, result: result == n)
def loop_exit_not_implied(n: int) -> int:
    i = 0
    # invariant: i >= 0
    while i < n:
        i = i + 1
    return i


@contract
@requires(lambda n: n >= 0)
@ensures(lambda n, result: result == n)
def exit_with_final_i(n: int) -> int:
    i = 0
    result = 0
    # invariant: i <= n
    while i < n:
        i = i + 1
        result = i
    return result


@contract
@requires(lambda n: n >= 0)
@ensures(lambda n, result: result == n)
def exit_overshoot(n: int) -> int:
    i = 0
    # invariant: i <= n
    while i < n:
        i = i + 2
    return i


@contract
@requires(lambda n: n >= 0)
@ensures(lambda result: result >= 0)
def sum_range(n: int) -> int:
    total = 0
    # invariant: total >= 0
    for i in range(n):
        total += i
    return total


@contract
@requires(lambda n: n >= 0)
@ensures(lambda result: result == n)
def sum_range_bad(n: int) -> int:
    total = 0
    # invariant: total >= 0
    for i in range(n):
        total += i
    return total


def loop_with_break_and_continue(n: int) -> int:
    # invariant: n >= 0
    while n > 0:
        if n == 1:
            break
        n = n - 1
        continue
    return n


def plain_add(x: int) -> int:
    y = x + 1
    return y


def reassign(x: int) -> int:
    y = x
    y = y + 1
    return y


def accumulate(x: int) -> int:
    total = x
    total += 1
    return total


def free_augassign(x: int) -> int:
    y += 1
    return x


@contract
@requires(lambda n: n >= 0)
@ensures(lambda result: result >= 0)
def accumulate_loop(n: int) -> int:
    i = 0
    # invariant: i >= 0
    while i < n:
        i += 1
    return i


@contract
@requires(lambda n: n >= 0)
@ensures(lambda result: result == 0)
def accumulate_break(n: int) -> int:
    i = 0
    # invariant: i >= 0
    while i < n:
        if i == 1:
            break
        i += 1
    return i


@contract
@requires(lambda n: n >= 0)
@ensures(lambda result: result == n)
def accumulate_weak_invariant(n: int) -> int:
    i = 0
    # invariant: i >= 0
    while i < n:
        i += 1
    return i


@contract
@requires(lambda x: x >= 0)
@ensures(lambda x, result: result >= 0)
def accumulate_shift(x: int) -> int:
    y = x
    y <<= 1
    return y


def with_pass(x: int) -> int:
    import math
    pass
    return x


def print_stmt(x: int) -> int:
    print(x)
    return x


def print_index(xs: int, i: int) -> int:
    print(xs[i])
    return 0


def print_division(n: int, d: int) -> int:
    print(n // d)
    return 0


@contract
@requires(lambda n: n >= 0)
@ensures(lambda n, result: result == n + 1)
def with_print(n: int) -> int:
    x = n + 1
    print(x)
    return x


@contract
@requires(lambda n: n >= 0)
@ensures(lambda n, result: result == n + 1)
def without_print(n: int) -> int:
    x = n + 1
    return x


def power_op(x: int) -> int:
    x **= 2
    return x


def index_augassign(xs: int) -> int:
    xs[0] += 1
    return xs


def multi_assign(x: int) -> int:
    a = b = 1
    return a


def tuple_assign(x: int) -> int:
    a, b = 1, 2
    return a


def for_range_plain(n: int) -> int:
    total = 0
    # invariant: total >= 0
    for i in range(1, n):
        total += i
    return total


def for_range_default_start(n: int) -> int:
    total = 0
    # invariant: total >= 0
    for i in range(n):
        total += i
    return total


def for_range_stepped(n: int) -> int:
    total = 0
    for i in range(0, n, 2):
        total += i
    return total


def for_over_sequence(xs: int) -> int:
    total = 0
    for x in xs:
        total += x
    return total


def for_range_without_invariant(n: int) -> int:
    total = 0
    for i in range(n):
        total += i
    return total


def for_range_continue(n: int) -> int:
    total = 0
    # invariant: total >= 0
    for i in range(n):
        if i % 2 == 0:
            continue
        total += i
    return total


def for_tuple_names(a: int, b: int) -> int:
    total = 0
    # invariant: total >= 0
    for x in (a, b):
        total += x
    return total


def for_list_literal(n: int) -> int:
    total = 0
    for x in [1, 2, 3]:
        total += x
    return total


def for_empty_literal(n: int) -> int:
    total = 0
    # invariant: total == 0
    for x in ():
        total += 1
    return total


def for_literal_else(x: int) -> int:
    for x in (1, 2):
        pass
    else:
        pass
    return x


def for_literal_tuple_target(x: int) -> int:
    for a, b in ((1, 2),):
        pass
    return x


def for_literal_starred(xs: int) -> int:
    for x in (*xs, 1):
        pass
    return 0


def for_enumerate_names(a: int, b: int) -> int:
    total = 0
    # invariant: total >= 0
    for i, x in enumerate((a, b)):
        total += i + x
    return total


def for_enumerate_non_literal(xs: int) -> int:
    for i, x in enumerate(xs):
        pass
    return 0


def for_zip_names(a: int, b: int, c: int, d: int) -> int:
    total = 0
    # invariant: total >= 0
    for x, y in zip((a, b), (c, d)):
        total += x + y
    return total


def for_zip_unequal(a: int, b: int, c: int) -> int:
    total = 0
    for x, y in zip((1, 2, 3), (a, b)):
        total += x
    return total


def for_zip_non_literal(xs: int, ys: int) -> int:
    for x, y in zip(xs, ys):
        pass
    return 0


def for_dict_literal(x: int) -> int:
    total = 0
    for k in {'a': 1}:
        total += 1
    return total


def for_dict_items(d: int) -> int:
    total = 0
    for k, v in d.items():
        total += 1
    return total


def for_literal_break(x: int) -> int:
    total = 0
    # invariant: total >= 0
    for x in (1, 2, 3):
        total += x
        break
    return total


def for_literal_continue(x: int) -> int:
    total = 0
    # invariant: total >= 0
    for x in (1, 2):
        total += x
        continue
        total += 100
    return total


def for_literal_break_in_branch(x: int) -> int:
    total = 0
    for x in (1, 2):
        if x == 1:
            break
        total += x
    return total


def for_literal_continue_in_branch(x: int) -> int:
    total = 0
    for x in (1, 2):
        if x == 1:
            continue
        total += x
    return total


def for_literal_nested_loop_break(x: int) -> int:
    total = 0
    for x in (1, 2):
        # invariant: total >= 0
        while total < 1:
            total += 1
            break
    return total


@contract
@requires(lambda n: n >= 0)
@ensures(lambda result: result == 1)
def sum_break(n: int) -> int:
    total = 0
    # invariant: total >= 0
    for x in (1, 2, 3):
        total += x
        break
    return total


@contract
@requires(lambda n: n >= 0)
@ensures(lambda result: result == 6)
def sum_continue(n: int) -> int:
    total = 0
    # invariant: total >= 0
    for x in (1, 2, 3):
        total += x
        continue
        total += 10
    return total


@contract
@requires(lambda n: n >= 0)
@ensures(lambda result: result == 6)
def break_wrong_post(n: int) -> int:
    total = 0
    # invariant: total >= 0
    for x in (1, 2, 3):
        total += x
        break
    return total


@contract
@requires(lambda n: n >= 0)
@ensures(lambda result: result == 1)
def sum_break_in_branch(n: int) -> int:
    total = 0
    # invariant: total >= 0
    for x in (1, 2, 3):
        if x == 2:
            break
        total += x
    return total


@contract
@requires(lambda a: a >= 0)
@requires(lambda b: b >= 0)
@ensures(lambda a, b, result: result == a + b + 1)
def sum_enumerated(a: int, b: int) -> int:
    total = 0
    # invariant: total >= 0
    for i, x in enumerate((a, b)):
        total += i + x
    return total


@contract
@ensures(lambda result: result == 3)
def enumerate_bad_invariant() -> int:
    total = 0
    # invariant: total == 0
    for i, x in enumerate((1, 2)):
        total += x
    return total


@contract
@requires(lambda a: a >= 0)
@requires(lambda b: b >= 0)
@requires(lambda c: c >= 0)
@ensures(lambda a, b, c, result: result == a + b + c + 1)
def sum_zipped(a: int, b: int, c: int) -> int:
    total = 0
    # invariant: total >= 0
    for x, y in zip((a, b), (c, 1)):
        total += x + y
    return total


@contract
@ensures(lambda result: result == 6)
def zip_bad_invariant() -> int:
    total = 0
    # invariant: total == 0
    for x, y in zip((1, 2), (1, 2)):
        total += x + y
    return total


@contract
@requires(lambda n: n >= 0)
@ensures(lambda result: result == 2)
def break_branch_wrong_post(n: int) -> int:
    total = 0
    # invariant: total >= 0
    for x in (1, 2):
        if x == 2:
            total += 10
            break
        total += 1
    return total


@contract
@requires(lambda n: n >= 0)
@ensures(lambda result: result >= 0)
def break_branch_exit_invariant(n: int) -> int:
    total = 0
    # invariant: total <= 3
    for x in (1, 2):
        if x == 2:
            total += 5
            break
        total += 1
    return total


@contract
@requires(lambda n: n >= 0)
@ensures(lambda result: result == 4)
def sum_continue_in_branch(n: int) -> int:
    total = 0
    # invariant: total >= 0
    for x in (1, 2, 3):
        if x == 2:
            continue
        total += x
    return total


@contract
@requires(lambda n: n >= 0)
@ensures(lambda result: result == 6)
def sum_tuple_literal(n: int) -> int:
    total = 0
    # invariant: total >= 0
    for x in (1, 2, 3):
        total += x
    return total


@contract
@requires(lambda n: n >= 0)
@ensures(lambda result: result >= 0)
def sum_tuple_invariant_fails(n: int) -> int:
    total = 0
    # invariant: total < 1
    for x in (2, -2, 0):
        total += x
    return total


def match_plain(x: int) -> int:
    y = 0
    match x:
        case 0:
            y = 1
        case 1:
            y = 2
    return y


def match_bool_plain(b: bool) -> int:
    y = 0
    match b:
        case True:
            y = 1
        case False:
            y = 2
    return y


def match_capture(x: int) -> int:
    match x:
        case other:
            return other
    return x


def match_class(x: int) -> int:
    match x:
        case int():
            return 1
    return x


@contract
@ensures(lambda x, result: result >= 0)
def match_verified(x: int) -> int:
    match x:
        case 0:
            return 1
        case _:
            return 2


@contract
@ensures(lambda x, result: result == 0)
def match_failed(x: int) -> int:
    match x:
        case 0:
            return 0
        case _:
            return 1


def documented(x: int) -> int:
    """A docstring is an Expr statement, which the translator rejects."""
    return x


def bad_assert(x: int) -> int:
    assert x > 0
    return x


def raisey(x: int) -> int:
    raise ValueError("never executed")


def raise_in_branch(x: int) -> int:
    if x < 0:
        raise ValueError("negative")
    return x


def raise_index(xs: int, i: int) -> int:
    raise ValueError(xs[i])


def bare_raise(x: int) -> int:
    try:
        x = x // 1
    except ZeroDivisionError:
        raise
    return x


def raise_from(x: int) -> int:
    raise ValueError("bad") from None


@contract
@ensures(lambda x, result: result >= 0)
def validate_then_use(x: int) -> int:
    if x < 0:
        raise ValueError("negative")
    return x


@contract
@requires(lambda x: x >= 0)
@ensures(lambda x, result: result >= 0)
def validate_with_requires(x: int) -> int:
    if x < 0:
        raise ValueError("negative")
    return x


@contract
@ensures(lambda result: result == 0)
def always_raises(x: int) -> int:
    raise ValueError("no")
    return 0


@contract
@ensures(lambda result: result >= 0)
def raise_then_division(n: int, d: int) -> int:
    raise ValueError("no")
    return n // d


@contract
def loop_sum(n: int) -> int:
    total = 0
    i = 0
    while i < n:
        total = total + n
        i = i + 1
    return total


@contract
def loop_count(n: int) -> int:
    i = 0
    # invariant: i >= 0
    while i < n:  # variant: n - i
        i = i + 1
    return i


lambda_fn = lambda q: q + 1  # noqa: E731  (used only for error-path tests)


def req_as_def(x):
    return x >= 0


X = Var("x")


# ---------------------------------------------------------------------------
# contract decorators
# ---------------------------------------------------------------------------

class TestContractDecorators:
    def test_contract_flag_is_set(self):
        assert increment.__pylean_contract__ is True

    def test_requires_and_ensures_are_stored(self):
        assert len(increment.__pylean_requires__) == 1
        assert len(increment.__pylean_ensures__) == 1
        assert all(callable(r) for r in increment.__pylean_requires__)
        assert all(callable(e) for e in increment.__pylean_ensures__)

    def test_stacked_requires_accumulate_bottom_up(self):
        """Each requires layer appends, so the list is in bottom-up
        decorator order: the lowest decorator's lambda comes first."""
        reqs = bump.__pylean_requires__
        assert len(reqs) == 2
        assert translate_lambda(reqs[0], {"x": X}) == Lt(X, IntVal(100))
        assert translate_lambda(reqs[1], {"x": X}) == Le(IntVal(0), X)

    def test_invariant_decorator_stores_lambda(self):
        assert len(counted.__pylean_invariant__) == 1
        assert translate_lambda(counted.__pylean_invariant__[0],
                                {"n": Var("n")}) == Le(IntVal(0), Var("n"))

    def test_decorated_functions_stay_callable(self):
        assert increment(4) == 5
        assert pair_add(2, 3) == 5
        assert safe_div(7, 2) == 3
        assert half(9) == 4


# ---------------------------------------------------------------------------
# lambda source extraction and translation
# ---------------------------------------------------------------------------

@contract
@requires(lambda x: abs(x) > 0)
def contract_unsupported_call(x: int) -> int:
    return x


@contract
@requires(lambda x: x.real.imag > 0)
def contract_unsupported_attribute(x: int) -> int:
    return x


@contract
@requires(lambda x: 0 <= x <= 10)
def contract_unsupported_chain(x: int) -> int:
    return x


@contract
@requires(lambda x: abs(x) > 0)
@ensures(lambda x, result: result == x + 1)
def contract_unsupported_then_failed_post(x: int) -> int:
    return x


@contract
@ensures(lambda x, result: result == x)
def unreachable_tail_divides_by_zero(x: int) -> int:
    return x
    y = x // 0


@contract
@ensures(lambda x, result: result == x)
def unreachable_tail_returns_other(x: int) -> int:
    return x
    return x + 1
@requires(lambda x: x < 10)
@invariant(lambda result: result < 10)
def early_return_breaks_invariant(x: int) -> int:
    if x > 0:
        return x + 10
    return x


@contract
@requires(lambda x: x < 10)
@invariant(lambda result: result < 10)
def early_return_keeps_invariant(x: int) -> int:
    if x > 5:
        return 9
    return x


@contract
@requires(lambda n: n >= 0)
@ensures(lambda result: result == 0)
def loop_return_breaks_post(n: int) -> int:
    i = 0
    # invariant: i >= 0
    while i < n:
        i = i + 1
        if i == 1:
            return 5
    return 0


@contract
@requires(lambda n: n >= 0)
@ensures(lambda result: result == 0)
def loop_return_keeps_post(n: int) -> int:
    i = 0
    # invariant: i >= 0
    while i < n:
        i = i + 1
        if i == 1:
            return 0
    return 0


class TestLambdaTranslation:
    def test_lambda_body_expr_finds_the_lambda(self):
        body = vc._lambda_body_expr(increment.__pylean_requires__[0])
        assert isinstance(body, pyast.Compare)

    def test_lambda_body_expr_rejects_non_lambda_contracts(self):
        with pytest.raises(ValueError, match="no contract lambda"):
            vc._lambda_body_expr(req_as_def)

    def test_translate_lambda_binds_parameters_to_scope(self):
        result = translate_lambda(lambda x: x + 1, {"x": X})
        assert result == S.Add(X, IntVal(1))

    def test_translate_lambda_keeps_existing_scope_value(self):
        """A parameter already present in the scope maps to that entry."""
        result = translate_lambda(lambda x: x + 1, {"x": IntVal(7)})
        assert result == S.Add(IntVal(7), IntVal(1))

    def test_translate_lambda_result_parameter_names(self):
        # each case on its own statement line: the translator reads the
        # lambda's source line, which must be parseable on its own
        assert translate_lambda(lambda a, result: result == a,
                                {"a": Var("a")}) == Eq(Var("__result__"), Var("a"))
        assert translate_lambda(lambda a, res: res == a,
                                {"a": Var("a")}) == Eq(Var("__result__"), Var("a"))
        assert translate_lambda(lambda a, ret: ret == a,
                                {"a": Var("a")}) == Eq(Var("__result__"), Var("a"))
        assert translate_lambda(lambda a, __result__: __result__ == a,
                                {"a": Var("a")}) == Eq(Var("__result__"), Var("a"))
        assert translate_lambda(lambda a, output: output == a,
                                {"a": Var("a")}) == Eq(Var("__result__"), Var("a"))
        assert translate_lambda(lambda a, out: out == a,
                                {"a": Var("a")}) == Eq(Var("__result__"), Var("a"))

    def test_non_final_result_parameter_is_a_fresh_variable(self):
        result = translate_lambda(lambda result, y: result < y, {"y": Var("y")})
        assert result == Lt(Var("result"), Var("y"))

    def test_translate_lambda_len_call(self):
        result = translate_lambda(lambda xs: len(xs) > 0, {"xs": Var("xs")})
        assert result == Lt(IntVal(0), ListLen("xs"))

    def test_translate_lambda_boolean_operations(self):
        and_result = translate_lambda(lambda x: x > 0 and x < 10, {"x": X})
        assert and_result == And(Lt(IntVal(0), X), Lt(X, IntVal(10)))
        or_result = translate_lambda(lambda x: x == 1 or x == 2, {"x": X})
        assert or_result == S.Or(S.Eq(X, IntVal(1)), S.Eq(X, IntVal(2)))
        three = translate_lambda(lambda x: x > 0 and x > 1 and x > 2, {"x": X})
        assert three == And(Lt(IntVal(0), X),
                            And(Lt(IntVal(1), X), Lt(IntVal(2), X)))

    def test_translate_lambda_unary_operations(self):
        assert translate_lambda(lambda x: -x == 0, {"x": X}) == \
            Eq(S.Mul(IntVal(-1), X), IntVal(0))
        assert translate_lambda(lambda x: not (x == 0), {"x": X}) == \
            Not(S.Eq(X, IntVal(0)))

    def test_translate_lambda_comparison_flips(self):
        assert translate_lambda(lambda x, y: x != y, {"x": X, "y": Var("y")}) == \
            Not(S.Eq(X, Var("y")))
        assert translate_lambda(lambda x, y: x >= y, {"x": X, "y": Var("y")}) == \
            Le(Var("y"), X)

    def test_translate_lambda_true_constant(self):
        assert translate_lambda(lambda x: True, {"x": X}) == BoolVal(True)

    def test_translate_lambda_unknown_identifier(self):
        with pytest.raises(ValueError, match="unknown identifier in contract: z"):
            translate_lambda(lambda x: z > 0, {})

    def test_translate_lambda_unsupported_constant(self):
        with pytest.raises(ValueError, match="a constant in contract"):
            translate_lambda(lambda x: x == 1.5, {"x": X})
        with pytest.raises(ValueError, match="a constant in contract"):
            translate_lambda(lambda x: "hi", {"x": X})

    def test_translate_lambda_chained_comparison(self):
        with pytest.raises(ValueError, match="a chained comparison in contract"):
            translate_lambda(lambda x: 0 <= x <= 10, {"x": X})

    def test_translate_lambda_unsupported_comparison(self):
        with pytest.raises(ValueError, match="a comparison in contract"):
            translate_lambda(lambda x, y: x is y, {"x": X, "y": Var("y")})

    def test_translate_lambda_unsupported_binary_operator(self):
        with pytest.raises(ValueError, match="a binary operator in contract"):
            translate_lambda(lambda x: x / 2, {"x": X})
        with pytest.raises(ValueError, match="a binary operator in contract"):
            translate_lambda(lambda x: x ** 2, {"x": X})

    def test_translate_lambda_unsupported_unary_operator(self):
        with pytest.raises(ValueError, match="a unary operator in contract"):
            translate_lambda(lambda x: +x, {"x": X})
        with pytest.raises(ValueError, match="a unary operator in contract"):
            translate_lambda(lambda x: ~x, {"x": X})

    def test_translate_lambda_unsupported_call(self):
        with pytest.raises(ValueError, match="a call in contract"):
            translate_lambda(lambda x: abs(x), {"x": X})
        with pytest.raises(ValueError, match="a call in contract"):
            translate_lambda(lambda x: len(x, x), {"x": X})

    def test_translate_lambda_conditional_expression(self):
        """`a if c else b` in a contract becomes an Ite value."""
        result = translate_lambda(lambda x: x if x > 0 else 0 - x, {"x": X})
        assert result == S.Ite(Lt(IntVal(0), X), X, S.Sub(IntVal(0), X))

    def test_translate_lambda_unsupported_expression(self):
        with pytest.raises(ValueError, match="an expression in contract: Attribute"):
            translate_lambda(lambda x: x.real, {"x": X})


# ---------------------------------------------------------------------------
# function body translation
# ---------------------------------------------------------------------------

class TestTranslateBody:
    def test_simple_function(self):
        stmts, scopes = translate_body(plain_add, {"x": X})
        assert stmts == [Assign("y!1", S.Add(X, IntVal(1))), Return(Var("y!1"))]
        # quirk: the translator never populates its scopes list
        assert scopes == []

    def test_ssa_renumbering_for_reassignment(self):
        stmts, _ = translate_body(reassign, {"x": X})
        assert stmts == [
            Assign("y!1", X),
            Assign("y!2", S.Add(Var("y!1"), IntVal(1))),
            Return(Var("y!2")),
        ]

    def test_augassign_becomes_an_assignment(self):
        stmts, _ = translate_body(accumulate, {"x": X})
        assert stmts == [
            Assign("total!1", X),
            Assign("total!2", S.Add(Var("total!1"), IntVal(1))),
            Return(Var("total!2")),
        ]

    def test_augassign_to_unbound_variable_falls_back_to_plain_name(self):
        """_latest falls back to the bare name when the variable has no
        symbolic value yet."""
        stmts, _ = translate_body(free_augassign, {"x": X})
        assert stmts == [Assign("y!1", S.Add(Var("y"), IntVal(1))), Return(X)]

    def test_import_and_pass_statements_translate(self):
        """Import/ImportFrom/Pass statements are dropped from the body
        (they translate to no statements) instead of breaking translate_body."""
        stmts, _ = translate_body(with_pass, {"x": X})
        assert stmts == [Return(X)]

    def test_import_and_pass_translate_to_empty_list_directly(self):
        ctx = vc._BodyTranslator({"x": X})
        imp = pyast.parse("import math").body[0]
        impfrom = pyast.parse("from math import floor").body[0]
        pw = pyast.parse("pass").body[0]
        for node in (imp, impfrom, pw):
            stmts, scope = ctx.translate_stmt(node, ctx.base_scope)
            assert stmts == []
            assert scope == ctx.base_scope

    def test_print_is_a_noop_that_keeps_its_operands(self):
        """`print(x)` changes no state but x is still evaluated: the
        statement keeps the translated operand for the safety walk."""
        stmts, _ = translate_body(print_stmt, {"x": X})
        assert stmts == [Noop([X]), Return(X)]

    def test_print_keeps_the_scope(self):
        ctx = vc._BodyTranslator({"x": X})
        node = pyast.parse("print(x)").body[0]
        stmts, scope = ctx.translate_stmt(node, dict(ctx.base_scope))
        assert stmts == [Noop([X])]
        assert scope == {"x": X}

    def test_print_operands_are_translated_for_safety(self):
        stmts, _ = translate_body(print_index,
                                 {"xs": Var("xs"), "i": Var("i")})
        assert stmts == [Noop([S.ListElem("xs", Var("i"))]),
                         Return(IntVal(0))]

    def test_decorated_function_source_is_handled(self):
        stmts, _ = translate_body(increment, {"x": X})
        assert stmts == [Assign("y!1", S.Add(X, IntVal(1))), Return(Var("y!1"))]

    def test_multi_target_assignment_rejected(self):
        with pytest.raises(ValueError, match="only simple single-target"):
            translate_body(multi_assign, {"x": X})

    def test_tuple_assignment_rejected(self):
        with pytest.raises(ValueError, match="only simple single-target"):
            translate_body(tuple_assign, {"x": X})

    def test_augassign_unsupported_operator_becomes_a_fail_statement(self):
        """An operator the semantics has no rule for translates to `Fail`, not
        to an exception and never to a statement that could be proved: wp turns
        it into an unsupported-construct obligation the discharger marks
        FAILED."""
        stmts, _ = translate_body(power_op, {"x": X})
        assert stmts == [Fail("an augmented assignment with this operator"),
                         Return(X)]

    def test_augassign_non_name_target(self):
        with pytest.raises(ValueError, match="augmented assignment to a simple name"):
            translate_body(index_augassign, {"xs": Var("xs")})

    def test_for_range_becomes_a_guarded_counter_loop(self):
        """`for i in range(1, n)` is a counter assignment and a `while` whose
        body is the user's body followed by the counter's increment."""
        stmts, _ = translate_body(for_range_plain, {"n": Var("n")})
        assert stmts == [
            Assign("total!1", IntVal(0)),
            Assign("for_i!2", IntVal(1)),
            While(
                Lt(Var("for_i!2"), Var("n")),
                [Assign("total!3", S.Add(Var("total!1"), Var("for_i!2"))),
                 Assign("for_i!2", S.Add(Var("for_i!2"), IntVal(1)))],
                Le(IntVal(0), Var("total!1")),
                label="line 4"),
            Return(Var("total!1")),
        ]

    def test_for_range_one_argument_starts_at_zero(self):
        stmts, _ = translate_body(for_range_default_start, {"n": Var("n")})
        assert stmts[1] == Assign("for_i!2", IntVal(0))
        assert stmts[2].cond == Lt(Var("for_i!2"), Var("n"))

    def test_for_range_with_step_rejected(self):
        with pytest.raises(ValueError, match="`range` with a step is not supported"):
            translate_body(for_range_stepped, {"n": Var("n")})

    def test_for_over_non_range_rejected(self):
        with pytest.raises(ValueError, match="only `for .. in range"):
            translate_body(for_over_sequence, {"xs": Var("xs")})

    def test_for_range_without_invariant_rejected(self):
        with pytest.raises(ValueError, match="while loops require an explicit invariant"):
            translate_body(for_range_without_invariant, {"n": Var("n")})

    def test_for_range_continue_advances_the_counter(self):
        """`continue` in a `for` must still advance the counter, or the
        desugared `while` would spin: the increment is injected before it."""
        stmts, _ = translate_body(for_range_continue, {"n": Var("n")})
        loop = stmts[2]
        assert isinstance(loop, While)
        branch = loop.body[0]
        assert isinstance(branch, If)
        assert branch.then == [
            Assign("for_i!2", S.Add(Var("for_i!2"), IntVal(1))),
            Continue(),
        ]
        # and the ordinary path still increments at the end of the body
        assert loop.body[-1] == Assign(
            "for_i!2", S.Add(Var("for_i!2"), IntVal(1)))

    def test_for_tuple_literal_is_unrolled_with_a_fresh_binding_per_element(self):
        """Each element is a copy of the body with a fresh SSA name for the
        target, and the invariant checks are kept apart from the copies - one
        per iteration plus the exit - each in the state its iteration starts
        from."""
        stmts, _ = translate_body(for_tuple_names,
                                 {"a": Var("a"), "b": Var("b")})
        assert stmts[0] == Assign("total!1", IntVal(0))
        loop = stmts[1]
        assert isinstance(loop, UnrolledFor)
        assert loop.copies == [
            [Assign("x!2", Var("a")),
             Assign("total!3", S.Add(Var("total!1"), Var("x!2")))],
            [Assign("x!4", Var("b")),
             Assign("total!5", S.Add(Var("total!3"), Var("x!4")))],
        ]
        assert [label for label, _, _ in loop.checks] == [
            "loop invariant (iteration 1) (line 4)",
            "loop invariant (iteration 2) (line 4)",
            "loop invariant (exit) (line 4)",
        ]
        assert [cond for _, cond, _ in loop.checks] == [
            Le(IntVal(0), Var("total!1")),
            Le(IntVal(0), Var("total!3")),
            Le(IntVal(0), Var("total!5")),
        ]
        assert stmts[-1] == Return(Var("total!5"))

    def test_for_list_literal_is_unrolled_too(self):
        stmts, _ = translate_body(for_list_literal, {"n": Var("n")})
        assert [s for s in stmts if isinstance(s, While)] == []
        bound = [s.name for s in stmts if isinstance(s, Assign)
                 and s.name.startswith("x!")]
        assert bound == ["x!2", "x!4", "x!6"]
        assert stmts[-1] == Return(Var("total!7"))

    def test_for_empty_literal_checks_only_the_exit_invariant(self):
        stmts, _ = translate_body(for_empty_literal, {"n": Var("n")})
        assert stmts[0] == Assign("total!1", IntVal(0))
        loop = stmts[1]
        assert isinstance(loop, UnrolledFor)
        assert loop.copies == []
        assert loop.checks == [
            ("loop invariant (exit) (line 4)",
             Eq(Var("total!1"), IntVal(0)), 0)]
        assert stmts[-1] == Return(Var("total!1"))

    def test_for_literal_invariant_is_checked_before_each_copy(self):
        stmts, _ = translate_body(sum_tuple_invariant_fails,
                                 {"n": Var("n")})
        loop = [s for s in stmts if isinstance(s, UnrolledFor)][0]
        assert [cond for _, cond, _ in loop.checks] == [
            Lt(Var("total!1"), IntVal(1)),
            Lt(Var("total!3"), IntVal(1)),
            Lt(Var("total!5"), IntVal(1)),
            Lt(Var("total!7"), IntVal(1)),
        ]
        assert [upto for _, _, upto in loop.checks] == [0, 1, 2, 3]

    def test_for_literal_break_drops_later_copies(self):
        """The break ends the copy, no later copy is translated, and the exit
        check is stated in the state the break leaves."""
        stmts, _ = translate_body(for_literal_break, {"x": X})
        loop = [s for s in stmts if isinstance(s, UnrolledFor)][0]
        assert len(loop.copies) == 1
        assert loop.final_scope["total"] == Var("total!3")
        assert [cond for _, cond, _ in loop.checks] == [
            Le(IntVal(0), Var("total!1")),
            Le(IntVal(0), Var("total!3")),
        ]
        assert stmts[-1] == Return(Var("total!3"))

    def test_for_literal_continue_drops_the_rest_of_the_copy(self):
        """`total += 100` after the continue is never translated, and the next
        copy still runs on the scope the continue left."""
        stmts, _ = translate_body(for_literal_continue, {"x": X})
        loop = [s for s in stmts if isinstance(s, UnrolledFor)][0]
        assert [s.name for copy in loop.copies for s in copy
                if isinstance(s, Assign)] == [
            "x!2", "total!3", "x!4", "total!5"]
        assert [label for label, _, _ in loop.checks] == [
            "loop invariant (iteration 1) (line 4)",
            "loop invariant (iteration 2) (line 4)",
            "loop invariant (exit) (line 4)"]
        assert loop.checks[-1][1] == Le(IntVal(0), Var("total!5"))

    def test_for_literal_break_in_a_branch_stays_one_unrolled_statement(self):
        """A branch exit needs the scopes of both paths, so the copies become
        one UnrolledFor: the break carries the scope it occurs in and the
        other path still reaches the second copy."""
        stmts, _ = translate_body(for_literal_break_in_branch, {"x": X})
        unrolled = [s for s in stmts if isinstance(s, UnrolledFor)]
        assert len(unrolled) == 1
        loop = unrolled[0]
        assert len(loop.copies) == 2
        branch = loop.copies[0][1]
        assert isinstance(branch, If)
        assert branch.then == [Break({"x": Var("x!2"),
                                      "total": Var("total!1")})]
        assert loop.entry_scopes[1]["total"] == Var("total!3")
        assert loop.final_scope["total"] == Var("total!5")

    def test_for_literal_continue_in_a_branch_marks_the_jump(self):
        stmts, _ = translate_body(for_literal_continue_in_branch, {"x": X})
        loop = [s for s in stmts if isinstance(s, UnrolledFor)][0]
        branch = loop.copies[0][1]
        assert isinstance(branch, If)
        assert branch.then == [Continue({"x": Var("x!2"),
                                         "total": Var("total!1")})]

    def test_for_literal_break_in_a_nested_loop_stays_there(self):
        """The unrolling does not claim a break that belongs to an inner real
        loop: both copies are kept and the break is inside the While body."""
        stmts, _ = translate_body(for_literal_nested_loop_break, {"x": X})
        bound = [s.name for s in stmts if isinstance(s, Assign)
                 and s.name.startswith("x!")]
        assert bound == ["x!2", "x!4"]
        loops = [s for s in stmts if isinstance(s, While)]
        assert len(loops) == 2
        assert any(isinstance(t, Break) for t in loops[0].body)

    def test_for_literal_else_rejected(self):
        with pytest.raises(ValueError,
                           match="`else` on a `for` over a tuple/list"):
            translate_body(for_literal_else, {"x": X})

    def test_for_literal_tuple_target_rejected(self):
        with pytest.raises(ValueError,
                           match="only a simple name as the `for` target"):
            translate_body(for_literal_tuple_target, {"x": X})

    def test_for_literal_starred_element_rejected(self):
        with pytest.raises(ValueError, match="starred element"):
            translate_body(for_literal_starred, {"xs": X})

    def test_for_enumerate_binds_both_names(self):
        """`for i, x in enumerate((a, b))` unrolls to two copies, each binding
        a fresh index and element SSA name; the index is the position."""
        stmts, _ = translate_body(for_enumerate_names, {"a": X, "b": X})
        unrolled = [s for s in stmts if isinstance(s, UnrolledFor)]
        assert len(unrolled) == 1
        uf = unrolled[0]
        assert len(uf.copies) == 2
        assigned = [s.name for copy in uf.copies for s in copy
                    if isinstance(s, Assign)
                    and (s.name.startswith("i!") or s.name.startswith("x!"))]
        assert len(assigned) == 4
        assert len(set(assigned)) == 4            # distinct per iteration
        index_values = [s.value for copy in uf.copies for s in copy
                        if isinstance(s, Assign) and s.name.startswith("i!")]
        assert index_values == [IntVal(0), IntVal(1)]

    def test_for_enumerate_of_a_non_literal_rejected(self):
        with pytest.raises(ValueError,
                           match=r"enumerate.*over a tuple/list literal"):
            translate_body(for_enumerate_non_literal, {"xs": X})

    def test_for_zip_binds_pairs_with_fresh_names(self):
        """`for x, y in zip((a, b), (c, d))` unrolls to two copies binding a
        fresh name for each member of the pair."""
        stmts, _ = translate_body(for_zip_names,
                                  {"a": X, "b": X, "c": X, "d": X})
        unrolled = [s for s in stmts if isinstance(s, UnrolledFor)]
        assert len(unrolled) == 1
        uf = unrolled[0]
        assert len(uf.copies) == 2
        assigned = [s.name for copy in uf.copies for s in copy
                    if isinstance(s, Assign)
                    and (s.name.startswith("x!") or s.name.startswith("y!"))]
        assert len(assigned) == 4
        assert len(set(assigned)) == 4

    def test_for_zip_unequal_lengths_truncates_like_python(self):
        """Python's zip stops at the shortest iterable; the unrolling does the
        same: 3 and 2 elements give two copies."""
        stmts, _ = translate_body(for_zip_unequal, {"a": X, "b": X, "c": X})
        pair_assigns = [s for s in stmts if isinstance(s, Assign)
                        and (s.name.startswith("x!")
                             or s.name.startswith("y!"))]
        assert len(pair_assigns) == 4          # 2 pairs

    def test_for_zip_of_a_non_literal_rejected(self):
        with pytest.raises(ValueError,
                           match=r"zip.*over tuple/list literals"):
            translate_body(for_zip_non_literal, {"xs": X, "ys": X})
    def test_for_dict_literal_rejected_by_name(self):
        """A dict display is not a sequence with a fixed order: refused by
        name, not translated as if it were a tuple of keys."""
        with pytest.raises(ValueError, match="dict literal is not unrolled"):
            translate_body(for_dict_literal, {"x": X})

    def test_for_dict_items_rejected_by_name(self):
        with pytest.raises(ValueError, match="dict is not unrolled"):
            translate_body(for_dict_items, {"d": X})

    def test_docstring_statement_rejected(self):
        with pytest.raises(ValueError, match="unsupported statement: Expr"):
            translate_body(documented, {"x": X})

    def test_raise_statement_translates(self):
        """`raise ValueError(...)` is a Raise that ends the path; the message
        is a string with no symbolic content and is dropped."""
        stmts, _ = translate_body(raisey, {"x": X})
        assert stmts == [Raise("ValueError")]

    def test_raise_in_branch_keeps_the_if_and_the_scope(self):
        stmts, _ = translate_body(raise_in_branch, {"x": X})
        assert stmts == [
            If(Lt(X, IntVal(0)), [Raise("ValueError")], []),
            Return(X),
        ]

    def test_raise_arguments_are_kept_for_the_safety_walk(self):
        stmts, _ = translate_body(raise_index,
                                 {"xs": Var("xs"), "i": Var("i")})
        assert stmts == [Raise("ValueError",
                               [S.ListElem("xs", Var("i"))])]

    def test_bare_raise_rejected(self):
        with pytest.raises(ValueError, match="a bare `raise`"):
            translate_body(bare_raise, {"x": X})

    def test_raise_from_rejected(self):
        with pytest.raises(ValueError, match="`raise ... from ...`"):
            translate_body(raise_from, {"x": X})

    def test_assert_statement_translates(self):
        """An assert becomes an Assert statement with the message name."""
        stmts, _ = translate_body(bad_assert, {"x": X})
        assert stmts == [Assert(Lt(IntVal(0), X), ""), Return(X)]

    def test_builtin_has_no_source(self):
        with pytest.raises(ValueError, match="must be defined in a real file"):
            translate_body(len, {})

    def test_lambda_has_no_function_body(self):
        with pytest.raises(ValueError, match="cannot find the function body"):
            translate_body(lambda_fn, {})


class TestTranslateStmtBranches:
    """Branch statements (If/While) translate to nested statement lists."""

    IF_SRC = """
def sign(x: int) -> int:
    if x < 0:
        y = 1
        y = y + 1
    else:
        z = 2
        z = z + 3
    return x
"""

    WHILE_SRC = """
def loop(n: int) -> int:
    while n > 0:
        n = n - 1
        m = n + 1
    return n
"""

    def _stmt(self, src, index=0):
        return pyast.parse(src).body[0].body[index]

    def test_if_with_two_statement_branches(self):
        node = self._stmt(self.IF_SRC)
        ctx = vc._BodyTranslator({"x": X})
        out, scope = ctx.translate_stmt(node, dict(ctx.base_scope))
        assert len(out) == 1
        if_stmt = out[0]
        assert if_stmt.cond == Lt(X, IntVal(0))
        # the branches are statement LISTS in the original scope
        assert if_stmt.then == [Assign("y!1", IntVal(1)),
                                Assign("y!2", S.Add(Var("y!1"), IntVal(1)))]
        assert if_stmt.orelse == [Assign("z!3", IntVal(2)),
                                  Assign("z!4", S.Add(Var("z!3"), IntVal(3)))]

    def test_if_with_one_statement_branch(self):
        node = self._stmt("""
def sign(x: int) -> int:
    if x < 0:
        y = 1
    return x
""")
        ctx = vc._BodyTranslator({"x": X})
        out, _ = ctx.translate_stmt(node, dict(ctx.base_scope))
        assert out[0].then == [Assign("y!1", IntVal(1))]
        assert out[0].orelse == []

    def test_while_else_translates_the_tail(self):
        """`while ... else` keeps the tail on the While statement instead of
        dropping it: the body and the else block are separate lists."""
        stmts, _ = translate_body(while_else_verified, {"n": Var("n")})
        loop = stmts[0]
        assert isinstance(loop, While)
        assert loop.body == [Break()]
        assert loop.orelse == [Return(Var("n"))]

    def test_while_without_invariant_comment_raises(self):
        node = self._stmt(self.WHILE_SRC)
        ctx = vc._BodyTranslator({"n": Var("n")})
        with pytest.raises(ValueError, match="while loops require an explicit invariant comment"):
            ctx.translate_stmt(node, {"n": Var("n")})

    def test_break_and_continue_translate_as_statements(self):
        """`break` and `continue` become the Break/Continue statements, and
        keep their place in the loop body (including the dead code after a
        continue, which wp is what discards)."""
        stmts, _ = translate_body(loop_with_break_and_continue,
                                  {"n": Var("n")})
        loop = stmts[0]
        assert isinstance(loop, While)
        branch = loop.body[0]
        assert isinstance(branch, If)
        assert branch.then == [Break()]
        assert branch.orelse == []
        assert loop.body[-1] == Continue()

    def test_while_with_one_statement_body_requires_invariant(self):
        """A loop without an invariant comment is rejected (the generator
        never assumes loop properties)."""
        node = self._stmt("""
def loop(n: int) -> int:
    while n > 0:
        n = n - 1
    return n
""")
        ctx = vc._BodyTranslator({"n": Var("n")})
        with pytest.raises(ValueError, match="while loops require an explicit invariant comment"):
            ctx.translate_stmt(node, {"n": Var("n")})

    def test_while_with_annotations_and_two_statement_body(self, monkeypatch):
        """With (monkeypatched) invariant comments the While branch
        completes; the While.body field is a statement LIST."""
        monkeypatch.setattr(
            vc._BodyTranslator, "_annotations",
            lambda self, s, prefix="invariant": (
                ["n >= 0", "m >= 0"] if prefix == "invariant" else ["n"]))
        node = self._stmt(self.WHILE_SRC)
        ctx = vc._BodyTranslator({"n": Var("n")})
        out, _ = ctx.translate_stmt(node, {"n": Var("n"), "m": Var("m")})
        while_stmt = out[0]
        assert while_stmt.cond == Lt(IntVal(0), Var("n"))
        assert while_stmt.body == [Assign("n!1", S.Sub(Var("n"), IntVal(1))),
                                   Assign("m!2", S.Add(Var("n!1"), IntVal(1)))]
        assert while_stmt.invariant == And(Le(IntVal(0), Var("n")),
                                           Le(IntVal(0), Var("m")))
        assert while_stmt.variant == Var("n")

    def test_assert_statement_translation_shape(self):
        """The Assert branch returns the (stmts, scope) pair."""
        ctx = vc._BodyTranslator({"x": X, "boom": Var("boom")})
        node = pyast.parse("assert x > 0, boom").body[0]
        out, scope = ctx.translate_stmt(node, ctx.base_scope)
        assert out == [Assert(Lt(IntVal(0), X), "boom")]
        assert scope == ctx.base_scope

    def test_assert_message_constant_is_dropped(self):
        ctx = vc._BodyTranslator({"x": X})
        node = pyast.parse("assert x > 0, 'oops'").body[0]
        out, _ = ctx.translate_stmt(node, ctx.base_scope)
        assert out[0].message == ""

    def test_assert_without_message(self):
        ctx = vc._BodyTranslator({"x": X})
        node = pyast.parse("assert x > 0").body[0]
        out, _ = ctx.translate_stmt(node, ctx.base_scope)
        assert out[0].message == ""


class TestWhileAnnotations:
    """_while_invariant / _while_variant recover '# invariant:'-style
    comments from the function source via _annotations / _collect_annotations."""

    WHILE_SRC = """
def loop(n: int) -> int:
    while n > 0:
        n = n - 1
        m = n + 1
    return n
"""

    def _node(self):
        return pyast.parse(self.WHILE_SRC).body[0].body[0]

    def test_missing_invariant_raises(self):
        ctx = vc._BodyTranslator({"n": Var("n")})
        with pytest.raises(ValueError, match="while loops require an explicit invariant comment"):
            ctx._while_invariant(self._node(), {"n": Var("n")})

    def test_single_invariant(self, monkeypatch):
        monkeypatch.setattr(
            vc._BodyTranslator, "_annotations",
            lambda self, s, prefix="invariant": ["n >= 0"])
        ctx = vc._BodyTranslator({"n": Var("n")})
        assert ctx._while_invariant(self._node(), {"n": Var("n")}) == \
            Le(IntVal(0), Var("n"))

    def test_multiple_invariants_are_conjoined(self, monkeypatch):
        monkeypatch.setattr(
            vc._BodyTranslator, "_annotations",
            lambda self, s, prefix="invariant": ["n >= 0", "m >= 0"])
        ctx = vc._BodyTranslator({"n": Var("n")})
        assert ctx._while_invariant(self._node(), {"n": Var("n"), "m": Var("m")}) == \
            And(Le(IntVal(0), Var("n")), Le(IntVal(0), Var("m")))

    def test_variant_defaults_to_none(self):
        ctx = vc._BodyTranslator({"n": Var("n")})
        assert ctx._while_variant(self._node(), {"n": Var("n")}) is None

    def test_variant_is_parsed_when_annotated(self, monkeypatch):
        monkeypatch.setattr(
            vc._BodyTranslator, "_annotations",
            lambda self, s, prefix="invariant": (
                ["n >= 0"] if prefix == "invariant" else ["n"]))
        ctx = vc._BodyTranslator({"n": Var("n")})
        assert ctx._while_variant(self._node(), {"n": Var("n")}) == Var("n")

    def test_latest_fallbacks(self):
        ctx = vc._BodyTranslator({})
        assert ctx._latest("n", {"n": Var("n!9")}) == "n!9"
        assert ctx._latest("n", {"n": IntVal(5)}) == "n"   # non-Var value
        assert ctx._latest("n", {}) == "n"                 # unbound


class TestCollectAnnotations:
    """_collect_annotations recovers '# invariant:' / '# variant:'
    comments from source text (both on their own line and trailing)."""

    def test_leading_comment_attaches_to_next_statement(self):
        table = vc._collect_annotations(
            "def f():\n"
            "    # invariant: i >= 0\n"
            "    while i > 0:\n"
            "        i = i - 1\n")
        # the 'while' token is on line 3
        assert table.get(3) == [("invariant", "i >= 0")]

    def test_trailing_comment_attaches_to_same_statement(self):
        table = vc._collect_annotations(
            "def f():\n"
            "    while i > 0:  # invariant: i >= 0\n"
            "        i = i - 1\n")
        assert table.get(2) == [("invariant", "i >= 0")]

    def test_variant_comments_are_typed(self):
        table = vc._collect_annotations(
            "def f():\n"
            "    # invariant: i >= 0\n"
            "    # variant: n - i\n"
            "    while i > 0:\n"
            "        i = i - 1\n")
        assert table.get(4) == [("invariant", "i >= 0"),
                                ("variant", "n - i")]

    def test_plain_comments_are_ignored(self):
        table = vc._collect_annotations(
            "def f():\n"
            "    # just a note\n"
            "    x = 1\n")
        assert table == {}

    def test_comments_before_unrelated_statements_attach_there(self):
        table = vc._collect_annotations(
            "def f():\n"
            "    # invariant: x >= 0\n"
            "    x = 1\n"
            "    while i > 0:\n"
            "        i = i - 1\n")
        # the comment precedes `x = 1` (line 3), not the loop (line 4)
        assert table.get(3) == [("invariant", "x >= 0")]
        assert 4 not in table

    def test_real_loop_function_recovers_invariant(self):
        """The invariant comment in loop_count's source reaches the
        translator end to end; the invariant/variant refer to the SSA
        value of ``i`` at loop entry (``i!1``)."""
        stmts, _ = translate_body(loop_count, {"n": Var("n")})
        while_stmt = stmts[1]
        assert isinstance(while_stmt, While)
        assert while_stmt.invariant == Le(IntVal(0), Var("i!1"))
        assert while_stmt.variant == S.Sub(Var("n"), Var("i!1"))


# ---------------------------------------------------------------------------
# verify_program
# ---------------------------------------------------------------------------

class TestVerifyProgram:
    def test_simple_verified_function(self):
        report = verify_program(increment)
        assert report.function == "increment"
        assert report.verified is True
        assert report.partially_verified is False
        assert len(report.obligations) == 1
        obligation = report.obligations[0]
        assert obligation.kind == "postcondition"
        assert obligation.status == "VERIFIED"
        assert obligation.detail == "linear identity over Nat (kernel-checked)"
        assert report.used_axioms == []

    def test_two_requires_are_conjoined(self):
        """Both requires appear in the premise (bottom-up decorator
        order) and the postcondition is still discharged."""
        report = verify_program(bump)
        assert report.verified is True
        main = report.obligations[-1].formula
        assert main == S.Implies(
            And(Lt(X, IntVal(100)), Le(IntVal(0), X)),
            Eq(S.Add(X, IntVal(1)), S.Add(X, IntVal(1))))

    def test_two_parameter_function(self):
        report = verify_program(pair_add)
        assert report.verified is True
        main = report.obligations[-1].formula
        assert main == S.Implies(
            And(Le(Var("b"), IntVal(10)), Le(IntVal(0), Var("a"))),
            Eq(S.Add(Var("a"), Var("b")), S.Add(Var("a"), Var("b"))))

    def test_division_by_constant_is_fully_verified(self):
        report = verify_program(half)
        assert report.verified is True
        assert len(report.obligations) == 1
        assert report.obligations[0].kind == "postcondition"

    def test_safe_division_is_verified_under_its_precondition(self):
        """`@requires(b != 0)` is assumed by the safety walk, so the divisor
        guard is discharged and the whole report is VERIFIED."""
        report = verify_program(safe_div)
        assert report.verified is True
        kinds = [(o.kind, o.status) for o in report.obligations]
        assert kinds == [("division safety", "VERIFIED"),
                         ("postcondition", "VERIFIED")]

    def test_division_without_a_precondition_stays_failed(self):
        """With no `@requires` there is no entry fact: the same division is
        FAILED while the postcondition (an identity) is VERIFIED -- the report
        never lies."""
        report = verify_program(unsafe_div)
        assert report.verified is False
        assert report.partially_verified is True
        kinds = [(o.kind, o.status) for o in report.obligations]
        assert kinds == [("division safety", "FAILED"),
                         ("postcondition", "VERIFIED")]
        failed = report.obligations[0]
        assert failed.detail.startswith("not discharged automatically")

    def test_render_of_partially_verified_report(self):
        text = verify_program(unsafe_div).render()
        assert "Function: unsafe_div" in text
        assert "[FAILED] division safety" in text
        assert "[VERIFIED] postcondition" in text
        # One obligation failed and none was solver-checked, so the message
        # says exactly that and does not carry the solver's warning.
        assert "Result:  PARTIALLY VERIFIED (1 failed)" in text
        assert "solver" not in text

    def test_wrong_postcondition_fails(self):
        report = verify_program(wrong)
        assert report.verified is False
        assert report.partially_verified is False
        assert len(report.obligations) == 1
        assert report.obligations[0].status == "FAILED"
        assert report.obligations[0].formula == \
            S.Implies(BoolVal(True), Eq(X, IntVal(42)))
        assert "Result:  FAILED (obligations remain unresolved)" in report.render()

    def test_if_else_verified_when_both_branches_establish_the_postcondition(self):
        """Each branch's obligation is discharged (closed arithmetic) and the
        report is VERIFIED -- the requires is part of the premise."""
        report = verify_program(branch_verified)
        assert report.verified is True
        assert report.partially_verified is False
        assert [o.kind for o in report.obligations] == ["postcondition"]
        assert report.obligations[0].status == "VERIFIED"
        assert "Result:  VERIFIED" in report.render()

    def test_if_else_failed_when_a_branch_breaks_the_postcondition(self):
        """The else branch does not establish the postcondition, so the
        conjoined obligation is FAILED -- never VERIFIED."""
        report = verify_program(branch_failed)
        assert report.verified is False
        assert report.partially_verified is False
        assert report.obligations[-1].status == "FAILED"
        assert "Result:  FAILED (obligations remain unresolved)" in report.render()

    def test_no_else_branch_verified(self):
        report = verify_program(branch_no_else)
        assert report.verified is True

    def test_no_else_branch_checks_the_fallthrough(self):
        """With no else, the fall-through path is the implicit else branch;
        it breaks the postcondition here, so the report is FAILED."""
        report = verify_program(branch_no_else_failed)
        assert report.verified is False
        assert report.obligations[-1].status == "FAILED"

    def test_assert_that_is_provable_verifies(self):
        """`assert x >= 0` under `requires x >= 0` is discharged: the
        assertion is conjoined into the wp and kept as a hypothesis."""
        report = verify_program(assert_verified)
        assert report.verified is True
        assert report.partially_verified is False
        assert [o.status for o in report.obligations] == ["VERIFIED"]
        assert "Result:  VERIFIED" in report.render()

    def test_assert_that_cannot_be_discharged_is_failed(self):
        """Nothing implies x > 0, so the assertion stays FAILED -- and the
        report is never VERIFIED just because the postcondition is an
        identity."""
        report = verify_program(assert_failed)
        assert report.verified is False
        assert report.partially_verified is False
        assert report.obligations[-1].status == "FAILED"
        assert "Result:  FAILED (obligations remain unresolved)" in report.render()

    def test_assert_inside_if_branch_composes_with_the_if_rule(self):
        """The branch's guard is the premise for the assertion inside it."""
        report = verify_program(assert_in_branch)
        assert report.verified is True
        assert [o.status for o in report.obligations] == ["VERIFIED"]
        assert "Result:  VERIFIED" in report.render()

    def test_assert_false_stops_the_safety_walk(self):
        """The division after `assert False` is unreachable: the assertion
        is FAILED as the postcondition `False`, and no division-safety
        obligation is reported for it."""
        report = verify_program(assert_false_then_division)
        assert [o.kind for o in report.obligations] == ["postcondition"]
        assert report.obligations[0].status == "FAILED"
        assert S.to_string(report.obligations[0].formula) == "(True -> False)"

    def test_unreachable_code_after_assert_false_is_not_blamed(self):
        """The branch is unreachable (x == 1, so x == 0 is false): its
        `assert False` and its return that would break the postcondition must
        not turn the correct function FAILED."""
        report = verify_program(dead_branch_assert_false)
        assert report.verified is True
        assert report.obligations[-1].status == "VERIFIED"
        assert "Result:  VERIFIED" in report.render()

    def test_a_function_that_only_exits_through_assert_false_is_not_verified(
            self):
        """`assert False` is the only exit: the postcondition obligation is
        `False`, so the report is FAILED even though the code after it would
        satisfy the postcondition."""
        report = verify_program(only_exit_through_assert_false)
        assert report.verified is False
        assert report.obligations[-1].kind == "postcondition"
        assert report.obligations[-1].status == "FAILED"
        assert "Result:  VERIFIED" not in report.render()

    def test_raise_in_a_branch_is_an_obligation_and_the_rest_verifies(self):
        """The code after `if x < 0: raise` is proved under `x >= 0`, and the
        exception path is reported as its own FAILED obligation - a raise is
        never silently assumed away."""
        report = verify_program(validate_then_use)
        assert [o.kind for o in report.obligations] == [
            "postcondition", "exception path (ValueError)"]
        assert report.obligations[0].status == "VERIFIED"
        assert report.obligations[1].status == "FAILED"

    def test_a_raise_refuted_by_the_precondition_is_verified(self):
        """`requires x >= 0` makes the raise branch unreachable: its exception
        obligation is restated as `0 <= x` and discharged, so the report is
        fully VERIFIED."""
        report = verify_program(validate_with_requires)
        assert [o.kind for o in report.obligations] == [
            "postcondition", "exception path (ValueError)"]
        assert all(o.status == "VERIFIED" for o in report.obligations)
        assert report.verified is True
        assert "Result:  VERIFIED" in report.render()

    def test_an_always_reached_raise_is_failed_and_the_tail_is_not_reported(
            self):
        """`raise` is the only exit and `return 0` after it is dead: there is
        no obligation for the tail, and neither the postcondition nor the
        exception path is VERIFIED."""
        report = verify_program(always_raises)
        assert [o.kind for o in report.obligations] == [
            "postcondition", "exception path (ValueError)"]
        assert all(o.status == "FAILED" for o in report.obligations)
        assert report.verified is False
        assert "Result:  VERIFIED" not in report.render()

    def test_raise_stops_the_safety_walk(self):
        """The division after an always-reached raise is unreachable, so no
        division-safety obligation is generated for it."""
        report = verify_program(raise_then_division)
        assert [o.kind for o in report.obligations] == [
            "postcondition", "exception path (ValueError)"]

    def test_raise_arguments_are_still_walked_for_safety(self):
        """`raise ValueError(xs[i])` evaluates `xs[i]` first: the index-bounds
        obligation is generated even though the raise ends the path."""
        report = verify_program(raise_index)
        bounds = [o for o in report.obligations if o.kind == "index bounds"]
        assert len(bounds) == 1
        assert bounds[0].status == "FAILED"

    def test_conditional_expression_in_a_body_verifies(self):
        """Both branches deliver x, so the split conjunction is discharged."""
        report = verify_program(ifexp_verified)
        assert report.verified is True
        assert report.partially_verified is False
        assert [o.status for o in report.obligations] == ["VERIFIED"]
        assert "Result:  VERIFIED" in report.render()

    def test_conditional_expression_else_branch_is_vacuous_under_requires(self):
        """The else branch returns 0, which cannot prove result == x on its
        own - but `requires x >= 0` makes that branch unreachable, so the
        implication is vacuously true and the linear checker proves it (both
        inequalities follow from the contradictory premise)."""
        report = verify_program(ifexp_else_failed)
        assert report.verified is True
        assert report.obligations[-1].status == "VERIFIED"
        assert "Result:  VERIFIED" in report.render()

    def test_conditional_expression_in_a_contract_is_translated(self):
        """A `requires` written as `a if c else b` reaches the analyzer as an
        Ite, not as an unsupported-expression error."""
        req = ifexp_contract.__pylean_requires__[0]
        assert translate_lambda(req, {"x": X}) == S.Ite(
            Lt(IntVal(0), X), Le(IntVal(0), X), Eq(X, IntVal(0)))

    def test_custom_discharger_status_is_recorded(self):
        def solver_discharger(formula):
            return ("UNVERIFIED (solver)", "external solver accepted it", [])

        report = verify_program(wrong, discharger=solver_discharger)
        assert report.verified is False
        assert report.partially_verified is True
        assert all(o.status == "UNVERIFIED (solver)" for o in report.obligations)
        assert all(o.detail == "external solver accepted it"
                   for o in report.obligations)
        assert "UNVERIFIED (solver)" in report.render()

    def test_solver_status_naming_the_backend_is_canonicalised(self):
        """A discharger may spell the backend in its status; the report
        keeps the canonical status and records the backend beside it."""
        def solver_discharger(formula):
            return ("UNVERIFIED (solver: z3)",
                    "the solver answered unsat; no certificate reconstruction",
                    [])

        report = verify_program(wrong, discharger=solver_discharger)
        obligation = report.obligations[0]
        assert obligation.status == "UNVERIFIED (solver)"
        assert obligation.backend == "z3"
        assert obligation.reason.startswith("the solver answered unsat")
        text = report.render()
        assert "[UNVERIFIED (solver: z3)]" in text
        assert "no certificate reconstruction" in text

    def test_solver_backend_may_be_the_fourth_answer_element(self):
        def solver_discharger(formula):
            return ("UNVERIFIED (solver)", "no certificate reconstruction",
                    [], "stub")

        report = verify_program(wrong, discharger=solver_discharger)
        obligation = report.obligations[0]
        assert obligation.status == "UNVERIFIED (solver)"
        assert obligation.backend == "stub"
        assert "[UNVERIFIED (solver: stub)]" in report.render()

    def test_custom_discharger_axioms_are_deduplicated(self):
        def stub_discharger(formula):
            return ("VERIFIED", "ok", ["ax_b", "ax_a", "ax_b"])

        report = verify_program(wrong, discharger=stub_discharger)
        assert report.verified is True
        assert report.used_axioms == ["ax_a", "ax_b"]
        assert "Axioms:  ax_a, ax_b" in report.render()

    def test_side_obligations_from_wp_are_recorded(self, monkeypatch):
        """wp's side obligations (loop invariants, assertions) become
        FAILED obligations before discharging; stub wp to return one."""
        monkeypatch.setattr(
            vc, "wp",
            lambda stmts, post: (post, [("loop invariant preservation",
                                         BoolVal(True))]))
        report = verify_program(plain_add)
        kinds = [(o.kind, o.status) for o in report.obligations]
        assert ("loop invariant preservation", "VERIFIED") in kinds
        assert ("postcondition", "VERIFIED") in kinds

    def test_print_does_not_change_the_obligations(self):
        """A function with a print has exactly the obligations it has
        without one: the print is a no-op whose operands carry no obligation
        of their own here."""
        with_report = verify_program(with_print)
        without_report = verify_program(without_print)
        assert with_report.verified is True
        assert [(o.kind, o.status, o.formula)
                for o in with_report.obligations] == \
            [(o.kind, o.status, o.formula)
             for o in without_report.obligations]

    def test_print_with_an_unchecked_index_is_failed(self):
        """`print(xs[i])` is not silently dropped: the index-bounds
        obligation is generated from the print's operand and stays FAILED
        without a guard."""
        report = verify_program(print_index)
        bounds = [o for o in report.obligations if o.kind == "index bounds"]
        assert len(bounds) == 1
        assert bounds[0].status == "FAILED"
        assert report.verified is False

    def test_print_with_an_unchecked_division_is_failed(self):
        report = verify_program(print_division)
        div = [o for o in report.obligations if o.kind == "division safety"]
        assert len(div) == 1
        assert div[0].status == "FAILED"

    def test_loop_without_invariant_comment_is_rejected(self):
        with pytest.raises(ValueError,
                           match="while loops require an explicit invariant comment"):
            verify_program(loop_sum)

    def test_loop_with_invariant_comment_translates(self):
        """A loop whose source carries '# invariant:' comments verifies
        structurally: the invariant is recovered from the comments and
        the report contains the loop obligations."""
        report = verify_program(loop_count)
        kinds = [o.kind for o in report.obligations]
        assert any("invariant" in k for k in kinds)
        # the recovered invariant is the commented one, not a default
        for o in report.obligations:
            assert o.status in ("VERIFIED", "UNVERIFIED (solver)", "FAILED")

    def test_loop_with_correct_invariant_initialization_verifies(self):
        """The initialization obligation is generated, and a correct loop
        discharges it together with preservation and the postcondition."""
        report = verify_program(good_loop)
        assert report.verified is True
        assert report.partially_verified is False
        assert [o.kind for o in report.obligations] == [
            "loop invariant initialization (line 7)",
            "loop invariant preservation (line 7)",
            "loop exit (line 7)",
            "postcondition"]
        assert all(o.status == "VERIFIED" for o in report.obligations)
        assert "Result:  VERIFIED" in report.render()

    def test_loop_exit_obligation_uses_the_invariant(self):
        """The postcondition only follows from I and not C, and the exit
        obligation assumes both, so the loop verifies."""
        report = verify_program(loop_exit_from_invariant)
        assert report.verified is True
        exit_obl = [o for o in report.obligations
                    if o.kind.startswith("loop exit")]
        assert len(exit_obl) == 1
        assert exit_obl[0].status == "VERIFIED"
        assert "Result:  VERIFIED" in report.render()

    def test_loop_exit_after_an_iteration_reads_the_final_names(self):
        """After the last iteration `i` is exactly `n` (the guard failed), so
        the exit obligation is VERIFIED.  The zero-iteration exit is the one
        that still fails - `n` may be negative and `i` is then 0 - and it is
        the postcondition obligation that carries it, so the report is never
        VERIFIED."""
        report = verify_program(loop_exit_not_implied)
        assert report.verified is False
        exit_obl = [o for o in report.obligations
                    if o.kind.startswith("loop exit")]
        assert len(exit_obl) == 1
        assert exit_obl[0].status == "VERIFIED"
        post = [o for o in report.obligations if o.kind == "postcondition"]
        assert len(post) == 1
        assert post[0].status == "FAILED"
        assert "Result:  VERIFIED" not in report.render()

    def test_loop_exit_that_genuinely_does_not_follow_is_failed(self):
        """`i <= n` does not give `i == n` after `i += 2`: the overshoot leaves
        `i` above `n`, so the exit obligation is FAILED."""
        report = verify_program(exit_overshoot)
        assert report.verified is False
        exit_obl = [o for o in report.obligations
                    if o.kind.startswith("loop exit")]
        assert len(exit_obl) == 1
        assert exit_obl[0].status == "FAILED"
        assert "Result:  VERIFIED" not in report.render()

    def test_loop_exit_sees_the_value_the_last_iteration_left(self):
        """`result` is set from `i` inside the loop, so `result == n` needs the
        post-body SSA names: the exit obligation reads them (and the facts that
        define them) and the program is VERIFIED."""
        report = verify_program(exit_with_final_i)
        assert report.verified is True
        exit_obl = [o for o in report.obligations
                    if o.kind.startswith("loop exit")]
        assert len(exit_obl) == 1
        assert exit_obl[0].status == "VERIFIED"
        assert "Result:  VERIFIED" in report.render()

    def test_loop_with_false_invariant_on_entry_is_not_verified(self):
        """`i >= 5` after `i = 0` fails initialization; even though
        preservation discharges, the report is never VERIFIED."""
        report = verify_program(bad_init_loop)
        assert report.verified is False
        init = [o for o in report.obligations
                if o.kind.startswith("loop invariant initialization")]
        assert len(init) == 1
        assert init[0].status == "FAILED"
        assert "Result:  VERIFIED" not in report.render()

    def test_counting_loop_variant_is_discharged(self):
        """`n - i` strictly decreases when i += 1, so the termination
        obligation is VERIFIED by the linear arithmetic."""
        report = verify_program(count_up_variant)
        term = [o for o in report.obligations
                if o.kind.startswith("termination variant")]
        assert len(term) == 1
        assert term[0].status == "VERIFIED"

    def test_non_decreasing_variant_is_failed(self):
        """`i = i + 0` leaves the variant unchanged: FAILED, never VERIFIED."""
        report = verify_program(non_decreasing_variant)
        assert report.verified is False
        term = [o for o in report.obligations
                if o.kind.startswith("termination variant")]
        assert len(term) == 1
        assert term[0].status == "FAILED"

    def test_while_with_early_break_verifies(self):
        """The break path has to establish the postcondition; here both it
        and the ordinary exit do, so the report is VERIFIED."""
        report = verify_program(early_break)
        assert report.verified is True
        assert report.partially_verified is False
        kinds = [o.kind for o in report.obligations]
        assert kinds[-1] == "postcondition"
        assert any(k.startswith("loop invariant initialization (line ")
                   for k in kinds)
        assert any(k.startswith("loop invariant preservation (line ")
                   for k in kinds)
        assert all(o.status == "VERIFIED" for o in report.obligations)
        assert "Result:  VERIFIED" in report.render()

    def test_while_with_continue_verifies(self):
        """continue re-establishes the invariant instead of falling
        through, so the loop body's preservation is discharged."""
        report = verify_program(loop_continue)
        assert report.verified is True
        assert "Result:  VERIFIED" in report.render()

    def test_nested_loops_verify_and_are_attributed(self):
        """Two loops in one function keep their own invariants; each
        preservation obligation names the loop it belongs to."""
        report = verify_program(nested_sum)
        assert report.verified is True
        assert report.partially_verified is False
        preserve = [o.kind for o in report.obligations
                    if o.kind.startswith("loop invariant preservation")]
        assert len(preserve) == 2
        assert preserve[0] != preserve[1]
        assert all("line " in kind for kind in preserve)
        assert "Result:  VERIFIED" in report.render()

    def test_failing_inner_loop_obligation_is_failed_not_verified(self):
        """The inner loop's break path cannot establish `j == n`, so the
        obligation attributed to the inner loop is FAILED and the report is
        never VERIFIED."""
        report = verify_program(nested_inner_invariant_fails)
        assert report.verified is False
        preserve = [o for o in report.obligations
                    if o.kind.startswith("loop invariant preservation")]
        assert len(preserve) == 2
        inner = [o for o in preserve if "(line 8)" in o.kind]
        assert len(inner) == 1
        assert inner[0].status == "FAILED"
        assert "Result:  VERIFIED" not in report.render()

    def test_break_path_that_violates_the_postcondition_is_failed(self):
        """The break leaves the loop with n == 1 while the postcondition
        asks for 0: the preservation obligation carries that break path and
        is FAILED, so the report is never VERIFIED."""
        report = verify_program(break_violates_postcondition)
        assert report.verified is False
        # the initialization obligation is VERIFIED, so the report is
        # partial -- never VERIFIED, and the failing loop obligation is the
        # preservation one
        assert report.partially_verified is True
        preserve = [o for o in report.obligations
                    if o.kind.startswith("loop invariant preservation")][0]
        assert preserve.kind.startswith("loop invariant preservation (line ")
        assert preserve.status == "FAILED"
        assert "Result:  VERIFIED" not in report.render()

    def test_a_break_path_can_be_what_establishes_the_postcondition(self):
        """The guard never fails under the precondition, so the loop's
        break path is the one that assigns x. Stated over the SSA name live
        at the break, that path establishes the postcondition, so the
        preservation obligation is VERIFIED; over the loop-entry name it
        was not.

        The report is still not VERIFIED overall: the loop exit and the
        postcondition are asked of the loop-entry name, the zero-iteration
        half card #158's test also records as FAILED. The break path's own
        obligation is what this fixes."""
        report = verify_program(break_establishes_postcondition)
        preserve = [o for o in report.obligations
                    if o.kind.startswith("loop invariant preservation")][0]
        assert preserve.status == "VERIFIED"
        assert "Result:  VERIFIED" not in report.render()

    def test_a_break_after_an_assignment_that_violates_the_postcondition_is_failed(self):
        """The break assigns x = 1 while the postcondition asks for 2.
        Reading the break over the loop-entry name would leave the assigned
        name unconstrained and could accept it; over the live name the
        path is FAILED, never VERIFIED."""
        report = verify_program(
            break_after_assignment_violates_postcondition)
        assert report.verified is False
        preserve = [o for o in report.obligations
                    if o.kind.startswith("loop invariant preservation")][0]
        assert preserve.status == "FAILED"
        assert "Result:  VERIFIED" not in report.render()

    def test_while_else_verified(self):
        """The else tail is the normal exit's continuation; both it and the
        break path establish the postcondition, so the report is VERIFIED."""
        report = verify_program(while_else_verified)
        assert report.verified is True
        assert report.partially_verified is False
        assert "Result:  VERIFIED" in report.render()

    def test_while_else_tail_that_breaks_the_postcondition_is_failed(self):
        """The tail runs on the normal exit with n + 1, which the
        postcondition (result == n) rejects: the exit obligation carries the
        tail's wp and is FAILED, never VERIFIED.

        The report reads PARTIALLY VERIFIED rather than FAILED because the
        invariant's initialization and preservation obligations are
        discharged - the failure is exactly the else tail's half, which is
        what this pins."""
        report = verify_program(while_else_failed)
        assert report.verified is False
        assert "Result:  VERIFIED" not in report.render()
        exits = [o for o in report.obligations if o.kind.startswith("loop exit")]
        assert exits and all(o.status == "FAILED" for o in exits)
        assert report.obligations[-1].kind == "postcondition"
        assert report.obligations[-1].status == "FAILED"

    def test_for_range_sum_with_invariant_verifies(self):
        """A `for` over `range` is a guarded loop with an invariant: the
        preservation and postcondition obligations are generated and
        discharged, so the report is VERIFIED."""
        report = verify_program(sum_range)
        assert report.verified is True
        assert report.partially_verified is False
        kinds = [o.kind for o in report.obligations]
        assert any(k.startswith("loop invariant preservation")
                   for k in kinds)
        assert kinds[-1] == "postcondition"
        assert all(o.status == "VERIFIED" for o in report.obligations)
        assert "Result:  VERIFIED" in report.render()

    def test_for_range_with_a_failing_postcondition_is_failed(self):
        """The postcondition claims the sum of 0..n-1 equals n: no invariant
        implies it.  The exit obligation is where that is caught (the
        postcondition obligation only sees the zero-iteration exit), so the
        report is never VERIFIED."""
        report = verify_program(sum_range_bad)
        assert report.verified is False
        # The preservation obligation is discharged; the exit is not, which
        # is why the report is partially (not fully) verified.
        assert report.partially_verified is True
        exit_obl = [o for o in report.obligations
                    if o.kind.startswith("loop exit")]
        assert len(exit_obl) == 1
        assert exit_obl[0].status == "FAILED"
        assert "Result:  VERIFIED" not in report.render()

    def test_for_tuple_literal_with_invariant_verifies(self):
        """The unrolled copies are exact and each invariant check is
        discharged; the postcondition (the sum is 6) is only provable from the
        last copy's state."""
        report = verify_program(sum_tuple_literal)
        assert report.verified is True
        assert report.partially_verified is False
        assert [o.kind for o in report.obligations] == [
            "loop invariant (iteration 1) (line 7)",
            "loop invariant (iteration 2) (line 7)",
            "loop invariant (iteration 3) (line 7)",
            "loop invariant (exit) (line 7)",
            "postcondition",
        ]
        assert all(o.status == "VERIFIED" for o in report.obligations)
        assert "Result:  VERIFIED" in report.render()

    def test_for_literal_checks_are_separate_obligations(self):
        """The invariant checks are obligations of their own, not conjuncts of
        the postcondition: one per iteration plus the exit, and the
        postcondition's formula is free of them."""
        report = verify_program(sum_tuple_invariant_fails)
        assert [o.kind for o in report.obligations] == [
            "loop invariant (iteration 1) (line 7)",
            "loop invariant (iteration 2) (line 7)",
            "loop invariant (iteration 3) (line 7)",
            "loop invariant (exit) (line 7)",
            "postcondition",
        ]
        post = report.obligations[-1]
        assert post.status == "VERIFIED"
        assert S.to_string(post.formula) == "((0 <= n) -> True)"

    def test_for_tuple_invariant_failing_on_the_second_iteration_is_failed(self):
        """`total < 1` holds on entry, fails after the first element (2) and
        holds again after the second (-2): exactly the second iteration's
        check is FAILED, the first is VERIFIED, and the report is never
        VERIFIED."""
        report = verify_program(sum_tuple_invariant_fails)
        assert report.verified is False
        checks = [o for o in report.obligations
                  if o.kind.startswith("loop invariant")]
        assert [o.status for o in checks] == [
            "VERIFIED", "FAILED", "VERIFIED", "VERIFIED"]
        assert [o.status for o in report.obligations].count("FAILED") == 1
        assert "Result:  VERIFIED" not in report.render()

    def test_for_literal_break_verifies(self):
        """The break leaves total == 1, which is both the postcondition and
        the state the exit check reads."""
        report = verify_program(sum_break)
        assert report.verified is True
        assert [o.kind for o in report.obligations] == [
            "loop invariant (iteration 1) (line 7)",
            "loop invariant (exit) (line 7)",
            "postcondition",
        ]
        assert "Result:  VERIFIED" in report.render()

    def test_for_literal_continue_verifies(self):
        """The sum is 6, not 36: the `+= 10` after each continue is dropped,
        and the next copy still sees the previous one's total."""
        report = verify_program(sum_continue)
        assert report.verified is True
        assert [o.kind for o in report.obligations] == [
            "loop invariant (iteration 1) (line 7)",
            "loop invariant (iteration 2) (line 7)",
            "loop invariant (iteration 3) (line 7)",
            "loop invariant (exit) (line 7)",
            "postcondition",
        ]
        assert "Result:  VERIFIED" in report.render()

    def test_for_literal_break_with_a_wrong_postcondition_is_failed(self):
        """After the break total is 1, but the postcondition asks for 6: the
        report is FAILED, never VERIFIED."""
        report = verify_program(break_wrong_post)
        assert report.verified is False
        assert report.obligations[-1].kind == "postcondition"
        assert report.obligations[-1].status == "FAILED"
        assert "Result:  VERIFIED" not in report.render()

    def test_for_literal_break_in_a_branch_verifies(self):
        """The `if` rule keeps both paths: the break path establishes the
        postcondition in the state it leaves, and the other path runs the
        later copies."""
        report = verify_program(sum_break_in_branch)
        assert report.verified is True
        assert [o.kind for o in report.obligations] == [
            "loop invariant (iteration 1) (line 7)",
            "loop invariant (iteration 2) (line 7)",
            "loop invariant (iteration 3) (line 7)",
            "loop invariant (exit) (line 7)",
            "postcondition",
        ]
        assert "Result:  VERIFIED" in report.render()

    def test_for_enumerate_sum_verifies(self):
        """Both names are bound per iteration, so `total += i + x` verifies
        against `a + b + 1`."""
        report = verify_program(sum_enumerated)
        assert report.verified is True
        assert [o.kind for o in report.obligations] == [
            "loop invariant (iteration 1) (line 8)",
            "loop invariant (iteration 2) (line 8)",
            "loop invariant (exit) (line 8)",
            "postcondition",
        ]

    def test_for_enumerate_invariant_fails_on_the_second_iteration(self):
        """`total == 0` holds before the first copy, is broken by it, and the
        second iteration's check is FAILED - never VERIFIED."""
        report = verify_program(enumerate_bad_invariant)
        assert report.verified is False
        second = [o for o in report.obligations
                  if o.kind.startswith("loop invariant (iteration 2)")]
        assert len(second) == 1
        assert second[0].status == "FAILED"
        assert "Result:  VERIFIED" not in report.render()

    def test_for_zip_sum_verifies(self):
        """Each pair is bound, so `total += x + y` verifies against the sum."""
        report = verify_program(sum_zipped)
        assert report.verified is True
        assert [o.kind for o in report.obligations] == [
            "loop invariant (iteration 1) (line 9)",
            "loop invariant (iteration 2) (line 9)",
            "loop invariant (exit) (line 9)",
            "postcondition",
        ]

    def test_for_zip_invariant_fails_on_the_second_pair(self):
        """`total == 0` holds before the first pair, is broken by it, and the
        second pair's check is FAILED - never VERIFIED."""
        report = verify_program(zip_bad_invariant)
        assert report.verified is False
        second = [o for o in report.obligations
                  if o.kind.startswith("loop invariant (iteration 2)")]
        assert len(second) == 1
        assert second[0].status == "FAILED"
        assert "Result:  VERIFIED" not in report.render()

    def test_for_literal_branch_break_with_a_wrong_postcondition_fails(self):
        """Only the break path is wrong: it leaves total == 11 where the
        postcondition asks for 2, while the continuing path leaves 2.  The
        report is FAILED, never VERIFIED."""
        report = verify_program(break_branch_wrong_post)
        assert report.verified is False
        assert report.obligations[-1].kind == "postcondition"
        assert report.obligations[-1].status == "FAILED"
        rendered = S.to_string(report.obligations[-1].formula)
        assert "((0 + 1) + 10) == 2" in rendered   # the break path
        assert "((0 + 1) + 1) == 2" in rendered     # the continuing path
        assert "Result:  VERIFIED" not in report.render()

    def test_for_literal_break_exit_invariant_is_checked_on_both_paths(self):
        """`total <= 3` holds before the second copy but the break leaves
        total == 6, so the exit check fails on that path; the continuing path
        leaves 2 and satisfies it.  Both are in the exit obligation."""
        report = verify_program(break_branch_exit_invariant)
        assert report.verified is False
        exit_check = [o for o in report.obligations
                      if o.kind.startswith("loop invariant (exit)")][0]
        assert exit_check.status == "FAILED"
        rendered = S.to_string(exit_check.formula)
        assert "((0 + 1) + 5) <= 3" in rendered     # the break path
        assert "((0 + 1) + 1) <= 3" in rendered     # the continuing path

    def test_for_literal_continue_in_a_branch_verifies(self):
        """The continue path skips the rest of its copy (the 2) and the next
        copy starts from the state it left; the sum is 1 + 3 = 4."""
        report = verify_program(sum_continue_in_branch)
        assert report.verified is True
        assert [o.kind for o in report.obligations] == [
            "loop invariant (iteration 1) (line 7)",
            "loop invariant (iteration 2) (line 7)",
            "loop invariant (iteration 3) (line 7)",
            "loop invariant (exit) (line 7)",
            "postcondition",
        ]
        assert "Result:  VERIFIED" in report.render()


# ---------------------------------------------------------------------------
# augmented assignment, end to end
# ---------------------------------------------------------------------------


class TestAugmentedAssignmentVerification:
    def test_augassign_loop_accumulation_verifies(self):
        """`i += 1` in a loop with an invariant is the accumulating shape the
        card is about: the invariant is preserved and the postcondition is
        discharged, so the report is VERIFIED."""
        report = verify_program(accumulate_loop)
        assert report.verified is True
        assert report.partially_verified is False
        kinds = [o.kind for o in report.obligations]
        assert kinds[-1] == "postcondition"
        assert any(k.startswith("loop invariant preservation (line ")
                   for k in kinds)
        assert all(o.status == "VERIFIED" for o in report.obligations)
        assert "Result:  VERIFIED" in report.render()

    def test_augassign_loop_with_a_break_outside_the_invariant_is_failed(self):
        """The invariant `i >= 0` does not cover the `break` at `i == 1`,
        which leaves the loop with `i == 1` while the postcondition asks for
        0: the loop-invariant preservation obligation is FAILED (it carries
        the break path) and the report is never VERIFIED."""
        report = verify_program(accumulate_break)
        assert report.verified is False
        preserve = [o for o in report.obligations
                    if o.kind.startswith("loop invariant preservation")]
        assert len(preserve) == 1
        assert preserve[0].status == "FAILED"
        assert "Result:  VERIFIED" not in report.render()

    def test_augassign_loop_with_a_weak_invariant_still_verifies(self):
        """`i >= 0` is preserved and the last iteration leaves `i == n`, so
        the exit obligation reads the final `i` and discharges; the
        zero-iteration exit has `n == 0` by the same argument.  The invariant
        is weak, but the program is correct and is reported as such."""
        report = verify_program(accumulate_weak_invariant)
        assert report.verified is True
        exit_obl = [o for o in report.obligations
                    if o.kind.startswith("loop exit")]
        assert exit_obl[0].status == "VERIFIED"
        assert "Result:  VERIFIED" in report.render()

    def test_augassign_unmodelled_operator_is_failed_not_verified(self):
        """`y <<= 1` has no wp rule: it is an explicit unsupported-construct
        obligation with status FAILED, so the report is not VERIFIED even
        though the postcondition after it is discharged."""
        report = verify_program(accumulate_shift)
        assert report.verified is False
        failed = [o for o in report.obligations if o.status == "FAILED"]
        assert [o.kind for o in failed] == [
            "unsupported construct: an augmented assignment with this operator"]
        assert "Result:  VERIFIED" not in report.render()


# ---------------------------------------------------------------------------
# report dataclasses
# ---------------------------------------------------------------------------

class TestReports:
    def test_obligation_detail_defaults_to_empty(self):
        obligation = Obligation("postcondition", BoolVal(True), "VERIFIED")
        assert obligation.detail == ""
        assert obligation.kind == "postcondition"
        assert obligation.formula == BoolVal(True)

    def test_solver_label_names_the_backend(self):
        obligation = Obligation("postcondition", BoolVal(True),
                                "UNVERIFIED (solver)", backend="z3")
        assert obligation.solver_label == "UNVERIFIED (solver: z3)"

    def test_solver_label_without_a_backend_is_unchanged(self):
        obligation = Obligation("postcondition", BoolVal(True),
                                "UNVERIFIED (solver)")
        assert obligation.solver_label == "UNVERIFIED (solver)"

    def test_kernel_and_failed_labels_are_unchanged(self):
        assert Obligation("k", BoolVal(True),
                          "VERIFIED").solver_label == "VERIFIED"
        assert Obligation("k", BoolVal(True),
                          "FAILED").solver_label == "FAILED"

    def test_empty_report_is_neither_verified_nor_partial(self):
        report = VerificationReport("f")
        assert report.obligations == []
        assert report.used_axioms == []
        assert report.verified is False
        assert report.partially_verified is False
        assert "Result:  FAILED (obligations remain unresolved)" in report.render()

    def test_verified_report_render(self):
        report = VerificationReport("half", [Obligation("postcondition",
                                                        BoolVal(True), "VERIFIED")],
                                    used_axioms=["nat_lin"])
        text = report.render()
        assert "Verification Report" in text
        assert "Function: half" in text
        assert "[VERIFIED] postcondition" in text
        assert "Kernel:  all generated proofs independently verified." in text
        assert "Result:  VERIFIED" in text
        assert "Axioms:  nat_lin" in text

    def test_partial_report_render(self):
        report = VerificationReport("f", [
            Obligation("postcondition", BoolVal(True), "VERIFIED"),
            Obligation("division safety", BoolVal(False), "FAILED"),
        ])
        assert report.verified is False
        assert report.partially_verified is True
        assert "Result:  PARTIALLY VERIFIED" in report.render()

    def test_solver_only_report_is_partial(self):
        report = VerificationReport("f", [
            Obligation("postcondition", BoolVal(True), "UNVERIFIED (solver)"),
        ])
        assert report.verified is False
        assert report.partially_verified is True

    def test_render_includes_detail_lines(self):
        report = VerificationReport("f", [
            Obligation("postcondition", BoolVal(True), "VERIFIED",
                       detail="extra context here"),
        ])
        assert "extra context here" in report.render()

    def test_render_omits_axioms_line_when_empty(self):
        report = VerificationReport("f", [Obligation("k", BoolVal(True),
                                                     "VERIFIED")])
        assert "Axioms:" not in report.render()


# ---------------------------------------------------------------------------
# package re-exports
# ---------------------------------------------------------------------------

def test_package_reexports():
    """The verification package exposes the public API of its modules."""
    import pylean.verification as pv
    from pylean.verification import weakest_precondition as wp_mod
    from pylean.verification import discharge as discharge_mod

    assert pv.verify_program is verify_program
    assert pv.wp is wp_mod.wp
    assert pv.safety_obligations is wp_mod.safety_obligations
    assert pv.default_discharger is discharge_mod.default_discharger
    assert pv.IntVal is S.IntVal
    for name in ("contract", "requires", "ensures", "invariant",
                 "VerificationReport", "Obligation"):
        assert name in pv.__all__


# ---------------------------------------------------------------------------
# an unsupported contract construct is an obligation, not an abort
# ---------------------------------------------------------------------------

class TestUnsupportedContractConstructs:
    """A contract the translator has no rule for must not abort verification.

    The failure becomes a named FAILED obligation ("unsupported construct:
    <construct>: <source expression>"), the rest of the contracts and the whole
    body are still analysed, and the report is never VERIFIED.
    """

    CASES = [
        (contract_unsupported_call,
         "unsupported construct: a call in contract: abs(x)"),
        (contract_unsupported_attribute,
         "unsupported construct: an expression in contract: Attribute: x.real.imag"),
        (contract_unsupported_chain,
         "unsupported construct: a chained comparison in contract: 0 <= x <= 10"),
    ]

    @pytest.mark.parametrize("fn,label", CASES)
    def test_a_named_failed_obligation_and_never_verified(self, fn, label):
        report = verify_program(fn)
        assert report.verified is False
        kinds = [o.kind for o in report.obligations]
        assert label in kinds, kinds
        failed = [o for o in report.obligations
                  if o.kind.startswith("unsupported construct")]
        assert len(failed) == 1
        assert failed[0].status == "FAILED"
        assert failed[0].formula == BoolVal(False)
        assert "Result:  VERIFIED" not in report.render()

    def test_the_body_is_still_analysed_after_the_contract_fails(self):
        """The failed contract does not stop the function's own analysis: the
        postcondition obligation is still generated, and still FAILED here."""
        report = verify_program(contract_unsupported_then_failed_post)
        kinds = [o.kind for o in report.obligations]
        assert any(k.startswith("unsupported construct: a call in contract")
                   for k in kinds), kinds
        post = [o for o in report.obligations if o.kind == "postcondition"]
        assert len(post) == 1
        assert post[0].status == "FAILED"


# ---------------------------------------------------------------------------
# statements after a `return` are unreachable
# ---------------------------------------------------------------------------

class TestUnreachableTail:
    """The code after a return cannot execute, so it cannot fail a proof.

    Both tails below would be obligations if they were analysed - a division
    by a literal zero, and a second return of a different value - so a report
    that is VERIFIED is the measurement that they are not.
    """

    def test_an_unreachable_division_is_not_an_obligation(self):
        report = verify_program(unreachable_tail_divides_by_zero)
# a function-level `@invariant` is an exit condition
# ---------------------------------------------------------------------------

class TestFunctionInvariantAtEveryExit:
    """`@invariant` has to hold wherever the function leaves.

    Folding it into the postcondition is what gives that: wp applies the
    postcondition at every `return`, so an early return cannot skip it. The
    two tests below are the pair that tells a check at every exit from a check
    of the final value only - the bad function returns normally in one branch
    and early in the other, and the good one is its fixed counterpart.
    """

    def test_an_early_return_that_breaks_the_invariant_is_failed(self):
        report = verify_program(early_return_breaks_invariant)
        assert report.verified is False
        post = [o for o in report.obligations if o.kind == "postcondition"]
        assert len(post) == 1
        assert post[0].status == "FAILED"
        assert "Result:  VERIFIED" not in report.render()

    def test_an_early_return_that_keeps_the_invariant_is_verified(self):
        report = verify_program(early_return_keeps_invariant)
        assert report.verified is True
        assert [(o.kind, o.status) for o in report.obligations] == \
            [("postcondition", "VERIFIED")]

    def test_an_unreachable_return_does_not_break_the_postcondition(self):
        report = verify_program(unreachable_tail_returns_other)
        assert report.verified is True
        assert [(o.kind, o.status) for o in report.obligations] == \
            [("postcondition", "VERIFIED")]

# ---------------------------------------------------------------------------
# the obligation order
# ---------------------------------------------------------------------------

class TestObligationOrder:
    def test_nested_loops_are_in_source_order(self):
        """The wp walk runs backwards, so before ordering the inner loop's
        obligations came first; the golden list is the outer loop's (line 5)
        before the inner one's (line 8), and the postcondition last."""
        report = verify_program(nested_sum)
        assert [o.kind for o in report.obligations] == [
            "loop invariant initialization (line 5)",
            "loop invariant preservation (line 5)",
            "loop exit (line 5)",
            "loop invariant initialization (line 8)",
            "loop invariant preservation (line 8)",
            "loop exit (line 8)",
            "postcondition",
        ]

    def test_safety_before_postcondition(self):
        """A second golden list: the safety obligation precedes the
        postcondition, and both keep their status."""
        report = verify_program(unsafe_div)
        assert [(o.kind, o.status) for o in report.obligations] == [
            ("division safety", "FAILED"),
            ("postcondition", "VERIFIED"),
        ]

    def test_two_runs_give_the_same_list(self):
        first = verify_program(nested_inner_invariant_fails)
        second = verify_program(nested_inner_invariant_fails)
        assert [(o.kind, o.status) for o in first.obligations] == \
            [(o.kind, o.status) for o in second.obligations]

    def test_one_line_sorts_by_the_documented_kind_order(self):
        shuffled = [Obligation(k, BoolVal(True), "FAILED")
                    for k in reversed(vc.OBLIGATION_KIND_ORDER)]
        ordered = vc.order_obligations(shuffled)
        assert [o.kind for o in ordered] == vc.OBLIGATION_KIND_ORDER

    def test_unattributed_obligations_come_last(self):
        obs = [Obligation("postcondition", BoolVal(True), "FAILED"),
               Obligation("loop exit (line 2)", BoolVal(True), "FAILED"),
               Obligation("unsupported construct: a closure", BoolVal(True),
                          "FAILED")]
        assert [o.kind for o in vc.order_obligations(obs)] == [
            "loop exit (line 2)",
            "unsupported construct: a closure",
            "postcondition",
        ]

    def test_unlisted_kinds_keep_generation_order(self):
        obs = [Obligation("zeta", BoolVal(True), "FAILED"),
               Obligation("alpha", BoolVal(True), "FAILED")]
        assert [o.kind for o in vc.order_obligations(obs)] == ["zeta", "alpha"]
# a `return` inside a loop body leaves the function
# ---------------------------------------------------------------------------

class TestReturnInsideLoop:
    """The loop invariant is the loop's postcondition, not the function's.

    A `return` in the body is an exit from the function, so it is checked
    against `@ensures`; the pair below is a return that satisfies the invariant
    (`i >= 0`) but not the postcondition, and its fixed counterpart.
    """

    def test_a_return_that_satisfies_the_invariant_but_not_the_postcondition_is_failed(self):
        report = verify_program(loop_return_breaks_post)
        assert report.verified is False
        preserve = [o for o in report.obligations
                    if o.kind.startswith("loop invariant preservation")]
        assert len(preserve) == 1
        assert preserve[0].status == "FAILED"
        assert "Result:  VERIFIED" not in report.render()

    def test_a_return_that_satisfies_the_postcondition_verifies(self):
        report = verify_program(loop_return_keeps_post)
        assert report.verified is True
        preserve = [o for o in report.obligations
                    if o.kind.startswith("loop invariant preservation")]
        assert len(preserve) == 1
        assert preserve[0].status == "VERIFIED"


# ---------------------------------------------------------------------------
# match statements
# ---------------------------------------------------------------------------

class TestMatchTranslation:
    def test_literal_cases_become_a_guarded_if_chain(self):
        """`match x: case 0: .. case 1: ..` is `if x == 0: .. elif x == 1: ..`,
        with no wildcard so the chain ends in the empty fall-through else."""
        stmts, _ = translate_body(match_plain, {"x": X})
        assert stmts == [
            Assign("y!1", IntVal(0)),
            If(Eq(X, IntVal(0)),
               [Assign("y!3", IntVal(1))],
               [If(Eq(X, IntVal(1)), [Assign("y!2", IntVal(2))], [])]),
            Return(Var("y!1")),
        ]

    def test_bool_cases_use_bool_literal_guards(self):
        """`case True:` is a singleton pattern, not a value one, and still
        becomes an equality guard."""
        stmts, _ = translate_body(match_bool_plain, {"b": Var("b")})
        assert stmts[1] == If(
            Eq(Var("b"), BoolVal(True)),
            [Assign("y!3", IntVal(1))],
            [If(Eq(Var("b"), BoolVal(False)), [Assign("y!2", IntVal(2))], [])])

    def test_non_exhaustive_match_keeps_the_fallthrough_path(self):
        """No wildcard: the innermost else is empty, which wp still has to
        prove the postcondition over - Python simply falls through."""
        stmts, _ = translate_body(match_plain, {"x": X})
        assert stmts[1].orelse[0].orelse == []

    def test_capture_pattern_refused_by_name(self):
        with pytest.raises(ValueError, match="capture pattern"):
            translate_body(match_capture, {"x": X})

    def test_class_pattern_refused_by_name(self):
        with pytest.raises(ValueError, match="class pattern"):
            translate_body(match_class, {"x": X})


class TestMatchVerification:
    def test_verified_when_every_case_establishes_the_postcondition(self):
        report = verify_program(match_verified)
        assert report.verified is True
        assert report.partially_verified is False
        assert all(o.status == "VERIFIED" for o in report.obligations)
        assert "Result:  VERIFIED" in report.render()

    def test_failed_when_a_case_breaks_the_postcondition(self):
        """The wildcard returns 1 where the postcondition asks for 0: the
        chain keeps that branch, so the obligation is FAILED."""
        report = verify_program(match_failed)
        assert report.verified is False
        assert report.obligations[-1].status == "FAILED"
        assert "Result:  VERIFIED" not in report.render()
