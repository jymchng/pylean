"""The golden verification program: every modelled statement form, composed.

This module is imported by ``test_golden_program.py``, which verifies it and
keeps it in step with the front end's supported statement set - it is a
fixture, not a test (its name does not start with ``test_``).

``golden`` is a real function with a true contract that uses every statement
form ``vc_generator`` translates, nested the way real code nests them: an
``if``/``else`` with ``break`` and ``continue`` inside a ``while`` with an
``else`` clause, a ``for`` over ``range`` with an augmented assignment, a
``match`` over a literal and a wildcard, a ``try``/``except
ZeroDivisionError``, an ``assert`` and a ``return``.

``companion`` is the same program with one line changed - the return value is
one less - so exactly one obligation (the postcondition) fails.  The test
asserts which one by name.
"""

from pylean.verification import contract, ensures, requires


@contract
@requires(lambda n: n >= 0)
@requires(lambda d: d > 0)
@ensures(lambda result: result >= 0)
def golden(n: int, d: int) -> int:
    total = 0
    i = 0
    # invariant: i >= 0
    # invariant: total >= 0
    while i < n:
        i = i + 1
        assert i >= 1
        total = total + i
        if total > 100:
            break
        else:
            continue
    else:
        total = total + 0
    # invariant: total >= 0
    for k in range(n):
        total += k
    match n:
        case 0:
            total = total + 0
        case _:
            total = total + 1
    try:
        total = total // d
    except ZeroDivisionError:
        total = 0
    assert total >= 0
    if d <= 0:
        raise ValueError("d must be positive")
    print(total)
    return total


@contract
@requires(lambda n: n >= 0)
@requires(lambda d: d > 0)
@ensures(lambda result: result >= 0)
def companion(n: int, d: int) -> int:
    total = 0
    i = 0
    # invariant: i >= 0
    # invariant: total >= 0
    while i < n:
        i = i + 1
        assert i >= 1
        total = total + i
        if total > 100:
            break
        else:
            continue
    else:
        total = total + 0
    # invariant: total >= 0
    for k in range(n):
        total += k
    match n:
        case 0:
            total = total + 0
        case _:
            total = total + 1
    try:
        total = total // d
    except ZeroDivisionError:
        total = 0
    assert total >= 0
    if d <= 0:
        raise ValueError("d must be positive")
    print(total)
    return total - 1
