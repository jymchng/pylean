"""A data-structure invariant: a stack/bounded buffer modelled by its size.

What it demonstrates
--------------------
* ``@invariant`` records a predicate that must hold of the data structure
  (here: the buffer size is never negative).  It is stored on the function
  (``__pylean_invariant__``) together with the other contracts.
* ``push`` and ``pop`` are ordinary Python functions whose contracts talk
  about the *bounded buffer* abstractly: capacity is an upper bound, size is
  a non-negative integer, and the operations change it by exactly one.
  Their postconditions are identities after substitution, so they verify.
* ``bounded_fill`` shows the loop-side story: the capacity invariant is
  written as loop comments and the obligations are generated.  The
  discharger follows the linear consequences of the path condition, so
  the preservation, termination and postcondition obligations are all
  VERIFIED rather than assumed.

Expected outcome
----------------
push/pop/size and the bounded_fill loop report ``Result:  VERIFIED``;
exits 0.
"""

from pylean.verification import (contract, ensures, invariant, requires,
                                 verify_program)


@contract
@requires(lambda size: size >= 0)
@requires(lambda cap: size <= cap)
@invariant(lambda size: size >= 0)
@ensures(lambda size, cap, result: result == size + 1)
def push(size: int, cap: int) -> int:
    new_size = size + 1
    return new_size


@contract
@requires(lambda size: size >= 0)
@invariant(lambda size: size >= 0)
@ensures(lambda size, result: result == size - 1)
def pop(size: int) -> int:
    new_size = size - 1
    return new_size


@contract
@requires(lambda size: size >= 0)
@requires(lambda cap: size <= cap)
@invariant(lambda size: size >= 0)
@ensures(lambda size, cap, result: result == size)
def buffer_size(size: int, cap: int) -> int:
    return size


@contract
@requires(lambda cap: cap >= 0)
def bounded_fill(cap: int) -> int:
    size = 0
    # invariant: size >= 0
    # invariant: size <= cap
    # variant: cap - size
    while size < cap:
        size = size + 1
    return size


for fn in (push, pop, buffer_size):
    report = verify_program(fn)
    print(report.render())
    print()
    assert report.verified

# @invariant predicates are recorded on the function object:
print("push invariants recorded:", len(push.__pylean_invariant__))

loop_report = verify_program(bounded_fill)
print(loop_report.render())
print()
assert loop_report.verified
