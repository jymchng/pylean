"""Nested inductives in the kernel: ``Tree`` with a ``List Tree`` field.

The question is what the trusted core does with the classic nested inductive

    inductive Tree where
      | leaf : Tree
      | node : List Tree -> Tree

where the recursive occurrence sits inside another inductive's argument.
The answer is **rejected**, and this file pins it rather than leaving it
implicit:

* ``Tree.node : List Tree -> Tree`` raises ``PositiveOccurrenceError`` with
  the kernel's message ``constructor Tree.node: recursive occurrence of Tree
  in field 'children' is not strictly positive``, and nothing of the
  declaration is left in the environment;
* the rejection is not about ``List`` as a field: ``List Nat -> Tree`` is
  accepted (``Tree`` does not occur), and neither is it about recursion:
  a direct ``Tree -> Tree`` field is accepted;
* a *negative* nested occurrence (``(Tree -> Nat) -> Tree``) is rejected too -
  the check is conservative on nesting, not a sign analysis of the nested
  occurrence.

The reason is that the kernel builds an induction hypothesis only for a
direct occurrence of a member applied to its own parameters (indexed and
mutual blocks included).  For a nested occurrence the IH would have to be a
map over the container (``List.map`` with the recursive call), which the
recursor generator does not construct; refusing is the honest answer rather
than generating an eliminator that does not compute.  ``docs/ARCHITECTURE.md``
records the same answer.
"""

import pytest

from pylean.kernel import (
    App,
    Const,
    Environment,
    Pi,
    level_one,
)
from pylean.kernel.inductives import (
    PositiveOccurrenceError,
    declare_inductive,
)
from pylean.stdlib import build_stdlib

U = level_one()
TREE = Const("Tree")
NAT = Const("Nat")


def _list(a):
    """``List a`` - the stdlib List is universe-polymorphic."""
    return App(Const("List", (U,)), a)


def _declare_tree(env, field_ty):
    """Declare ``Tree`` with ``leaf`` and ``node : field_ty -> Tree``."""
    return declare_inductive(
        env, "Tree", (), [], [],
        [("Tree.leaf", TREE), ("Tree.node", Pi("children", field_ty, TREE))],
        U)


@pytest.fixture()
def env() -> Environment:
    return build_stdlib()


def test_a_tree_with_a_list_tree_field_is_rejected(env):
    """The answer: a positive nested occurrence is refused by name."""
    before = set(env.decl_names())
    with pytest.raises(PositiveOccurrenceError) as exc:
        _declare_tree(env, _list(TREE))
    assert exc.value.message == (
        "constructor Tree.node: recursive occurrence of Tree in field "
        "'children' is not strictly positive")
    # fail closed: the header, constructor and recursor are all rolled back
    assert set(env.decl_names()) == before


def test_a_list_of_nat_field_is_accepted(env):
    """The rejection is about the recursive occurrence, not about List."""
    declare_inductive(
        env, "Tree", (), [], [],
        [("Tree.leaf", TREE), ("Tree.node", Pi("children", _list(NAT), TREE))],
        U)
    assert env.has("Tree")
    assert env.has("Tree.rec")


def test_a_direct_recursive_field_is_accepted(env):
    """The same constructor shape with a direct occurrence is fine."""
    declare_inductive(
        env, "Tree", (), [], [],
        [("Tree.leaf", TREE), ("Tree.node", Pi("children", TREE, TREE))],
        U)
    assert env.has("Tree.rec")


def test_a_negative_nested_occurrence_is_rejected_too(env):
    """``(Tree -> Nat) -> Tree``: the nested occurrence is in a domain."""
    field_ty = Pi("f", Pi("x", TREE, NAT), TREE)
    with pytest.raises(PositiveOccurrenceError) as exc:
        _declare_tree(env, field_ty)
    assert "not strictly positive" in exc.value.message


def test_a_nested_mutual_member_is_rejected_too(env):
    """Nesting another member of a mutual block is the same conservative
    limit: ``Even.node : List Odd -> Even`` is refused."""
    from pylean.kernel.inductives import (
        MutualInductive,
        declare_mutual_inductives,
    )

    even = Const("Even")
    odd = Const("Odd")
    with pytest.raises(PositiveOccurrenceError) as exc:
        declare_mutual_inductives(env, [
            MutualInductive(
                "Even",
                [("Even.zero", even),
                 ("Even.node", Pi("children", _list(odd), even))], U),
            MutualInductive("Odd", [("Odd.succ", Pi("e", even, odd))], U),
        ])
    assert "not strictly positive" in exc.value.message


def test_the_direct_field_gets_the_plain_induction_hypothesis(env):
    """The recursor argument for a direct field, pinned exactly.

    The IH is the motive at the field itself - no mapping, no container - which
    is the shape a nested field cannot have.
    """
    declare_inductive(
        env, "Tree", (), [], [],
        [("Tree.leaf", TREE), ("Tree.node", Pi("t", TREE, TREE))],
        U)
    text = env.get("Tree.rec").type.to_string()
    assert ("(case_node : (t : Tree) -> (ih_t : (motive t)) -> "
            "(motive (Tree.node t)))") in text


def test_a_container_of_a_non_recursive_type_is_an_ordinary_argument(env):
    """`List Nat` is a field, but Nat is not the inductive: no IH is built.

    This is the other side of the rule - a container is not what decides the
    IH, the occurrence of the inductive inside it is - and the pinned string
    shows there is no `ih_` binder at all.
    """
    declare_inductive(
        env, "Tree", (), [], [],
        [("Tree.leaf", TREE), ("Tree.node", Pi("children", _list(NAT), TREE))],
        U)
    text = env.get("Tree.rec").type.to_string()
    assert ("(case_node : (children : ({List 1} Nat)) -> "
            "(motive (Tree.node children)))") in text
