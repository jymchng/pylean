"""Nested inductives in the kernel: ``Tree`` with a ``List Tree`` or
``Option Tree`` field.

The classic nested inductive

    inductive Tree where
      | leaf : Tree
      | node : List Tree -> Tree

is **accepted** when the container is one the kernel maps: ``List`` and
``Option``.  The recursive occurrence sits inside another inductive's
argument, and the kernel maps the induction hypothesis through that
container's own recursor.  This file asserts the answer:

* the recursor's nested-field IH is a fold, stated by the recursor's TYPE
  (kernel-checked before installation):

      (__C : Sort u) -> (__f : (__h : Tree) -> motive __h -> __C -> __C)
                      -> (__z : __C) -> __C

* ``size`` reduces by definitional equality:
  ``size (node [child])`` and ``size (node (some child))`` are
  ``1 + size child``, while ``size (node [])`` and ``size (node none)`` are
  ``1``;
* the boundary is named: another container (``Vec Tree n``) is refused with a
  message saying which containers nest, a negative nested occurrence is still
  refused, and a nested member of a mutual block is refused too;
* a rejected declaration installs nothing.

The fold is the honest "map the recursive call through the container": for
``List``/``Option`` it hands the case a function that, given a result type
``C``, a step ``f`` and a starting value, folds ``f`` over every element with
its recursive result.  The containers are one table
(``_NESTED_CONTAINERS``); adding one is one entry plus its fold method.
"""

import pytest

from pylean.kernel import (
    App,
    Const,
    Converter,
    Environment,
    Lam,
    Pi,
    Sort,
    TypeChecker,
    Var,
    app_n,
    level_one,
)
from pylean.kernel.inductives import (
    PositiveOccurrenceError,
    declare_inductive,
)
from pylean.kernel.reduction import Reducer
from pylean.stdlib import build_stdlib

U = level_one()
TREE = Const("Tree")
NAT = Const("Nat")
ZERO = Const("Nat.zero")
SUCC = Const("Nat.succ")

FOLD = Pi("__C", Sort(U),
          Pi("__f", Pi("__h", TREE,
                       Pi("__ph", NAT,
                          Pi("__acc", Var(2), Var(3)))),
             Pi("__z", Var(1), Var(2))))


def _list(a):
    """``List a`` - the stdlib List is universe-polymorphic."""
    return App(Const("List", (U,)), a)


def _lnil(a):
    return App(Const("List.nil", (U,)), a)


def _lcons(a, head, tail):
    return app_n(Const("List.cons", (U,)), [a, head, tail])


def _option(a):
    return App(Const("Option"), a)


def _none(a):
    return App(Const("Option.none"), a)


def _some(a, x):
    return app_n(Const("Option.some"), [a, x])


def _declare_option(env):
    declare_inductive(
        env, "Option", (), params=[("A", Sort(U))], indices=[],
        ctors=[("Option.none", Pi("A", Sort(U), _option(Var(0)))),
               ("Option.some", Pi("A", Sort(U),
                                  Pi("a", Var(0), _option(Var(1)))))],
        sort=U)


def _declare_tree(env, field_ty):
    """Declare ``Tree`` with ``leaf`` and ``node : field_ty -> Tree``."""
    return declare_inductive(
        env, "Tree", (), [], [],
        [("Tree.leaf", TREE), ("Tree.node", Pi("children", field_ty, TREE))],
        U)


@pytest.fixture()
def env() -> Environment:
    env = build_stdlib()
    _declare_option(env)
    _declare_tree(env, _list(TREE))
    return env


@pytest.fixture()
def option_env() -> Environment:
    env = build_stdlib()
    _declare_option(env)
    _declare_tree(env, _option(TREE))
    return env


def _node(children):
    return App(Const("Tree.node"), children)


def _tree_rec(motive, case_leaf, case_node, major):
    return app_n(Const("Tree.rec", (U,)),
                 [motive, case_leaf, case_node, major])


def _size_setup(field_ty):
    """``size leaf = 1`` and ``size (node children) = 1 + sum of the sizes``."""
    motive = Lam("t", TREE, NAT)
    case_leaf = App(SUCC, ZERO)
    step = Lam("h", TREE, Lam("ph", NAT, Lam("acc", NAT,
                App(App(Const("Nat.add"), Var(1)), Var(0)))))
    case_node = Lam("children", field_ty,
                    Lam("ih", FOLD,
                        App(SUCC, app_n(Var(0), [NAT, step, ZERO]))))
    return motive, case_leaf, case_node


def _size(major, field_ty):
    return _tree_rec(*_size_setup(field_ty), major)


# ---------------------------------------------------------------------------
# the answer: accepted, with a mapped IH
# ---------------------------------------------------------------------------


def test_a_tree_with_a_list_tree_field_is_accepted(env):
    assert env.has("Tree")
    assert env.has("Tree.node")
    assert env.has("Tree.rec")


def test_a_tree_with_an_option_tree_field_is_accepted(option_env):
    assert option_env.has("Tree")
    assert option_env.has("Tree.node")
    assert option_env.has("Tree.rec")


def test_the_nested_ih_is_a_fold_through_list_rec(env):
    """The IH for ``children : List Tree`` has the mapped shape."""
    text = env.get("Tree.rec").type.to_string()
    assert ("(ih_children : (__C : Sort u) -> "
            "(__f : (__h : Tree) -> (__ph : (motive __h)) -> "
            "(__acc : __C) -> __C) -> (__z : __C) -> __C)") in text


def test_the_nested_ih_is_a_fold_through_option_rec(option_env):
    """The same mapped shape for ``children : Option Tree``."""
    text = option_env.get("Tree.rec").type.to_string()
    assert ("(ih_children : (__C : Sort u) -> "
            "(__f : (__h : Tree) -> (__ph : (motive __h)) -> "
            "(__acc : __C) -> __C) -> (__z : __C) -> __C)") in text


def test_size_reduces_on_a_singleton_list_node(env):
    """``size (node [child])`` is ``1 + size child``, by definitional equality."""
    child = Const("Tree.leaf")
    term = _size(_node(_lcons(TREE, child, _lnil(TREE))), _list(TREE))
    assert TypeChecker(env).infer(term) == NAT
    conv = Converter(env)
    assert conv.is_def_eq(term, App(SUCC, _size(child, _list(TREE))))
    assert not conv.is_def_eq(term, _size(child, _list(TREE)))
    # the iota result is well-typed, not merely convertible
    assert TypeChecker(env).infer(Reducer(env).nf(term)) == NAT


def test_size_reduces_on_an_empty_list_node(env):
    term = _size(_node(_lnil(TREE)), _list(TREE))
    assert TypeChecker(env).infer(term) == NAT
    assert Converter(env).is_def_eq(term, App(SUCC, ZERO))


def test_size_reduces_on_a_some_option_node(option_env):
    """``size (node (some child))`` is ``1 + size child``."""
    child = Const("Tree.leaf")
    term = _size(_node(_some(TREE, child)), _option(TREE))
    assert TypeChecker(option_env).infer(term) == NAT
    conv = Converter(option_env)
    assert conv.is_def_eq(term, App(SUCC, _size(child, _option(TREE))))
    assert not conv.is_def_eq(term, _size(child, _option(TREE)))
    assert TypeChecker(option_env).infer(Reducer(option_env).nf(term)) == NAT


def test_size_reduces_on_a_none_option_node(option_env):
    term = _size(_node(_none(TREE)), _option(TREE))
    assert TypeChecker(option_env).infer(term) == NAT
    assert Converter(option_env).is_def_eq(term, App(SUCC, ZERO))


# ---------------------------------------------------------------------------
# the boundary and the controls
# ---------------------------------------------------------------------------


def test_a_list_of_nat_field_is_accepted(env):
    """The nesting rule is about the recursive occurrence, not about List."""
    declare_inductive(
        env, "Wrap", (), [], [],
        [("Wrap.leaf", Const("Wrap")),
         ("Wrap.node", Pi("children", _list(NAT), Const("Wrap")))],
        U)
    assert env.has("Wrap.rec")


def test_a_direct_recursive_field_is_accepted(env):
    declare_inductive(
        env, "Direct", (), [], [],
        [("Direct.leaf", Const("Direct")),
         ("Direct.node", Pi("children", Const("Direct"),
                            Const("Direct")))],
        U)
    assert env.has("Direct.rec")


def test_a_parameterised_container_is_refused_by_name():
    """``Vec Tree n`` is not mapped: the message names the containers that
    are, and the declaration installs nothing."""
    env = build_stdlib()
    declare_inductive(
        env, "Vec", (), params=[("A", Sort(U))], indices=[("n", NAT)],
        ctors=[
            ("Vec.nil", Pi("A", Sort(U),
                           app_n(Const("Vec"), [Var(0), ZERO]))),
            ("Vec.cons", Pi("A", Sort(U),
                            Pi("n", NAT,
                               Pi("a", Var(1),
                                  Pi("v", app_n(Const("Vec"),
                                                [Var(2), Var(1)]),
                                     app_n(Const("Vec"),
                                           [Var(3), App(SUCC, Var(2))]))))))],
        sort=U)
    before = set(env.decl_names())
    with pytest.raises(PositiveOccurrenceError) as exc:
        _declare_tree(env, app_n(Const("Vec"), [TREE, ZERO]))
    assert "only List and Option nest" in exc.value.message
    assert "Vec" in exc.value.message
    assert "index is not remapped through the fold" in exc.value.message
    assert set(env.decl_names()) == before


def test_a_negative_nested_occurrence_is_rejected():
    """``(Tree -> Nat) -> Tree``: the recursive occurrence is in a domain."""
    env = build_stdlib()
    with pytest.raises(PositiveOccurrenceError) as exc:
        _declare_tree(env, Pi("f", Pi("x", TREE, NAT), TREE))
    assert "not strictly positive" in exc.value.message


def test_a_nested_mutual_member_is_rejected(env):
    """The mutual principle gives an IH only for direct member occurrences."""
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
    assert "mutual block" in exc.value.message



def test_the_direct_field_gets_the_plain_induction_hypothesis():
    """The recursor argument for a direct field, pinned exactly.

    The IH is the motive at the field itself - no mapping, no container - which
    is the shape a nested field does not have.
    """
    env = build_stdlib()
    declare_inductive(
        env, "Tree", (), [], [],
        [("Tree.leaf", TREE), ("Tree.node", Pi("t", TREE, TREE))],
        U)
    text = env.get("Tree.rec").type.to_string()
    assert ("(case_node : (t : Tree) -> (ih_t : (motive t)) -> "
            "(motive (Tree.node t)))") in text


def test_a_container_of_a_non_recursive_type_is_an_ordinary_argument():
    """`List Nat` is a field, but Nat is not the inductive: no IH is built.

    This is the other side of the rule - a container is not what decides the
    IH, the occurrence of the inductive inside it is - and the pinned string
    shows there is no `ih_` binder at all.
    """
    env = build_stdlib()
    declare_inductive(
        env, "Tree", (), [], [],
        [("Tree.leaf", TREE), ("Tree.node", Pi("children", _list(NAT), TREE))],
        U)
    text = env.get("Tree.rec").type.to_string()
    assert ("(case_node : (children : ({List 1} Nat)) -> "
            "(motive (Tree.node children)))") in text
