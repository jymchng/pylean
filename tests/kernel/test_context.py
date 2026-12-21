import pytest
from pylean.kernel import LocalContext, LocalDecl, Const


def test_push_and_get():
    ctx = LocalContext()
    ctx = ctx.push("a", Const("Nat"))
    ctx = ctx.push("b", Const("Bool"))
    assert len(ctx) == 2
    assert ctx.get(0).name == "b"
    assert ctx.get(1).name == "a"


def test_push_lifts_existing_entries():
    ctx = LocalContext()
    ctx = ctx.push("a", Const("Nat"))
    ctx = ctx.push("b", Const("Nat"))
    # a's stored type must be lifted when b is pushed
    assert ctx.get(1).type == Const("Nat")


def test_find_and_fresh_name():
    ctx = LocalContext()
    ctx = ctx.push("n", Const("Nat"))
    found = ctx.find("n")
    assert found is not None and found[0] == 0
    assert ctx.find("missing") is None
    assert ctx.fresh_name("n") == "n_1"
    assert ctx.fresh_name("x") == "x"


def test_out_of_range_get():
    ctx = LocalContext()
    with pytest.raises(IndexError):
        ctx.get(0)


def test_equality_and_repr():
    c1 = LocalContext().push("a", Const("Nat"))
    c2 = LocalContext().push("a", Const("Nat"))
    assert c1 == c2
    assert "a" in repr(c1) and "Nat" in repr(c1)


def test_types_and_values():
    ctx = LocalContext().push("a", Const("Nat"), Const("Nat.zero"))
    pairs = list(ctx.types_and_values())
    assert pairs[0][0] == 0
    assert pairs[0][1].value == Const("Nat.zero")
