"""Environment.copy() is independent of the original.

The CLI checks each file with a fresh or copied environment, so a copy that
shared a mutable inner structure would make a per-file check order-dependent:
a declaration added to the copy would appear in the original (and the other
way round).  The indexes the environment's performance card added - the
per-kind list and the cached sorted name list - are part of that state and are
covered here too.

The declarations themselves are shared on purpose: a Declaration is treated as
immutable once admitted, so the two environments may hold the same objects
while their maps, indexes and counters are their own.
"""

from pylean.kernel import Const, DeclarationKind, DefDecl, Environment

NAT = Const("Nat")
ZERO = Const("Nat.zero")


def _fill(env):
    """Two declarations, with the lazy caches populated before any copy."""
    env.add(DefDecl("a", (), NAT, ZERO))
    env.add(DefDecl("b", (), NAT, ZERO))
    assert env.decl_names() == ["a", "b"]
    assert [d.name for d in env.of_kind(DeclarationKind.DEF)] == ["a", "b"]


def _state(env):
    """Everything the card says a copy must not share."""
    return (
        env.find("a") is not None,
        env.has("a"),
        env.decl_names(),
        [d.name for d in env.of_kind(DeclarationKind.DEF)],
        env.version,
    )


def test_adding_to_the_copy_leaves_the_original():
    env = Environment()
    _fill(env)
    before = _state(env)
    clone = env.copy()
    clone.add(DefDecl("c", (), NAT, ZERO))
    assert _state(env) == before
    assert clone.has("c")
    assert clone.version == env.version + 1
    assert clone.decl_names() == ["a", "b", "c"]
    assert [d.name for d in clone.of_kind(DeclarationKind.DEF)] == [
        "a", "b", "c"]


def test_adding_to_the_original_leaves_the_copy():
    env = Environment()
    _fill(env)
    clone = env.copy()
    before = _state(clone)
    env.add(DefDecl("c", (), NAT, ZERO))
    assert _state(clone) == before
    assert not clone.has("c")
    assert env.decl_names() == ["a", "b", "c"]


def test_removing_from_the_copy_leaves_the_original():
    env = Environment()
    _fill(env)
    clone = env.copy()
    clone.remove("a")
    assert env.has("a")
    assert env.decl_names() == ["a", "b"]
    assert [d.name for d in env.of_kind(DeclarationKind.DEF)] == ["a", "b"]
    assert not clone.has("a")
    assert clone.decl_names() == ["b"]
    assert [d.name for d in clone.of_kind(DeclarationKind.DEF)] == ["b"]


def test_the_copy_has_its_own_name_cache_and_kind_index():
    """Both indexes are per-copy: changing one side never rewrites the
    other's cached answers."""
    env = Environment()
    _fill(env)
    clone = env.copy()
    clone.add(DefDecl("c", (), NAT, ZERO))
    assert env.decl_names() == ["a", "b"]
    assert clone.decl_names() == ["a", "b", "c"]
    env.remove("a")
    assert env.decl_names() == ["b"]
    assert clone.decl_names() == ["a", "b", "c"]
    assert [d.name for d in env.of_kind(DeclarationKind.DEF)] == ["b"]
    assert [d.name for d in clone.of_kind(DeclarationKind.DEF)] == [
        "a", "b", "c"]


def test_mutating_a_returned_list_does_not_change_the_environment():
    """The queries hand out copies: editing one cannot reach the store."""
    env = Environment()
    _fill(env)

    names = env.decl_names()
    names.append("junk")
    names.remove("a")
    assert env.decl_names() == ["a", "b"]

    by_kind = env.of_kind(DeclarationKind.DEF)
    by_kind.clear()
    assert [d.name for d in env.of_kind(DeclarationKind.DEF)] == ["a", "b"]

    lemmas = env.simp_lemmas()
    lemmas.append("junk")
    assert env.simp_lemmas() == []

    modules = env.modules()
    modules["junk"] = ["x"]
    assert env.modules() == {}
