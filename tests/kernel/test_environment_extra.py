"""Additional environment tests: the parts of
:mod:`pylean.kernel.environment` not exercised by the main kernel suite
(representation helpers, simp-lemma/module bookkeeping, version counters,
dependency analysis and copying).
"""

import pytest

from pylean.kernel import (
    AxiomDecl,
    App,
    Const,
    ConstructorDecl,
    Declaration,
    DeclarationKind,
    DefDecl,
    Environment,
    InductiveDecl,
    KernelError,
    Pi,
    RecursorDecl,
    Sort,
    TheoremDecl,
    Var,
    level_zero,
)
from pylean.stdlib import build_stdlib

Nat = Const("Nat")
ZERO = Const("Nat.zero")
SUCC = Const("Nat.succ")


# ---------------------------------------------------------------------------
# declarations: repr and constructor metadata
# ---------------------------------------------------------------------------

def test_declaration_repr_by_kind():
    """__repr__ renders the kind value and the name."""
    assert repr(DefDecl("d", (), Nat, ZERO)) == "def(d)"
    assert repr(TheoremDecl("t", (), Nat, ZERO)) == "theorem(t)"
    assert repr(AxiomDecl("a", (), Nat)) == "axiom(a)"
    assert repr(ConstructorDecl("c", (), Nat, "Nat", 0)) == "constructor(c)"
    assert repr(InductiveDecl("i", (), Sort(level_zero()), 0, 0, (), False,
                              False)) == "inductive(i)"
    assert repr(RecursorDecl("r", (), Nat, "Nat", 0, 0, 1, 1, 0)) == \
        "recursor(r)"


def test_declaration_base_stores_name_levels_type():
    """The Declaration base class records name, levels and type."""
    d = Declaration("x", ("u", "v"), Nat)
    assert d.name == "x"
    assert d.levels == ("u", "v")
    assert d.type is Nat


def test_constructor_decl_field_count():
    """field_count walks the Pi telescope of the stored type."""
    ctor = ConstructorDecl("pair", (), Pi("n", Nat, Pi("m", Nat, Nat)),
                           "Nat", 0)
    assert ctor.field_count() == 2
    assert ctor.index == 0
    assert ctor.induct == "Nat"
    ctor0 = ConstructorDecl("leaf", (), Nat, "Nat", 1)
    assert ctor0.field_count() == 0


def test_constructor_decl_recursive_fields_default_empty():
    ctor = ConstructorDecl("succ", (), Pi("n", Nat, Nat), "Nat", 1,
                           recursive_fields=(0,))
    assert ctor.recursive_fields == (0,)


# ---------------------------------------------------------------------------
# version counter
# ---------------------------------------------------------------------------

def test_version_counts_adds_and_removes():
    env = Environment()
    assert env.version == 0
    d1 = env.add(DefDecl("a", (), Nat, ZERO))
    assert env.version == 1
    env.add(DefDecl("b", (), Nat, ZERO))
    assert env.version == 2
    env.remove("a")
    assert env.version == 3
    # removing an unknown name is a no-op that keeps the version
    env.remove("ghost")
    assert env.version == 3
    assert not env.has("a")
    assert env.has("b")


def test_failed_add_does_not_bump_version():
    env = Environment()
    env.add(DefDecl("a", (), Nat, ZERO))
    v = env.version
    with pytest.raises(KernelError):
        env.add(TheoremDecl("a", (), Nat, ZERO))
    assert env.version == v


# ---------------------------------------------------------------------------
# importing a declaration: idempotent for the same one, a named clash otherwise
# ---------------------------------------------------------------------------

def test_importing_the_same_declaration_twice_is_idempotent():
    """A second import of an identical declaration changes nothing."""
    env = Environment()
    first = env.add(DefDecl("a", (), Nat, ZERO))
    v = env.version
    # a fresh object with the same class, levels, type and value
    second = env.add(DefDecl("a", (), Nat, ZERO))
    assert second is first                  # the stored declaration comes back
    assert env.get("a") is first            # lookup result unchanged
    assert env.version == v                # no new version
    assert env.decl_names() == ["a"]


def test_importing_a_clashing_kind_raises_kernel_error():
    """A different declaration under an existing name names both."""
    env = Environment()
    env.add(DefDecl("a", (), Nat, ZERO))
    with pytest.raises(KernelError) as exc:
        env.add(TheoremDecl("a", (), Pi("n", Nat, Nat), SUCC))
    assert str(exc.value) == (
        "name clash for declaration `a`: the environment already holds "
        "def(a) of type Nat; the import declares theorem(a) of type "
        "(n : Nat) -> Nat")
    assert exc.value.render() == (
        "KERNEL ERROR (scope): " + str(exc.value))


def test_importing_a_different_value_raises_kernel_error():
    """The same name, class, levels and type are not enough: the value is
    part of the declaration."""
    env = Environment()
    env.add(DefDecl("a", (), Nat, ZERO))
    with pytest.raises(KernelError) as exc:
        env.add(DefDecl("a", (), Nat, SUCC))
    assert str(exc.value) == (
        "name clash for declaration `a`: the environment already holds "
        "def(a) of type Nat; the import declares def(a) of type Nat "
        "(same type, different value)")


def test_importing_the_same_axiom_twice_is_idempotent():
    """An axiom has no value; its comment is metadata, not identity."""
    env = Environment()
    first = env.add(AxiomDecl("ax", (), Nat, comment="one"))
    second = env.add(AxiomDecl("ax", (), Nat, comment="two"))
    assert second is first
    assert env.version == 1


def test_lookup_sees_an_added_declaration():
    """The indexes the queries read stay correct after an add."""
    env = Environment()
    assert env.find("a") is None
    assert not env.has("a")
    assert env.decl_names() == []
    assert env.of_kind(DeclarationKind.DEF) == []
    d = env.add(DefDecl("a", (), Nat, ZERO))
    assert env.find("a") is d
    assert env.has("a")
    assert env.get("a") is d
    assert env.decl_names() == ["a"]
    assert env.of_kind(DeclarationKind.DEF) == [d]
    assert env.of_kind(DeclarationKind.THEOREM) == []


def test_lookup_is_unchanged_by_an_idempotent_import():
    """The idempotent add leaves every query exactly as it was."""
    env = Environment()
    d = env.add(DefDecl("a", (), Nat, ZERO))
    env.add(DefDecl("b", (), Nat, ZERO))
    names = env.decl_names()
    by_kind = env.of_kind(DeclarationKind.DEF)
    v = env.version
    assert env.add(DefDecl("a", (), Nat, ZERO)) is d
    assert env.version == v
    assert env.find("a") is d
    assert env.decl_names() == names
    assert env.of_kind(DeclarationKind.DEF) == by_kind


def test_lookup_after_remove():
    """A removed declaration disappears from every query."""
    env = Environment()
    a = env.add(DefDecl("a", (), Nat, ZERO))
    b = env.add(DefDecl("b", (), Nat, ZERO))
    assert env.decl_names() == ["a", "b"]
    env.remove("a")
    assert env.find("a") is None
    assert not env.has("a")
    assert env.decl_names() == ["b"]
    assert env.of_kind(DeclarationKind.DEF) == [b]
    # re-adding the name goes to the end, like the dict it is stored in
    env.add(a)
    assert env.decl_names() == ["a", "b"]
    assert env.of_kind(DeclarationKind.DEF) == [b, a]


def test_a_copy_has_its_own_indexes():
    """Mutating a copy leaves the original's queries alone."""
    env = Environment()
    env.add(DefDecl("a", (), Nat, ZERO))
    clone = env.copy()
    clone.add(DefDecl("b", (), Nat, ZERO))
    clone.remove("a")
    assert env.decl_names() == ["a"]
    assert clone.decl_names() == ["b"]
    assert [x.name for x in env.of_kind(DeclarationKind.DEF)] == ["a"]
    assert [x.name for x in clone.of_kind(DeclarationKind.DEF)] == ["b"]


# ---------------------------------------------------------------------------
# queries
# ---------------------------------------------------------------------------

def test_get_unknown_constant_raises_key_error():
    env = Environment()
    with pytest.raises(KeyError, match="unknown constant"):
        env.get("ghost")


def test_find_returns_none_for_unknown():
    env = Environment()
    assert env.find("ghost") is None
    assert not env.has("ghost")


def test_decl_names_is_sorted():
    env = Environment()
    env.add(DefDecl("b", (), Nat, ZERO))
    env.add(DefDecl("a", (), Nat, ZERO))
    assert env.decl_names() == ["a", "b"]


def test_of_kind_filters_by_declaration_kind(stdlib_env):
    """of_kind selects declarations by their DeclarationKind."""
    axioms = stdlib_env.of_kind(DeclarationKind.AXIOM)
    assert axioms == []            # the stdlib is axiom-free
    # the stdlib contains inductives, constructors and recursors
    assert stdlib_env.of_kind(DeclarationKind.INDUCTIVE)
    assert stdlib_env.of_kind(DeclarationKind.RECURSOR)
    assert stdlib_env.of_kind(DeclarationKind.CONSTRUCTOR)

    ax = stdlib_env.add(AxiomDecl("extra_ax", (), Nat))
    assert stdlib_env.of_kind(DeclarationKind.AXIOM) == [ax]


def test_declaration_kind_values():
    """All six kinds exist with their documented values."""
    expected = {"DEF": "def", "THEOREM": "theorem", "AXIOM": "axiom",
                "INDUCTIVE": "inductive", "CONSTRUCTOR": "constructor",
                "RECURSOR": "recursor"}
    assert {k.name: k.value for k in DeclarationKind} == expected


# ---------------------------------------------------------------------------
# simp lemmas
# ---------------------------------------------------------------------------

def test_simp_lemma_bookkeeping():
    env = Environment()
    env.add(DefDecl("s", (), Nat, ZERO))
    assert env.simp_lemmas() == []
    assert not env.is_simp_lemma("s")

    env.add_simp_lemma("s")
    assert env.is_simp_lemma("s")
    assert env.simp_lemmas() == ["s"]

    # marking twice keeps a single entry
    env.add_simp_lemma("s")
    assert env.simp_lemmas() == ["s"]

    # unknown declarations cannot be marked
    with pytest.raises(KeyError, match="simp"):
        env.add_simp_lemma("ghost")

    # the returned list is a copy
    returned = env.simp_lemmas()
    returned.append("junk")
    assert env.simp_lemmas() == ["s"]


# ---------------------------------------------------------------------------
# modules
# ---------------------------------------------------------------------------

def test_module_bookkeeping():
    """Modules are recorded under their name; re-registration fails."""
    env = Environment()
    env.add_module("mymod", ["a", "b"])
    assert env.modules() == {"mymod": ["a", "b"]}

    with pytest.raises(ValueError, match="duplicate module"):
        env.add_module("mymod", [])

    # modules() returns a fresh dict (new keys do not leak back into the
    # environment; note the value lists themselves are shared)
    assert env.modules() is not env.modules()
    snapshot = env.modules()
    snapshot["other"] = []
    assert env.modules() == {"mymod": ["a", "b"]}


# ---------------------------------------------------------------------------
# collect_consts
# ---------------------------------------------------------------------------

def test_collect_consts_reports_all_constants():
    """Every constant occurring anywhere in the term is reported."""
    env = Environment()
    e = App(Const("Nat.succ"), App(Const("Nat.add"), ZERO))
    assert set(env.collect_consts(e)) == {"Nat.succ", "Nat.add", "Nat.zero"}


def test_collect_consts_deduplicates():
    """A constant occurring several times is reported once."""
    env = Environment()
    e = App(App(Const("Nat"), Const("Nat")), Const("Nat"))
    assert env.collect_consts(e) == ["Nat"]


def test_collect_consts_traversal_order():
    """Siblings are visited right-to-left (LIFO work stack)."""
    env = Environment()
    e = App(Const("A"), Const("B"))
    assert env.collect_consts(e) == ["B", "A"]
    nested = App(Const("A"), App(Const("B"), Const("C")))
    assert env.collect_consts(nested) == ["C", "B", "A"]


def test_collect_consts_without_constants():
    env = Environment()
    assert env.collect_consts(Sort(level_zero())) == []
    assert env.collect_consts(Var(0)) == []
    e = Pi("x", Nat, App(Var(0), Const("c")))
    assert env.collect_consts(e) == ["c", "Nat"]


# ---------------------------------------------------------------------------
# direct and transitive dependencies
# ---------------------------------------------------------------------------

def test_direct_dependencies_of_constructors_and_inductives(stdlib_env):
    """Constructors depend on the inductive; the inductive on nothing."""
    assert stdlib_env.direct_dependencies("Nat.zero") == ["Nat"]
    assert stdlib_env.direct_dependencies("Nat") == []


def test_direct_dependencies_of_axioms_have_no_value(stdlib_env):
    """Axioms carry no value, so only the type contributes."""
    stdlib_env.add(AxiomDecl("extra_ax", (), Pi("n", Nat, Nat)))
    assert stdlib_env.direct_dependencies("extra_ax") == ["Nat"]


def test_transitive_dependencies_is_the_full_closure(stdlib_env):
    """Nat.add depends on the recursor, both constructors and Nat."""
    deps = stdlib_env.transitive_dependencies("Nat.add")
    assert set(deps) == {"Nat", "Nat.rec", "Nat.succ", "Nat.zero"}
    assert "Nat.add" not in deps
    assert len(deps) == len(set(deps))          # no duplicates
    assert all(stdlib_env.has(d) for d in deps)  # all declared


def test_transitive_dependencies_of_a_dependency_free_decl(stdlib_env):
    assert stdlib_env.transitive_dependencies("Nat") == []


def test_transitive_axioms_is_the_logical_footprint(stdlib_env):
    """Only axioms appear in the footprint of a theorem."""
    env = build_stdlib()
    t1 = TheoremDecl("dep_thm1", (), Nat, Const("dep_ax"))
    env.add(AxiomDecl("dep_ax", (), Nat))
    env.add(t1)
    env.add(TheoremDecl("dep_thm2", (), Nat, Const("dep_thm1")))

    assert env.transitive_axioms("dep_thm2") == ["dep_ax"]
    assert env.transitive_axioms("dep_thm1") == ["dep_ax"]
    assert env.transitive_axioms("dep_ax") == ["dep_ax"]
    # the arithmetic library introduces no axioms
    assert env.transitive_axioms("Nat.add") == []


# ---------------------------------------------------------------------------
# copy
# ---------------------------------------------------------------------------

def test_copy_is_independent(stdlib_env):
    """Mutating a copy never affects the original and vice versa."""
    env = build_stdlib()
    env.add_simp_lemma("add_zero")
    env.add_module("orig_mod", ["Nat.add"])
    version = env.version

    clone = env.copy()
    assert clone.version == version
    assert clone.has("Nat.add")
    assert clone.simp_lemmas() == ["add_zero"]
    assert clone.modules() == {"orig_mod": ["Nat.add"]}

    # new declaration in the clone only
    clone.add(DefDecl("only_in_clone", (), Nat, ZERO))
    assert clone.has("only_in_clone")
    assert not env.has("only_in_clone")
    assert clone.version == version + 1
    assert env.version == version

    # new declaration in the original only
    env.add(DefDecl("only_in_orig", (), Nat, ZERO))
    assert not clone.has("only_in_orig")

    # simp lemma and module additions are not shared either
    clone.add_simp_lemma("Nat.le.refl")
    clone.add_module("clone_mod", ["Nat.zero"])
    assert "Nat.le.refl" not in env.simp_lemmas()
    assert "clone_mod" not in env.modules()
