import pytest
from pylean.kernel import (
    Environment, Sort, Const, App, Lam, Pi, Var, level_zero, level_one,
    level_param, declare_inductive, declare_empty, KernelError,
    PositiveOccurrenceError, TypeChecker, BinderInfo, app_n,
)
from pylean.logic.named import nvar, nconst, nlam, npi, napp, ntelescope, to_de_brujin, NSort


def _nat(env):
    Nat = nconst("Nat")
    succ = ntelescope([("n", Nat, BinderInfo.DEFAULT)], Nat)
    return declare_inductive(env, "Nat", (), [], [],
                             [("Nat.zero", to_de_brujin(Nat, [])),
                              ("Nat.succ", to_de_brujin(succ, []))],
                             level_one())


def _maybe(env):
    """A real type-parameterised container,  Maybe : Type -> Type.

    Declared here rather than borrowed from the standard library so a nested
    occurrence is spelled `Maybe T` against a genuine inductive, in a test
    that stays self-contained.
    """
    u = level_one()
    A = Sort(u)
    none = Pi("A", A, App(Const("Maybe"), Var(0)))
    some = Pi("A", A, Pi("a", Var(0), App(Const("Maybe"), Var(1))))
    return declare_inductive(env, "Maybe", (), [("A", A)], [],
                            [("Maybe.none", none), ("Maybe.some", some)], u)


def test_nat_declaration():
    env = Environment()
    decl = _nat(env)
    assert decl.ctors == ("Nat.zero", "Nat.succ")
    assert not decl.is_prop
    assert decl.large_elim
    assert env.has("Nat.rec")


def test_recursor_type_well_formed():
    env = Environment()
    _nat(env)
    tc = TypeChecker(env)
    tc.ensure_type(env.get("Nat.rec").type)


def test_duplicate_inductive_rejected():
    env = Environment()
    _nat(env)
    with pytest.raises(KernelError):
        _nat(env)


def test_negative_occurrence_rejected():
    """An occurrence in the *domain* of a function-typed field is negative.

    `Bad.mk : (Bad -> Nat) -> Bad` stores one function whose *domain* is the
    inductive, which would let a proof build a non-well-founded value, so the
    kernel rejects it by message.
    """
    env = Environment()
    _nat(env)
    Nat = Const("Nat")
    bad = Pi("f", Pi("x", Const("Bad"), Nat), Const("Bad"))
    with pytest.raises(PositiveOccurrenceError) as excinfo:
        declare_inductive(env, "Bad", (), [], [], [("Bad.mk", bad)],
                          level_one())
    assert str(excinfo.value) == (
        "constructor Bad.mk: recursive occurrence of Bad in field 'f' is "
        "not strictly positive")


def test_nested_occurrence_rejected():
    """An occurrence inside another type constructor's argument is nested.

    `Nested.mk : Maybe Nested -> Nested` is the `Ind T := mk (List T)` shape:
    the recursive occurrence is not the head of the field, and a container
    that stores its argument (positively) would still let the recursion slip
    through a type the kernel does not inspect, so it is rejected by message.
    """
    env = Environment()
    _maybe(env)
    ctor = Pi("m", App(Const("Maybe"), Const("Nested")), Const("Nested"))
    with pytest.raises(PositiveOccurrenceError) as excinfo:
        declare_inductive(env, "Nested", (), [], [],
                          [("Nested.mk", ctor)], level_one())
    assert str(excinfo.value) == (
        "constructor Nested.mk: recursive occurrence of Nested in field 'm' "
        "is not strictly positive")


def test_positive_recursive_field_accepted():
    """A direct recursive argument is the strictly-positive case.

    `Tree.node : Tree -> Tree` stores the inductive itself, not inside a
    function domain or another constructor, so the declaration is accepted and
    its recursor exists.
    """
    env = Environment()
    tree = Pi("t", Const("Tree"), Const("Tree"))
    declare_inductive(env, "Tree", (), [], [], [("Tree.node", tree)],
                      level_one())
    assert env.has("Tree.rec")


def test_positive_function_field_accepted():
    env = Environment()
    _nat(env)
    Nat = Const("Nat")
    succ = Pi("n", Nat, Const("N3"))
    declare_inductive(env, "N3", (), [], [],
                      [("N3.zero", Const("N3")),
                       ("N3.succ", succ)], level_one())
    # field: Nat -> Tree (strictly positive)
    tree = Pi("f", Pi("x", Nat, Const("Tree")), Const("Tree"))
    declare_inductive(env, "Tree", (), [], [], [("Tree.node", tree)],
                      level_one())
    assert env.has("Tree.rec")


def test_indexed_eq_declaration():
    env = Environment()
    _nat(env)
    u = level_param("u")
    refl = Pi("A", Sort(u),
              Pi("a", Var(0),
                 app_n(Const("Eq", (u,)), [Var(1), Var(0), Var(0)])))
    eq = declare_inductive(
        env, "Eq", ("u",),
        [("A", Sort(u)), ("a", Var(0))],
        [("b", Var(1))],
        [("Eq.refl", refl)],
        level_zero())
    assert eq.is_prop and eq.large_elim     # singleton rule
    assert env.has("Eq.rec")


def test_singleton_rule_rejects_two_ctors():
    env = Environment()
    P = Sort(level_zero())
    a_inl = Pi("A", P, Pi("B", P, Pi("h", Var(1),
                                     app_n(Const("Or2"),
                                           [Var(2), Var(1)]))))
    a_inr = Pi("A", P, Pi("B", P, Pi("h", Var(0),
                                     app_n(Const("Or2"),
                                           [Var(2), Var(1)]))))
    or2 = declare_inductive(env, "Or2", (),
                            [("A", P), ("B", P)], [],
                            [("Or2.inl", a_inl), ("Or2.inr", a_inr)],
                            level_zero())
    assert or2.is_prop and not or2.large_elim


def test_exists_is_prop_with_nonprop_fields():
    env = Environment()
    u = level_param("u")
    P = Sort(level_zero())
    intro = Pi("A", Sort(u),
               Pi("P", Pi("x", Var(0), P),
                  Pi("w", Var(1),
                     Pi("h", App(Var(1), Var(0)),
                        app_n(Const("Ex", (u,)), [Var(3), Var(2)])))))
    ex = declare_inductive(env, "Ex", ("u",),
                           [("A", Sort(u)), ("P", Pi("x", Var(0), P))], [],
                           [("Ex.intro", intro)], level_zero())
    assert ex.is_prop and not ex.large_elim


def test_declare_empty():
    env = Environment()
    fls = declare_empty(env, "False")
    assert fls.ctors == ()
    assert fls.large_elim
    assert env.has("False.rec")


def test_partial_rollback_on_failure():
    env = Environment()
    try:
        declare_inductive(env, "Broken", (), [], [],
                          [("Broken.mk", Const("Undefined"))], level_one())
    except KernelError:
        pass
    assert not env.has("Broken")


def test_constructor_result_must_be_the_inductive():
    env = Environment()
    _nat(env)
    Nat = Const("Nat")
    succ = Pi("n", Nat, Const("N4"))
    declare_inductive(env, "N4", (), [], [],
                      [("N4.zero", Const("N4")), ("N4.succ", succ)],
                      level_one())
    wrong = Pi("n", Nat, Const("Nat"))    # returns Nat, not N4
    with pytest.raises(KernelError):
        declare_inductive(env, "Bad4", (), [], [],
                          [("Bad4.mk", wrong)], level_one())
