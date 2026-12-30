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
    the recursive occurrence is not the head of the field.  The kernel builds
    an IH through ``List`` only, so a container it does not map is rejected by
    name rather than given an eliminator that would not compute.
    """
    env = Environment()
    _maybe(env)
    ctor = Pi("m", App(Const("Maybe"), Const("Nested")), Const("Nested"))
    with pytest.raises(PositiveOccurrenceError) as excinfo:
        declare_inductive(env, "Nested", (), [], [],
                          [("Nested.mk", ctor)], level_one())
    assert str(excinfo.value) == (
        "constructor Nested.mk: nested recursive occurrence of Nested inside "
        "Maybe is not supported; only List and Option nest")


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
    """A Prop inductive with two constructors cannot eliminate into Type.

    The elimination, not just the flag, is asserted: the motive is fixed to
    ``Prop`` in the recursor's type, so a Type motive is a kernel type error.
    """
    env = Environment()
    declare_empty(env, "False")
    _nat(env)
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
    rec = env.get("Or2.rec")
    assert "motive : (__t : (Or2 A B)) -> Prop" in rec.type.to_string()

    motive = Lam("t", app_n(Const("Or2"),
                            [Const("False"), Const("False")]),
                 Const("Nat"))
    with pytest.raises(KernelError) as excinfo:
        TypeChecker(env).infer(app_n(Const("Or2.rec"),
                                     [Const("False"), Const("False"),
                                      motive]))
    assert str(excinfo.value) == "type mismatch"
    assert excinfo.value.kind == "type"
    rendered = excinfo.value.render()
    assert "expected:   Prop" in rendered
    assert "actual:     Type" in rendered


def test_singleton_rule_accepts_one_ctor_of_proof_fields():
    """A Prop inductive with one constructor and only proof fields may
    eliminate into Type (the conjunction shape)."""
    env = Environment()
    declare_empty(env, "False")
    _nat(env)
    P = Sort(level_zero())
    mk = Pi("A", P, Pi("B", P, Pi("a", Var(1),
         Pi("b", Var(1), app_n(Const("And2"), [Var(3), Var(2)])))))
    and2 = declare_inductive(env, "And2", (),
                             [("A", P), ("B", P)], [],
                             [("And2.mk", mk)], level_zero())
    assert and2.is_prop and and2.large_elim

    rec = env.get("And2.rec")
    levels = tuple(level_one() for _ in rec.levels)
    motive = Lam("t", app_n(Const("And2"),
                            [Const("False"), Const("False")]),
                 Const("Nat"))
    # The motive is accepted at Type: what comes back is the rest of the
    # recursor's telescope, not a kernel error.
    ty = TypeChecker(env).infer(app_n(Const("And2.rec", levels),
                                      [Const("False"), Const("False"),
                                       motive]))
    assert isinstance(ty, Pi)


def test_singleton_rule_rejects_one_ctor_with_a_data_field():
    """A Prop inductive with one constructor that has a non-proof field is
    not a singleton, so it cannot eliminate into Type either."""
    env = Environment()
    _nat(env)
    ctor = Pi("n", Const("Nat"), Const("Witness"))
    witness = declare_inductive(env, "Witness", (), [], [],
                                [("Witness.mk", ctor)], level_zero())
    assert witness.is_prop and not witness.large_elim

    motive = Lam("t", Const("Witness"), Const("Nat"))
    with pytest.raises(KernelError) as excinfo:
        TypeChecker(env).infer(app_n(Const("Witness.rec"), [motive]))
    assert str(excinfo.value) == "type mismatch"
    assert excinfo.value.kind == "type"
    rendered = excinfo.value.render()
    assert "expected:   Prop" in rendered
    assert "actual:     Type" in rendered


def test_singleton_rule_large_elimination_computes_into_type():
    """The accepting shape *eliminates* into Type, not merely has a recursor.

    `And2 True True` is a Prop with one constructor of proof fields. Its
    recursor is applied with a motive in Type (`fun _ => Nat`) to an actual
    proof and the resulting term is checked: a test that only asserted
    `And2.rec` exists (or that applying the motive returns a Pi) would still
    pass if the motive were stuck at Prop.
    """
    env = Environment()
    _nat(env)
    P = Sort(level_zero())
    declare_inductive(env, "True", (), [], [],
                      [("True.mk", Const("True"))], level_zero())
    mk = Pi("A", P, Pi("B", P, Pi("a", Var(1),
         Pi("b", Var(1), app_n(Const("And2"), [Var(3), Var(2)])))))
    and2 = declare_inductive(env, "And2", (), [("A", P), ("B", P)], [],
                             [("And2.mk", mk)], level_zero())
    assert and2.is_prop and and2.large_elim

    tc = TypeChecker(env)
    T = Const("True")
    proof = app_n(Const("And2.mk"),
                  [T, T, Const("True.mk"), Const("True.mk")])
    motive = Lam("t", app_n(Const("And2"), [T, T]), Const("Nat"))
    case = Lam("a", T, Lam("b", T, Const("Nat.zero")))
    term = app_n(Const("And2.rec", (level_one(),)),
                 [T, T, motive, case, proof])
    assert tc.infer(term).to_string() == "Nat"


def test_equality_style_large_elimination_into_type():
    """Eq eliminates into Type: the motive is a Nat-valued family over the
    index, and the eliminated term is checked to have type Nat."""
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
    assert eq.is_prop and eq.large_elim

    tc = TypeChecker(env)
    Nat = Const("Nat")
    motive = Lam("b", Nat,
                 Lam("h",
                     app_n(Const("Eq", (level_one(),)),
                           [Nat, Const("Nat.zero"), Var(0)]),
                     Nat))
    term = app_n(Const("Eq.rec", (level_one(), level_one())),
                 [Nat, Const("Nat.zero"), motive, Const("Nat.zero"),
                  Const("Nat.zero"),
                  app_n(Const("Eq.refl", (level_one(),)),
                        [Nat, Const("Nat.zero")])])
    assert tc.infer(term).to_string() == "Nat"


def test_singleton_rule_rejects_a_type_field_behind_a_parameter():
    """`Squash (A : Type) : Prop := mk (x : A)` must not eliminate into Type.

    This is the unsoundness the rule exists to stop: large elimination plus
    proof irrelevance would let a proof of `Squash A` produce an `A` for any
    type `A`. The field's sort is Type even though it is "only" a parameter's
    type, so the rule rejects it.
    """
    env = Environment()
    _nat(env)
    A = Sort(level_one())
    ctor = Pi("A", A, Pi("x", Var(0), app_n(Const("Squash"), [Var(1)])))
    squash = declare_inductive(env, "Squash", (), [("A", A)], [],
                              [("Squash.mk", ctor)], level_zero())
    assert squash.is_prop and not squash.large_elim

    motive = Lam("t", app_n(Const("Squash"), [Const("Nat")]), Const("Nat"))
    with pytest.raises(KernelError) as excinfo:
        TypeChecker(env).infer(app_n(Const("Squash.rec"), [motive]))
    assert str(excinfo.value) == "type mismatch"
    assert excinfo.value.kind == "type"


def test_type_inductive_is_unaffected():
    """The singleton rule is a Prop rule: a Type inductive with a data field
    keeps large elimination."""
    env = Environment()
    nat = _nat(env)
    assert not nat.is_prop and nat.large_elim

    rec = env.get("Nat.rec")
    levels = tuple(level_one() for _ in rec.levels)
    motive = Lam("n", Const("Nat"), Const("Nat"))
    ty = TypeChecker(env).infer(app_n(Const("Nat.rec", levels), [motive]))
    assert isinstance(ty, Pi)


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
