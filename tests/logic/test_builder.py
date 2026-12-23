"""Tests for the term builder helpers (:mod:`pylean.logic.builder`).

``TermBuilder`` is an untrusted convenience layer over the kernel: every
produced declaration still has to pass kernel checking.  The tests below
exercise the raw combinators, the declaration helpers (including their
error paths), the numeral/equality constructions and recursor application.

NOTE on the equality combinators: ``eq_subst`` produces kernel-valid
transport terms (for equality types that live in ``Prop``), but
``eq_symm``, ``eq_trans`` and ``cong`` build motives that the kernel
rejects (see the test docstrings) -- these are covered structurally and
their current rejection is pinned explicitly.
"""

import pytest

from pylean.kernel import (
    App,
    AxiomDecl,
    BinderInfo,
    Const,
    DefDecl,
    KernelError,
    Lam,
    Pi,
    RecursionError,
    Reducer,
    TypeChecker,
    Var,
    level_one,
    level_param,
    level_zero,
    unfold_app,
)
from pylean.logic.builder import TermBuilder, levels_of

Nat = Const("Nat")
ZERO = Const("Nat.zero")
SUCC = Const("Nat.succ")
ONE = App(SUCC, ZERO)
TWO = App(SUCC, ONE)


@pytest.fixture()
def b(stdlib_env):
    """A TermBuilder over the standard library environment."""
    return TermBuilder(stdlib_env)


@pytest.fixture()
def prop_eq(stdlib_env):
    """A builder plus a *Prop*-level equality scenario.

    ``ty`` is ``Nat.le 0 0`` (a proposition); ``a`` is ``Nat.le.refl 0``
    and ``bx``/``cx`` are axiomatised inhabitants with equations
    ``h_ab : a = bx`` and ``h_bc : bx = cx``.
    """
    builder = TermBuilder(stdlib_env)
    ty = App(App(Const("Nat.le"), ZERO), ZERO)
    a = App(Const("Nat.le.refl"), ZERO)
    builder.add_axiom("tb.bx", ty)
    builder.add_axiom("tb.h_ab", builder.eq_type(ty, a, Const("tb.bx")))
    builder.add_axiom("tb.cx", ty)
    builder.add_axiom("tb.h_bc",
                      builder.eq_type(ty, Const("tb.bx"), Const("tb.cx")))
    return builder, ty, a


def _axiom_eq(builder, name, a, bb):
    """Declare an axiom ``name : Eq Nat a b`` (as a Const reference)."""
    builder.add_axiom(name, builder.eq_type(Nat, a, bb))
    return Const(name)


# ---------------------------------------------------------------------------
# raw combinators
# ---------------------------------------------------------------------------

def test_var_and_lam(b):
    """var/lam wrap the raw kernel constructors."""
    assert b.var(3) == Var(3)
    assert b.lam("x", Nat, Var(0)) == Lam("x", Nat, Var(0))


def test_lam_n_builds_nested_lambdas(b):
    """lam_n nests binders left-to-right (first binder outermost)."""
    term = b.lam_n([("x", Nat), ("y", Nat)], Var(1))
    assert term == Lam("x", Nat, Lam("y", Nat, Var(1)))


def test_pi_default_and_explicit_info(b):
    """pi defaults to BinderInfo.DEFAULT and accepts an explicit info."""
    assert b.pi("x", Nat, Nat) == Pi("x", Nat, Nat, BinderInfo.DEFAULT)
    assert b.pi("x", Nat, Nat, BinderInfo.IMPLICIT) == \
        Pi("x", Nat, Nat, BinderInfo.IMPLICIT)


def test_pi_n_builds_nested_pis(b):
    """pi_n nests binders left-to-right with per-binder infos."""
    term = b.pi_n([("x", Nat, BinderInfo.DEFAULT),
                   ("y", Nat, BinderInfo.IMPLICIT)], Nat)
    assert term == Pi("x", Nat, Pi("y", Nat, Nat, BinderInfo.IMPLICIT),
                      BinderInfo.DEFAULT)


def test_app_left_associative(b):
    """app folds applications left-associatively; zero args is identity."""
    f = b.var(0)
    assert b.app(f) is f
    assert b.app(f, Var(1), Var(2)) == App(App(f, Var(1)), Var(2))


def test_imp_lifts_the_codomain(b):
    """``imp A B`` is ``Pi _h A, B`` with B's free variables shifted."""
    assert b.imp(Nat, Var(0)) == Pi("_h", Nat, Var(1))
    assert b.imp(Var(0), App(Var(0), Var(1))) == \
        Pi("_h", Var(0), App(Var(1), Var(2)))


def test_const_helpers(b):
    """const attaches levels, const0 builds a level-free constant."""
    assert b.const("Eq", level_one()) == Const("Eq", (level_one(),))
    assert b.const0("Nat") == Const("Nat")


def test_named_uses_the_declared_levels(b):
    """named instantiates a constant with its declared universe levels."""
    # Eq is declared with one level parameter "u"
    assert b.named("Eq") == Const("Eq", (level_param("u"),))
    # Nat.add has no levels and is applied to the given arguments
    assert b.named("Nat.add", ONE, TWO) == App(App(Const("Nat.add"), ONE), TWO)


def test_named_unknown_constant_raises(b):
    with pytest.raises(KeyError):
        b.named("no_such_constant")


# ---------------------------------------------------------------------------
# declaration helpers
# ---------------------------------------------------------------------------

def test_add_def_returns_the_admitted_declaration(b):
    """add_def kernel-checks and admits a definition that computes."""
    decl = b.add_def("tb.five", Nat,
                     App(App(Const("Nat.add"), TWO), App(SUCC, TWO)))
    assert isinstance(decl, DefDecl)
    assert decl.name == "tb.five"
    assert b.env.has("tb.five")
    assert b.reducer.nf(Const("tb.five")) == b.nat_numeral(5)


def test_add_def_duplicate_name_raises_kernel_error(b):
    """Re-using a name for a different declaration is a name clash."""
    b.add_def("tb.dup", Nat, ZERO)
    with pytest.raises(KernelError, match="name clash for declaration"):
        b.add_def("tb.dup", Nat, App(SUCC, ZERO))


def test_add_def_ill_typed_raises_kernel_error(b):
    """A value whose type does not match is rejected by the kernel."""
    with pytest.raises(KernelError):
        b.add_def("tb.bad", Const("Bool"), ZERO)


def test_add_def_self_reference_raises_recursion_error(b):
    """Direct self-reference is rejected before type checking."""
    with pytest.raises(RecursionError):
        b.add_def("tb.rec_fn", Pi("n", Nat, Nat),
                  Lam("n", Nat, App(Const("tb.rec_fn"), Var(0))))


def test_add_theorem_accepts_a_kernel_checked_proof(b):
    """add_theorem admits a correct proof term."""
    prop = Pi("n", Nat, b.eq_type(Nat, Var(0), Var(0)))
    proof = b.lam("n", Nat, b.eq_refl(Nat, Var(0)))
    decl = b.add_theorem("tb.refl_nat", prop, proof)
    assert b.env.get("tb.refl_nat") is decl
    assert b.env.find("tb.refl_nat").value is proof


def test_add_theorem_rejects_a_bad_proof(b):
    """A non-proof term for the statement is rejected."""
    prop = b.eq_type(Nat, ZERO, ZERO)
    with pytest.raises(KernelError):
        b.add_theorem("tb.bad_thm", prop, ZERO)


def test_add_axiom_records_the_comment(b):
    """add_axiom admits an explicitly marked assumption."""
    decl = b.add_axiom("tb.ax", Nat, comment="needed for tests")
    assert isinstance(decl, AxiomDecl)
    assert decl.comment == "needed for tests"
    assert b.env.has("tb.ax")


def test_add_axiom_requires_a_type(b):
    """The axiom statement must be a type (a sort), not a term."""
    with pytest.raises(KernelError):
        b.add_axiom("tb.ax_bad", ONE)


# ---------------------------------------------------------------------------
# numerals
# ---------------------------------------------------------------------------

def test_nat_numeral_zero_and_succ_chain(b):
    assert b.nat_numeral(0) == ZERO
    assert b.nat_numeral(3) == App(SUCC, App(SUCC, App(SUCC, ZERO)))


def test_nat_numeral_custom_constructors(b):
    """numerals can be built against other zero/succ constants."""
    assert b.nat_numeral(2, zero="Z", succ="S") == \
        App(Const("S"), App(Const("S"), Const("Z")))


def test_nat_numeral_negative_raises(b):
    with pytest.raises(ValueError, match="non-negative"):
        b.nat_numeral(-1)


# ---------------------------------------------------------------------------
# equality helpers
# ---------------------------------------------------------------------------

def test_eq_type_and_refl_structure(b):
    """eq_type/eq_refl build @Eq ty a b and @Eq.refl ty a."""
    expected_ty = App(App(App(Const("Eq", (level_one(),)), Nat), ONE), TWO)
    assert b.eq_type(Nat, ONE, TWO) == expected_ty
    assert b.eq_refl(Nat, ONE) == \
        App(App(Const("Eq.refl", (level_one(),)), Nat), ONE)


def test_ty_level_rejects_non_types(b):
    """_ty_level raises when given a term instead of a type."""
    with pytest.raises(ValueError, match="expected a type"):
        b.eq_type(ZERO, ZERO, ZERO)


def test_eq_subst_builds_the_eq_rec_application(b):
    """eq_subst applies @Eq.rec to ty, a, motive, proof, b, h."""
    a, bb = ZERO, ONE
    h = _axiom_eq(b, "tb.hab", a, bb)
    motive = b.lam("__b", Nat,
                   b.lam("__h", b.eq_type(Nat, a, Var(0)),
                         b.eq_type(Nat, a, Var(1))))
    proof_of_a = b.eq_refl(Nat, a)
    term = b.eq_subst(motive, a, bb, h, proof_of_a, Nat)
    head, args = unfold_app(term)
    assert head == Const("Eq.rec", (level_one(), level_one()))
    assert args == [Nat, a, motive, proof_of_a, bb, h]


def test_eq_subst_transports_a_proof(prop_eq):
    """A transport term over a Prop-level equality kernel-checks."""
    b, ty, a = prop_eq
    motive = b.lam("__b", ty,
                   b.lam("__h", b.eq_type(ty, a, Var(0)),
                         b.eq_type(ty, a, Var(1))))
    proof_of_a = b.eq_refl(ty, a)
    term = b.eq_subst(motive, a, Const("tb.bx"), Const("tb.h_ab"),
                      proof_of_a, ty)
    b.tc.check(term, b.eq_type(ty, a, Const("tb.bx")))


def test_eq_subst_rejects_type_level_equality(prop_eq):
    """DOCUMENTS CURRENT BEHAVIOUR (suspected bug): eq_subst hard-codes
    the Eq.rec motive level to the type's level, so a ``Prop``-valued
    motive over a ``Type``-level equality (the standard use case, cf. the
    stdlib's own eq_symm proof) is rejected by the kernel."""
    b = prop_eq[0]
    h = _axiom_eq(b, "tb.h_nat", ZERO, ONE)
    motive = b.lam("__b", Nat,
                   b.lam("__h", b.eq_type(Nat, ZERO, Var(0)),
                         b.eq_type(Nat, ZERO, Var(1))))
    term = b.eq_subst(motive, ZERO, ONE, h, b.eq_refl(Nat, ZERO), Nat)
    with pytest.raises(KernelError):
        b.tc.check(term, b.eq_type(Nat, ZERO, ONE))


def test_eq_symm_builds_a_transport_term(prop_eq):
    """eq_symm transports the refl proof along h (structural coverage)."""
    b, ty, a = prop_eq
    h = Const("tb.h_ab")
    term = b.eq_symm(ty, a, Const("tb.bx"), h)
    head, args = unfold_app(term)
    assert head == Const("Eq.rec", (level_zero(), level_zero()))
    assert args[0] == ty
    assert args[1] == a
    assert args[2].kind() == "lam"          # the motive
    assert args[3] == b.eq_refl(ty, a)      # the refl proof
    assert args[4] == Const("tb.bx")
    assert args[5] is h


def test_eq_symm_is_rejected_by_the_kernel(prop_eq):
    """DOCUMENTS CURRENT BEHAVIOUR (bug): the motive built by eq_symm
    refers to ``Var(1)`` inside the ``__h`` binder's domain although that
    domain lives in the scope of ``__b`` only (an off-by-one de Bruijn
    index), so the kernel always rejects the produced term."""
    b, ty, a = prop_eq
    term = b.eq_symm(ty, a, Const("tb.bx"), Const("tb.h_ab"))
    with pytest.raises(KernelError, match="lambda domain"):
        b.tc.check(term, b.eq_type(ty, Const("tb.bx"), a))


def test_eq_trans_builds_a_transport_term(prop_eq):
    """eq_trans chains two equations via eq_symm and eq_subst."""
    b, ty, a = prop_eq
    h1 = Const("tb.h_ab")
    h2 = Const("tb.h_bc")
    term = b.eq_trans(ty, a, Const("tb.bx"), Const("tb.cx"), h1, h2)
    head, args = unfold_app(term)
    assert head == Const("Eq.rec", (level_zero(), level_zero()))
    assert args[1] == Const("tb.bx")
    assert args[3] is h2
    assert args[4] == a
    # the h argument is the eq_symm transport of h1
    inner_head, _ = unfold_app(args[5])
    assert inner_head.kind() == "const" and inner_head.name == "Eq.rec"


def test_eq_trans_is_rejected_by_the_kernel(prop_eq):
    """DOCUMENTS CURRENT BEHAVIOUR (bug): eq_trans builds a one-argument
    motive, but Eq.rec expects the two-argument family
    ``ty -> Eq ty a _ -> Sort``; the kernel therefore rejects the term."""
    b, ty, a = prop_eq
    term = b.eq_trans(ty, a, Const("tb.bx"), Const("tb.cx"),
                      Const("tb.h_ab"), Const("tb.h_bc"))
    with pytest.raises(KernelError):
        b.tc.check(term, b.eq_type(ty, a, Const("tb.cx")))


def test_cong_builds_a_transport_term(prop_eq):
    """cong lifts ``a = b`` to ``f a = f b`` by transporting the refl proof."""
    b, ty, a = prop_eq
    f = b.add_axiom("tb.fprop", b.pi("x", ty, ty))
    h = Const("tb.h_ab")
    term = b.cong(Const("tb.fprop"), ty, h, a, Const("tb.bx"))
    head, args = unfold_app(term)
    assert head == Const("Eq.rec", (level_zero(), level_zero()))
    assert args[0] == ty
    assert args[1] == a
    assert args[2].kind() == "lam"                       # the motive
    assert args[3] == b.eq_refl(ty, App(Const("tb.fprop"), a))
    assert args[4] == Const("tb.bx")
    assert args[5] is h


def test_cong_is_rejected_by_the_kernel(prop_eq):
    """DOCUMENTS CURRENT BEHAVIOUR (bug): like eq_symm, cong's motive has
    an off-by-one de Bruijn index in the ``__h`` binder domain, so the
    kernel rejects the produced term."""
    b, ty, a = prop_eq
    b.add_axiom("tb.fprop", b.pi("x", ty, ty))
    term = b.cong(Const("tb.fprop"), ty, Const("tb.h_ab"), a, Const("tb.bx"))
    with pytest.raises(KernelError, match="lambda domain"):
        b.tc.check(term,
                   b.eq_type(ty, App(Const("tb.fprop"), a),
                             App(Const("tb.fprop"), Const("tb.bx"))))


def test_cong_infers_the_codomain(b):
    """The codomain of f is read off its type (structural coverage)."""
    h = _axiom_eq(b, "tb.hcong", ZERO, ONE)
    term = b.cong(SUCC, Nat, h, ZERO, ONE)
    head, args = unfold_app(term)
    # Nat.succ : Nat -> Nat, so the codomain is Nat
    assert args[0] == Nat
    assert args[3] == b.eq_refl(Nat, App(SUCC, ZERO))


# ---------------------------------------------------------------------------
# recursor application
# ---------------------------------------------------------------------------

def test_recursor_explicit_motive_level(b):
    """recursor applies ind.rec at the given motive level.

    NOTE: the current implementation uses the motive only to fix the
    universe level; the produced application carries the methods and the
    target (the motive is intentionally left unapplied by the caller).
    """
    motive = b.lam("n", Nat, Nat)
    mz = ZERO
    ms = b.lam("n", Nat, b.lam("ih", Nat, App(SUCC, Var(0))))
    target = b.nat_numeral(1)
    term = b.recursor("Nat", motive, [mz, ms], target,
                      motive_level=level_one())
    head, args = unfold_app(term)
    assert head == Const("Nat.rec", (level_one(),))
    assert args == [mz, ms, target]


def test_recursor_infers_the_motive_level_from_a_type(b):
    """A motive whose type is a sort (e.g. ``Nat``) fixes the level."""
    mz = ZERO
    ms = b.lam("n", Nat, b.lam("ih", Nat, App(SUCC, Var(0))))
    term = b.recursor("Nat", Nat, [mz, ms], b.nat_numeral(1))
    head, _ = unfold_app(term)
    assert head == Const("Nat.rec", (level_one(),))


def test_recursor_levels_for_a_leveled_inductive(b):
    """Eq.rec keeps the inductive's own level and appends the motive's."""
    term = b.recursor("Eq", Const("Nat"), [ZERO], ZERO,
                      motive_level=level_one())
    head, _ = unfold_app(term)
    assert head == Const("Eq.rec", (level_param("u"), level_one()))


def test_recursor_rejects_a_non_sort_motive(b):
    """A motive whose type is not a sort is an error."""
    with pytest.raises(ValueError, match="sort"):
        b.recursor("Nat", ZERO, [ZERO, ZERO], ZERO)
    # a lambda motive has a Pi type, not a sort
    motive = b.lam("n", Nat, Nat)
    with pytest.raises(ValueError, match="sort"):
        b.recursor("Nat", motive, [ZERO, ZERO], ZERO)


def test_recursor_unknown_inductive_raises(b):
    with pytest.raises(KeyError):
        b.recursor("NoSuchInductive", Nat, [], ZERO)


# ---------------------------------------------------------------------------
# levels_of / infrastructure
# ---------------------------------------------------------------------------

def test_levels_of_converts_names_to_params():
    assert levels_of(["u", "v"]) == (level_param("u"), level_param("v"))
    assert levels_of([]) == ()


def test_builder_exposes_type_checker_and_reducer(b):
    """The builder owns a type checker and reducer over its environment."""
    assert isinstance(b.tc, TypeChecker)
    assert isinstance(b.reducer, Reducer)
    assert b.tc.env is b.env


def test_recursor_unwraps_a_reducible_motive(b):
    """A motive that whnf-reduces to a sort-typed term is re-inferred."""
    # (fun x => Nat) 0 whnf-reduces to Nat, whose type is Sort 1
    motive = App(Lam("x", Nat, Nat), ZERO)
    term = b.recursor("Nat", motive, [ZERO, ZERO], ZERO)
    head, _ = unfold_app(term)
    assert head == Const("Nat.rec", (level_one(),))
