import pytest
from pylean.kernel import (
    Sort, Var, Const, App, Lam, Pi, LocalContext, TypeChecker, KernelError,
    level_zero, level_one, level_param, declare_inductive, DefDecl,
)
from pylean.stdlib import build_stdlib


def test_prop_has_type_type(stdlib_env):
    tc = TypeChecker(stdlib_env)
    t = tc.infer(Sort(level_zero()))
    assert t == Sort(level_one())


def test_nat_zero_type(stdlib_env):
    tc = TypeChecker(stdlib_env)
    assert tc.infer(Const("Nat.zero")) == Const("Nat")


def test_succ_zero_type(stdlib_env):
    tc = TypeChecker(stdlib_env)
    Nat = Const("Nat")
    assert tc.infer(App(Const("Nat.succ"), Const("Nat.zero"))) == Nat


def test_lambda_type_inference(stdlib_env):
    tc = TypeChecker(stdlib_env)
    Nat = Const("Nat")
    fn = Lam("n", Nat, App(Const("Nat.succ"), Var(0)))
    assert tc.infer(fn) == Pi("n", Nat, Nat)


def test_application_of_non_function_fails(stdlib_env):
    tc = TypeChecker(stdlib_env)
    Nat = Const("Nat")
    with pytest.raises(KernelError):
        tc.infer(App(Const("Nat.zero"), Const("Nat.zero")))


def test_type_mismatch_raises_structured_error(stdlib_env):
    tc = TypeChecker(stdlib_env)
    Nat = Const("Nat")
    Bool = Const("Bool")
    with pytest.raises(KernelError) as exc:
        tc.check(Const("Nat.zero"), Bool)
    assert exc.value.expected == Bool
    assert exc.value.actual == Nat


def test_check_lambda_against_pi(stdlib_env):
    tc = TypeChecker(stdlib_env)
    Nat = Const("Nat")
    fn = Lam("n", Nat, App(Const("Nat.succ"), Var(0)))
    tc.check(fn, Pi("n", Nat, Nat))  # must not raise


def test_check_lambda_wrong_body(stdlib_env):
    tc = TypeChecker(stdlib_env)
    Nat = Const("Nat")
    fn = Lam("n", Nat, Var(0))
    with pytest.raises(KernelError):
        tc.check(fn, Pi("n", Nat, App(Const("Nat.succ"), Var(0))))


def test_let_inference(stdlib_env):
    tc = TypeChecker(stdlib_env)
    Nat = Const("Nat")
    from pylean.kernel import Let
    e = Let("x", Nat, Const("Nat.zero"), Var(0))
    assert tc.infer(e) == Nat


def test_meta_without_context_fails_closed():
    tc = TypeChecker(build_stdlib())
    from pylean.kernel import Meta
    with pytest.raises(KernelError):
        tc.infer(Meta(0))


def test_unknown_constant(stdlib_env):
    tc = TypeChecker(stdlib_env)
    with pytest.raises(KernelError):
        tc.infer(Const("no_such_thing"))


def test_wrong_universe_arity(stdlib_env):
    tc = TypeChecker(stdlib_env)
    with pytest.raises(KernelError):
        tc.infer(Const("List"))          # List needs a level
    with pytest.raises(KernelError):
        tc.infer(Const("List", (level_one(), level_one())))


def test_ensure_type_and_is_type(stdlib_env):
    tc = TypeChecker(stdlib_env)
    assert tc.is_type(Const("Nat"))
    assert not tc.is_type(Const("Nat.zero"))
    with pytest.raises(KernelError):
        tc.ensure_type(Const("Nat.zero"))


def test_duplicate_declaration_rejected(stdlib_env):
    Nat = Const("Nat")
    decl = DefDecl("mydef", (), Nat, Const("Nat.zero"))
    stdlib_env.add(decl)
    # an identical import is idempotent ...
    assert stdlib_env.add(DefDecl("mydef", (), Nat, Const("Nat.zero"))) is decl
    # ... a different declaration under the name is a clash
    with pytest.raises(KernelError, match="name clash"):
        stdlib_env.add(DefDecl("mydef", (), Nat, Const("Nat.succ")))


def test_def_must_typecheck(stdlib_env):
    Nat = Const("Nat")
    Bool = Const("Bool")
    tc = TypeChecker(stdlib_env)
    with pytest.raises(KernelError):
        tc.check_declaration(DefDecl("bad", (), Bool, Const("Nat.zero")))
