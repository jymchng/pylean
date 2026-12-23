"""Adversarial soundness tests: the kernel must reject all of these."""
import pytest
from pylean.stdlib import build_stdlib
from pylean.kernel import (
    Const, App, Lam, Var, Pi, Sort, level_zero, level_one, level_param,
    declare_inductive, KernelError, TypeChecker, Meta, MetaContext,
    DefDecl, TheoremDecl, app_n,
)
from pylean.tactics.engine import ProofRunner, TacticError


def test_forged_rfl_rejected(stdlib_env):
    tc = TypeChecker(stdlib_env)
    Nat = Const("Nat")
    # claim: succ zero = zero via eq_refl -- must fail
    forged = App(App(Const("Eq.refl", (level_one(),)), Nat),
                 Const("Nat.zero"))
    prop = App(App(App(Const("Eq", (level_one(),)), Nat),
                   App(Const("Nat.succ"), Const("Nat.zero"))),
               Const("Nat.zero"))
    with pytest.raises(KernelError):
        tc.check_proof(forged, prop)


def test_tactic_output_must_pass_kernel(stdlib_env):
    runner = ProofRunner(stdlib_env)
    Nat = Const("Nat")
    false_statement = App(App(App(Const("Eq", (level_one(),)), Nat),
                              Const("Nat.zero")),
                          App(Const("Nat.succ"), Const("Nat.zero")))
    with pytest.raises(TacticError):
        runner.run("false_thm", false_statement,
                   lambda: __import__("pylean.tactics", fromlist=["rfl"]).rfl())


def test_incomplete_proof_rejected(stdlib_env):
    runner = ProofRunner(stdlib_env)
    Nat = Const("Nat")
    stmt = Pi("a", Nat, Pi("b", Nat,
                           App(App(App(Const("Eq", (level_one(),)), Nat),
                                   Var(1)), Var(0))))
    from pylean.tactics import intro
    def script():
        intro()
        intro()
        # no proof of a = b
    with pytest.raises(TacticError):
        runner.run("incomplete", stmt, script)


def test_unsolved_metavariables_fail_closed(stdlib_env):
    metas = MetaContext()
    Nat = Const("Nat")
    m = metas.new_meta(Nat, 0)
    # with a meta context the elaborator can reason about the placeholder
    tc = TypeChecker(stdlib_env, metas=metas)
    tc.check(m, Nat)
    # but the plain kernel (no metas) rejects it: fail closed
    plain = TypeChecker(stdlib_env)
    with pytest.raises(KernelError):
        plain.infer(m)


def test_occurs_check_prevents_circular_assignment():
    metas = MetaContext()
    m1 = metas.new_meta(Const("Nat"))
    m2 = metas.new_meta(Const("Nat"))
    metas.assign(m2.id, m1)
    with pytest.raises(ValueError):
        metas.assign(m1.id, m2)      # m1 := m2 := m1 -- circular


def test_double_assignment_rejected():
    metas = MetaContext()
    m = metas.new_meta(Const("Nat"))
    metas.assign(m.id, Const("Nat.zero"))
    with pytest.raises(ValueError):
        metas.assign(m.id, Const("Nat.zero"))


def test_theorem_must_be_proven_to_be_used(stdlib_env):
    # a TheoremDecl with a wrong proof must not typecheck
    Nat = Const("Nat")
    prop = App(App(App(Const("Eq", (level_one(),)), Nat),
                   Const("Nat.zero")),
               App(Const("Nat.succ"), Const("Nat.zero")))
    forged = App(App(Const("Eq.refl", (level_one(),)), Nat),
                 Const("Nat.zero"))
    tc = TypeChecker(stdlib_env)
    with pytest.raises(KernelError):
        tc.check_declaration(TheoremDecl("forged_thm", (), prop, forged))


def test_imported_declarations_cannot_introduce_hidden_axioms(stdlib_env):
    # every declaration's axiom footprint is computable; the standard
    # library must be axiom-free
    for name in ("add_comm", "add_assoc", "mul_comm", "add_zero"):
        assert stdlib_env.transitive_axioms(name) == []


def test_universe_inconsistency_rejected(stdlib_env):
    tc = TypeChecker(stdlib_env)
    Nat = Const("Nat")
    # a motive eliminating Nat.le into Type must be rejected
    le_decl = stdlib_env.find("Nat.le")
    assert le_decl is not None and not le_decl.large_elim
    from pylean.kernel import app_n
    # Nat.le.rec has no motive level param (small elimination only)
    from pylean.kernel import Const as C
    rec = stdlib_env.find("Nat.le.rec")
    assert rec.levels == ()


def test_variable_capture_prevented(stdlib_env):
    # substitution must be capture avoiding: (fun x => fun y => x)
    # applied in a context where y exists
    conv = __import__("pylean.kernel", fromlist=["Converter"]).Converter(
        stdlib_env)
    outer = Lam("x", Const("Nat"), Lam("y", Const("Nat"), Var(1)))
    inner = Lam("y", Const("Nat"), Var(0))
    # (fun x => fun y => x) eta-vs (fun x => (fun y => y)) is NOT equal
    assert not conv.is_def_eq(outer, Lam("x", Const("Nat"), inner))


def test_malformed_proof_terms_rejected(stdlib_env):
    tc = TypeChecker(stdlib_env)
    Nat = Const("Nat")
    # applying a non-function
    with pytest.raises(KernelError):
        tc.infer(App(Const("True"), Nat))
    # ill-scoped variable: the kernel's own error naming the free variable,
    # never a Python IndexError (tests/kernel/test_free_vars.py pins the rest)
    with pytest.raises(KernelError, match=r"free variable Var\(5\) outside "
                                         r"the local context \(0 entries\)"):
        tc.infer(Var(5))


def test_eq_symm_proves_only_true_things(stdlib_env):
    from pylean.kernel import app_n
    tc = TypeChecker(stdlib_env)
    Nat = Const("Nat")
    two = App(Const("Nat.succ"), App(Const("Nat.succ"), Const("Nat.zero")))
    three = App(Const("Nat.succ"), two)
    # eq_symm applied to a false equation is not a proof of anything real;
    # the false equation itself cannot be inhabited
    false_eq = App(App(App(Const("Eq", (level_one(),)), Nat), two), three)
    from pylean.kernel import MetaContext
    metas = MetaContext()
    tc2 = TypeChecker(stdlib_env, metas=metas)
    with pytest.raises(KernelError):
        tc2.infer(app_n(Const("eq_symm"),
                        [Nat, two, three, App(App(Const("Eq.refl",
                                                        (level_one(),)),
                                                  Nat), two)]))
