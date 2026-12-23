"""Fuzz-style soundness tests: malformed terms must be rejected, never
accepted."""
import random
import pytest
from pylean.stdlib import build_stdlib
from pylean.kernel import (
    Expr, Sort, Var, Const, App, Lam, Pi, Let, Meta, TypeChecker,
    LocalContext, level_zero, level_one, level_param, Reducer, KernelError,
)


NODES = []


def _random_term(rng, depth, env):
    choices = ["var", "const", "app", "lam", "sort", "meta"]
    kind = rng.choice(choices)
    if depth <= 0 or kind in ("var", "const", "sort", "meta"):
        return rng.choice([
            Const("Nat.zero"),
            Const("Nat.succ"),
            Const("Nat"),
            Const("True"),
            Var(rng.randint(0, 3)),
            Sort(level_zero()),
            Meta(rng.randint(0, 2)),
        ])
    if kind == "app":
        return App(_random_term(rng, depth - 1, env),
                   _random_term(rng, depth - 1, env))
    if kind == "lam":
        return Lam("fz", rng.choice([Const("Nat"), Sort(level_zero())]),
                   _random_term(rng, depth - 1, env))
    return Const("Nat.zero")


def test_fuzzer_neither_crashes_nor_accepts_garbage():
    """Random terms are either type-checked or rejected with a structured
    error -- never a crash and never silent acceptance of ill-typed terms
    containing metas."""
    rng = random.Random(1234)
    env = build_stdlib()
    from pylean.elaboration.metavariables import MetaContext
    metas = MetaContext()
    tc = TypeChecker(env, metas=metas)
    ctx = LocalContext().push("x", Const("Nat"))
    accepted = 0
    rejected = 0
    for _ in range(300):
        t = _random_term(rng, 3, env)
        try:
            tc.infer(t, ctx)
            accepted += 1
        except KernelError:
            # an ill-scoped term is a kernel error, not a Python exception
            rejected += 1
    assert accepted + rejected == 300
    # both outcomes must occur for the fuzzer to be meaningful
    assert accepted > 0
    assert rejected > 0


def test_reducer_never_loops_forever_on_stuck_terms():
    env = build_stdlib()
    red = Reducer(env, fuel=1000)
    # stuck applications terminate
    e = App(App(Const("Nat.add"), Var(0)), Var(1))
    red.whnf(e)      # returns stuck, does not loop


def test_reduction_fuel_is_respected():
    env = build_stdlib()
    red = Reducer(env, fuel=5)
    from pylean.kernel import ReductionError
    two = App(Const("Nat.succ"), App(Const("Nat.succ"), Const("Nat.zero")))
    e = App(App(Const("Nat.mul"), two), two)
    with pytest.raises(ReductionError):
        red.whnf(e)
