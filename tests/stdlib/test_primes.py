"""The number-theory standard library: Euclid's theorem, kernel-checked.

Every declaration added by :func:`pylean.stdlib.primes.declare_primes` must
have an *empty* axiom footprint, and the final theorem and its corollary
are re-checked by the kernel here.
"""

import pytest

from pylean.kernel import (
    App,
    Const,
    DefDecl,
    Converter,
    DeclarationKind,
    Environment,
    TheoremDecl,
    TypeChecker,
    app_n,
    level_one,
)
from pylean.logic.named import (
    napp, nconst, nimp, nlam, npi, nvar, to_de_brujin,
)
from pylean.stdlib.base import declare_base
from pylean.stdlib.lists import declare_lists
from pylean.stdlib.nat import declare_nat
from pylean.stdlib.primes import declare_primes

Nat = nconst("Nat")
One = napp(nconst("Nat.succ"), nconst("Nat.zero"))


def _eq(a, b):
    return napp(nconst("Eq", level_one()), Nat, a, b)


def _and(a, b):
    return napp(nconst("And"), a, b)


def _or(a, b):
    return napp(nconst("Or"), a, b)


def _lt(a, b):
    return napp(nconst("Lt"), a, b)


def _prime(x):
    return napp(nconst("Prime"), x)


def _exists(pred):
    return napp(nconst("Exists", level_one()), Nat, pred)


@pytest.fixture(scope="module")
def primes_env():
    """An environment with base + Nat, plus every primes declaration."""
    env = Environment()
    declare_base(env)
    declare_nat(env)
    declare_lists(env)
    before = set(env.decl_names())
    declare_primes(env)
    added = sorted(set(env.decl_names()) - before)
    return env, added


def test_primes_declarations_are_all_axiom_free(primes_env):
    env, added = primes_env
    assert added  # the module really declared something
    for name in added:
        assert env.transitive_axioms(name) == [], name
    assert env.of_kind(DeclarationKind.AXIOM) == []


def test_euclid_theorem_statement_shape(primes_env):
    env, _ = primes_env
    decl = env.get("no_finite_primes")
    expected = to_de_brujin(
        npi("n", Nat,
            _exists(nlam("p", Nat, _and(_lt(nvar("n"), nvar("p")),
                                       _prime(nvar("p")))))), [])
    assert Converter(env).is_def_eq(decl.type, expected)


def test_euclid_theorem_and_corollary_are_kernel_checked(primes_env):
    env, _ = primes_env
    tc = TypeChecker(env)
    for name in ("exists_prime_gt", "no_finite_primes",
                 "two_distinct_primes", "euclid_lemma",
                 "prime_dvd_square", "prime_dvd_mul_primes"):
        decl = env.get(name)
        assert isinstance(decl, TheoremDecl)
        # re-check the stored proof term against the stored statement
        tc.check(decl.value, decl.type)


def test_prime_definition_shape(primes_env):
    """`Prime p` is `1 < p` and the divisor property, not a vacuous `True`."""
    env, _ = primes_env
    conv = Converter(env)
    p = Const("p")
    prime_p = to_de_brujin(_prime(p), [])
    assert not conv.is_def_eq(prime_p, Const("True"))
    expected = to_de_brujin(
        _and(_lt(One, p),
             npi("d", Nat,
                 nimp(napp(nconst("dvd"), nvar("d"), p),
                      _or(_eq(nvar("d"), One),
                          _eq(nvar("d"), p))))),
        [])
    assert conv.is_def_eq(prime_p, expected)


def test_euclid_lemma_statement_shape(primes_env):
    env, _ = primes_env
    decl = env.get("euclid_lemma")
    dvd = lambda x, y: napp(nconst("dvd"), x, y)  # noqa: E731
    expected = to_de_brujin(
        npi("p", Nat, npi("a", Nat, npi("b", Nat,
            nimp(_prime(nvar("p")),
                 nimp(dvd(nvar("p"),
                          napp(nconst("Nat.mul"), nvar("a"), nvar("b"))),
                      _or(dvd(nvar("p"), nvar("a")),
                          dvd(nvar("p"), nvar("b")))))))), [])
    assert Converter(env).is_def_eq(decl.type, expected)


def test_factor_list_witness_is_usable(primes_env):
    """`factors_twelve` is a Type-valued witness and evaluates to [2, 2, 3]."""
    env, _ = primes_env
    tc = TypeChecker(env)
    witness = env.get("factors_twelve")
    assert isinstance(witness, DefDecl)
    # it is an inhabitant of the Type `PrimeFactorList 12`
    tc.check(witness.value, witness.type)
    # and the kernel evaluates it to the concrete list [2, 2, 3]
    evaluated = env.get("factors_twelve_list")
    assert isinstance(evaluated, TheoremDecl)
    tc.check(evaluated.value, evaluated.type)


def _num(n):
    term = Const("Nat.zero")
    for _ in range(n):
        term = App(Const("Nat.succ"), term)
    return term


def test_concrete_factorisation_of_twelve(primes_env):
    """The Factors witness is usable: 12 = 2 * 2 * 3, kernel-checked."""
    env, _ = primes_env
    tc = TypeChecker(env)
    factors = lambda x: App(Const("Factors"), x)  # noqa: E731
    fmul = lambda p, m, hp, hf: app_n(  # noqa: E731
        Const("Factors.mul"), [p, m, hp, hf])
    # 12 = 2 * (2 * 3)
    three = fmul(_num(3), _num(1), Const("prime_three"),
                 Const("Factors.one"))
    six = fmul(_num(2), _num(3), Const("prime_two"), three)
    twelve = fmul(_num(2), _num(6), Const("prime_two"), six)
    tc.check(twelve, factors(_num(12)))
    # and the same proof really is a product of primes, hence non-zero
    tc.check(app_n(Const("factors_ne_zero"), [_num(12), twelve]),
             App(Const("Not"),
                 App(App(App(Const("Eq", (level_one(),)), Const("Nat")),
                     _num(12)), Const("Nat.zero"))))


def _nat_list(xs):
    U = (level_one(),)
    term = App(Const("List.nil", U), Const("Nat"))
    for x in reversed(xs):
        term = app_n(Const("List.cons", U), [Const("Nat"), _num(x), term])
    return term


def test_factor_computes(primes_env):
    """factor is a real function: 12 -> [2,2,3], 7 -> [7], 1 -> []."""
    env, _ = primes_env
    tc = TypeChecker(env)
    Nat = Const("Nat")
    ListNat = App(Const("List", (level_one(),)), Nat)
    for n, expected in [(12, [2, 2, 3]), (7, [7]), (1, [])]:
        lhs = app_n(Const("factor"), [_num(n)])
        rhs = _nat_list(expected)
        tc.check(
            app_n(Const("Eq.refl", (level_one(),)), [ListNat, rhs]),
            app_n(Const("Eq", (level_one(),)), [ListNat, lhs, rhs]))


def test_factor_product(primes_env):
    """The computed list multiplies back to the number."""
    env, _ = primes_env
    tc = TypeChecker(env)
    Nat = Const("Nat")
    twelve = _num(12)
    lhs = app_n(Const("product"), [app_n(Const("factor"), [twelve])])
    tc.check(
        app_n(Const("Eq.refl", (level_one(),)), [Nat, twelve]),
        app_n(Const("Eq", (level_one(),)), [Nat, lhs, twelve]))
def test_concrete_factorisation_of_twelve(primes_env):
    """The Factors witness is usable: 12 = 2 * 2 * 3, kernel-checked."""
    env, _ = primes_env
    tc = TypeChecker(env)
    factors = lambda x: App(Const("Factors"), x)  # noqa: E731
    fmul = lambda p, m, hp, hf: app_n(  # noqa: E731
        Const("Factors.mul"), [p, m, hp, hf])
    # 12 = 2 * (2 * 3)
    three = fmul(_num(3), _num(1), Const("prime_three"),
                 Const("Factors.one"))
    six = fmul(_num(2), _num(3), Const("prime_two"), three)
    twelve = fmul(_num(2), _num(6), Const("prime_two"), six)
    tc.check(twelve, factors(_num(12)))
    # and the same proof really is a product of primes, hence non-zero
    tc.check(app_n(Const("factors_ne_zero"), [_num(12), twelve]),
             App(Const("Not"),
                 App(App(App(Const("Eq", (level_one(),)), Const("Nat")),
                     _num(12)), Const("Nat.zero"))))


def test_le_bit_specifications_are_kernel_checked(primes_env):
    env, _ = primes_env
    tc = TypeChecker(env)
    bit = Const("Bit")
    one = Const("Bit.one")
    zero = Const("Bit.zero")
    le = lambda a, b: app_n(Const("Nat.le"), [a, b])  # noqa: E731
    not_ = lambda p: App(Const("Not"), p)  # noqa: E731
    expected = {
        "le_bit_true": to_de_brujin(
            npi("a", Nat, npi("b", Nat,
                nimp(
                    napp(napp(nconst("Eq", level_one()), nconst("Bit")),
                         napp(napp(nconst("le_bit"), nvar("a")), nvar("b")),
                         nconst("Bit.one")),
                    napp(napp(nconst("Nat.le"), nvar("a")), nvar("b"))))), []),
        "le_bit_false": to_de_brujin(
            npi("a", Nat, npi("b", Nat,
                nimp(
                    napp(napp(nconst("Eq", level_one()), nconst("Bit")),
                         napp(napp(nconst("le_bit"), nvar("a")), nvar("b")),
                         nconst("Bit.zero")),
                    napp(nconst("Not"),
                         napp(napp(nconst("Nat.le"), nvar("a")), nvar("b")))))), []),
    }
    conv = Converter(env)
    for name, statement in expected.items():
        decl = env.get(name)
        assert isinstance(decl, TheoremDecl)
        assert conv.is_def_eq(decl.type, statement)
        tc.check(decl.value, decl.type)
        assert env.transitive_axioms(name) == []

    cases = [
        (0, 0, one, True),
        (0, 3, one, True),
        (2, 2, one, True),
        (2, 3, one, True),
        (3, 2, zero, False),
        (1, 0, zero, False),
    ]
    for a, b, result, holds in cases:
        h = app_n(Const("Eq.refl", (level_one(),)), [bit, result])
        if holds:
            tc.check(app_n(Const("le_bit_true"), [_num(a), _num(b), h]),
                     le(_num(a), _num(b)))
        else:
            tc.check(app_n(Const("le_bit_false"), [_num(a), _num(b), h]),
                     not_(le(_num(a), _num(b))))
