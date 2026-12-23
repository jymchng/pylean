# Number theory: infinitely many primes

`src/pylean/stdlib/primes.py` extends the standard library with
divisibility, primality and factorials, and proves **Euclid's theorem**:
for every natural number `n` there is a prime `p > n`. Every proof is an
explicit term checked by the kernel; no axiom is used anywhere in the
module.

```python
from pylean.stdlib import build_stdlib

env = build_stdlib()
env.get("no_finite_primes").type
# (n : Nat) -> Exists p, And (Lt n p) (Prime p)
env.transitive_axioms("no_finite_primes")
# []
```

## Definitions

| Name | Definition |
| --- | --- |
| `Lt a b` | `Nat.le (Nat.succ a) b` (strict order as a definition, so it unfolds) |
| `dvd a b` | `Exists k, b = a * k` (Leibniz divisibility) |
| `Prime p` | `And (Lt 1 p) (forall d, dvd d p -> Or (d = 1) (d = p))` |
| `fact n` | `n!`, by `Nat.rec`: `fact 0 = 1`, `fact (succ n) = fact n * succ n` |

`Exists` is the `Prop`-valued sigma from `pylean.logic.propositions`.

## The toolbox

`nat.py` already provides `Nat.pred`, `Nat.sub`, the arithmetic lemmas
(`add_comm`, `add_assoc`, `mul_comm`, `mul_assoc`, `right_distrib`,
`mul_succ`, `succ_mul`, ...) and `le_trans`. `primes.py` adds what the
development needs on top of that:

- **Order**: `succ_inj`, `le_antisymm`, `le_total`
  (`Or (a <= b) (succ b <= a)`), `le_succ_succ`, `le_succ_cases`
  (`a <= succ b` gives `a <= b` or `a = succ b`), `le_zero`,
  `lt_of_le_ne`, `not_succ_le_self`, `exists_add_of_le`
  (`a <= b` gives `b = a + k`) and `eq_dec`.
- **Arithmetic**: `add_left_cancel`, `add_right_cancel`, `add_eq_zero`,
  `mul_eq_zero`, `mul_ne_zero`.
- **Divisibility**: `dvd_refl`, `dvd_trans`, `dvd_zero`, `zero_dvd`,
  `one_dvd`, `dvd_add`, `dvd_mul_left`, `dvd_mul_right`, `dvd_le`
  (a positive multiple is at least the divisor) and `dvd_one`.
- **Primality**: `prime_gt_one`, `prime_dvd_cases`, `prime_ne_zero`,
  `prime_ne_one`.
- **Factorial**: `fact_pos`, `fact_gt_one`.
- **Factorisations**: `Factors` (inductive), `factors_of_prime`,
  `factors_ne_zero`, `exists_factors`, `prime_two`, `prime_three`,
  `not_two_dvd_three`.

## Strong induction

The kernel has no general fixpoint: recursion must go through an
inductive type's recursor (`pylean.kernel.recursion`). Strong induction is
therefore *derived* from `Nat.rec` rather than assumed:

```text
strong_ind : forall P,
  (forall n, (forall m, m < n -> P m) -> P n) -> forall n, P n
```

The proof recurses on the stronger motive

```text
Q n  :=  forall m, m <= n -> P m
```

- `Q 0`: `m <= 0` forces `m = 0`, and `P 0` follows from the hypothesis
  (there is no `m < 0`).
- `Q (succ k)` from `Q k`: split `m <= succ k` with `le_succ_cases`. If
  `m <= k`, apply `Q k`. If `m = succ k`, use the hypothesis for
  `succ k`: every `j < succ k` satisfies `j <= k`, so `Q k` supplies
  `P j`.

Finally `Q n n` with `n <= n` gives `P n`. This is the standard
minimal-counterexample argument, constructively and without a new axiom.

## Deciding divisibility

The proof of the prime-divisor lemma needs to case-split on whether a
number has a *proper divisor*, so the module provides proof-producing
decision procedures:

- `le_dec` from `le_total` plus `not_succ_le_self`, `lt_dec` from
  `le_dec`, `eq_dec` by double induction, and `dec_and` / `dec_not`.
- `bounded_search`:
  ```text
  forall P, (forall k, P k \/ Not (P k)) -> forall bound,
    (Exists k, k <= bound /\ P k) \/ (forall k, k <= bound -> Not (P k))
  ```
  by `Nat.rec` on `bound` (the step decides `P (succ bound)` and otherwise
  weakens the negative branch with `le_succ_cases`).
- `dvd_dec : forall a b, Or (a | b) (Not (a | b))`. For `a = 0` this is
  `b = 0`; for `a = succ a'` search `k <= b` for `b = succ a' * k`
  (any witness is bounded because `k <= succ a' * k`).

## Euclid, in stages

1. **`exists_prime_dvd`**: `1 < n -> Exists p, Prime p /\ p | n`.
   By `strong_ind`: search the proper divisors `1 < d < n` of `n`
   (`bounded_search` over `dvd_dec`). If one exists, recurse on `d` and
   transfer the prime divisor with `dvd_trans`. If none exists, every
   divisor of `n` is `1` or `n` (using `dvd_le`), so `n` itself is prime.
2. **`prime_dvd_fact`**: `Prime p -> p <= n -> p | n!`.
   Induction on `n`. If `p <= m`, multiply the inductive hypothesis by
   `succ m` (`dvd_mul_right`). If `p = succ m`, then `p` divides
   `fact m * p` directly.
3. **`not_prime_dvd_succ`**: `1 < p -> p | a -> p | succ a -> False`.
   Writing `a = p * k` and `succ a = p * l`, the auxiliary
   `mul_succ_ne_mul` shows `p * l = succ (p * k)` is impossible for
   `1 < p` by induction on `l` (cancelling `p` with `add_right_cancel`).
4. **`exists_prime_gt`**: `Exists p, n < p /\ Prime p`.
   `n! + 1 > 1`, so it has a prime divisor `p`. If `p <= n`, then
   `p | n!` and `p | n! + 1`, contradicting `not_prime_dvd_succ`.
   `le_total` makes the case split constructive.
5. **`no_finite_primes`**:
   ```text
   no_finite_primes : (n : Nat) -> Exists p, And (Lt n p) (Prime p)
   ```
   is `exists_prime_gt` under the name the theorem is known by.
6. **`two_distinct_primes`** (non-vacuity):
   ```text
   Exists p, Exists q, Prime p /\ Prime q /\ p <> q
   ```
   take a prime `p` (from `exists_prime_gt 0`) and a prime `q > p`.

## Prime factorisations

```text
Factors n : Prop                      -- inductive
  Factors.one : Factors 1
  Factors.mul : Prime p -> Factors m -> Factors (p * m)

exists_factors : forall n, 1 < n -> Factors n
factors_of_prime : Prime p -> Factors p
factors_ne_zero  : Factors n -> Not (n = 0)
prime_two : Prime 2
prime_three : Prime 3
```

### Why an inductive predicate

The kernel has no general fixpoint, and `strong_ind` eliminates only into
`Prop`, so a *function* `Nat -> List Nat` returning the prime factors
(which would need well-founded recursion plus division) cannot be defined
in this standard library. A `Prop`-valued inductive is what the kernel can
express: `Factors n` is the proposition "`n` is a product of primes", its
constructors are exactly the two ways to build such a product, and a
proof of `Factors n` is a usable witness that can be inspected by
elimination.

### Proof shape

`exists_factors` is by `strong_ind` on `n`:

1. `exists_prime_dvd` (stage 2 of the infinitude development) gives a
   prime `p` with `p | n`, hence `n = p * k`.
2. `k < n`: `k <= p * k = n`, and `k <> n` because `k = n` would give
   `n = p * n`, forcing `p = 1` (cancelling `n <> 0`), contradicting
   primality.
3. If `k = 1`, `Factors.mul p 1 hp Factors.one` is a witness for
   `p * 1 = n`.
4. If `k <> 1`, then `1 < k`, and the induction hypothesis at `k < n`
   gives `Factors k`; `Factors.mul` combines it with `Prime p`.

`factors_ne_zero` is proved by eliminating `Factors`: a product of primes
is non-zero (`mul_ne_zero` and `prime_ne_zero`).

### Concrete primes and factorisations

`prime_two` and `prime_three` are derived from `exists_prime_dvd`:
a prime divisor of `2` is at most `2` and at least `2`, hence `2`; for
`3` the divisor is `2` or `3`, and `2 | 3` is refuted by enumerating the
cofactor (`not_two_dvd_three`). The test then builds, and the kernel
checks,

```text
12 = 2 * (2 * 3)   as   Factors.mul 2 6 prime_two
                          (Factors.mul 2 3 prime_two
                             (Factors.mul 3 1 prime_three Factors.one))
```

which is a proof of `Factors 12`, not merely an inhabited proposition.

### What uniqueness would still need

`Factors` is `Prop`-valued (it has `Nat` fields), so by the singleton rule
it can only be eliminated into `Prop`: one cannot extract the multiset of
primes from a `Factors` proof as data. Uniqueness of factorisation would
therefore need:

- A **Type-valued representation** of a factorisation (e.g.
  `List Nat` of primes with a `product : List Nat -> Nat` function), plus
  a proof that every `Factors n` can be represented that way.
- **Euclid's lemma** (`p | a * b` gives `p | a` or `p | b`, PR #110) to
  match a prime on one side of a product with a prime on the other.
- **Permutation/multiset reasoning** over lists: if
  `product ps = product qs` and all entries are prime, then `ps` and `qs`
  are permutations. This is the actual uniqueness statement; it needs the
  list library and a cancellation argument for equal prime factors.
- Alternatively a **prime-exponent function** `v_p(n)` with
  `n = product p ^ v_p(n)`, which needs division by primes.

## Axiom footprint

Every declaration in the module has an **empty** axiom footprint:
`env.transitive_axioms(name) == []`. `tests/stdlib/test_primes.py` collects
all declarations added by `declare_primes`, asserts this for each of them,
asserts the environment contains no `AxiomDecl`, checks the shape of
`no_finite_primes`, and re-checks the stored proof terms of
`exists_prime_gt`, `no_finite_primes` and `two_distinct_primes` with the
kernel `TypeChecker`.
