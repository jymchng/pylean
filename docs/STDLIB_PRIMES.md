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
- **Lists of factors**: `product`, `all_prime`, `mul_right_cancel`,
  `Subtype` (Type-valued Sigma), `Subtype.witness`, `PrimeFactorList`,
  `exists_factors_list`, `factors_twelve`, `factors_twelve_list`.
- **Subtraction and cancellation** (added for Euclid's lemma):
  `sub_eq_of_add` (`a = b + c` gives `sub a b = c`), `mul_le_mono`,
  `add_le_cancel_left`, `mul_le_cancel_left`, `dvd_sub`
  (`a | x`, `a | y`, `y <= x` give `a | x - y`) and `lt_add_of_pos`.
- **Least witness**: `least_search`, the minimal-witness variant of
  `bounded_search` (`Exists k, k <= bound /\ P k /\ all smaller k fail`).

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

## Euclid's lemma

```text
euclid_lemma : forall p a b,
  Prime p -> p | a * b -> Or (p | a) (p | b)

prime_dvd_square     : forall p a, Prime p -> p | a * a -> p | a
prime_dvd_mul_primes : forall p q r,
  Prime p -> Prime q -> Prime r -> p | q * r -> Or (p = q) (p = r)
```

### Proof shape

The standard proofs need either Bezout's identity (a gcd with
coefficients, which needs signed integers or a division algorithm) or a
minimal-counterexample descent. This development uses a **constructive
descent on the least positive multiple**, which needs neither excluded
middle nor signed coefficients:

1. Assume `p` is prime and `p | a * b`; if `a = 0` the left disjunct is
   immediate, so assume `a <> 0`.
2. Use `least_search` (the least-witness variant of `bounded_search`)
   on `P k := 0 < k /\ p | a * k`, bounded by `p`: `p` itself is a
   witness (`p | a * p`). This gives the least positive `m` with
   `p | a * m`, together with its minimality.
3. By `strong_ind`, show `m | j` for **every** `j` with `p | a * j`:
   - if `j < m`, minimality gives a contradiction;
   - if `m <= j`, write `j = m + d`. Then
     `a * j = a * m + a * d`, and since `p` divides both `a * j` and
     `a * m`, `dvd_sub` gives `p | a * d`. The induction hypothesis on
     `d < j` gives `m | d`, hence `m | m + d = j`.
   `dvd_sub` is where the subtraction toolkit (`sub_eq_of_add`,
   `mul_le_cancel_left`, `add_le_cancel_left`) is used.
4. In particular `m | p` (because `p | a * p`) and `m | b` (because
   `p | a * b`). Since `p` is prime, `m | p` gives `m = 1` or `m = p`.
   `m = 1` means `p | a * 1 = a`, contradicting the assumption, so
   `m = p` and therefore `p | b`.

Every case split is decided by a proof (`eq_dec`, `le_total`,
`dvd_dec`); the kernel has no excluded middle and no general fixpoint, so
the descent is expressed with `Nat.rec`/`strong_ind` only.

### Corollaries

- `prime_dvd_square`: apply the lemma to `a` and `a`, then both
  disjuncts are `p | a`.
- `prime_dvd_mul_primes`: apply the lemma to `q * r`; a prime dividing a
  prime is equal to it (`prime_dvd_cases`), using `prime_ne_one`.

### What unique factorisation would need next

Euclid's lemma is the key step, but unique factorisation is not yet
stated. The remaining ingredients would be:

- **Existence of a factorisation**: every `n > 1` is a product of primes.
  Structural induction using `exists_prime_dvd` and `dvd_dec`/division
  (the quotient `n / p` needs the division algorithm or a bounded search
  plus `sub_eq_of_add`).
- **A representation of factorisations**: a list or multiset of primes,
  with a product function, and a `count`/multiplicity function. The list
  library (`pylean.stdlib.lists`) is the natural home for this.
- **Uniqueness**: induction over the list of primes using
  `prime_dvd_mul_primes` to match each prime on both sides, plus
  cancellation of equal factors. This is the step Euclid's lemma
  unlocks.
- A prime-exponent function `v_p(n)` and the statement
  `n = product of p ^ v_p(n)` would be an alternative, more computable
  formulation.

## Strong recursion into any Sort

`strong_ind` only eliminates into `Prop`. The Type-valued counterpart is
`Nat.strong_rec`, derived from `Nat.rec` and a decision-carrying sum:

```text
Sumbool A B : Type
  Sumbool.left  : A -> Sumbool A B
  Sumbool.right : B -> Sumbool A B

le_sum : (a b : Nat) -> Sumbool (a <= b) (Not (a <= b))
eq_sum : (a b : Nat) -> Sumbool (a = b) (Not (a = b))

Nat.strong_rec :
  (motive : Nat -> Sort u) ->
  (step : (n : Nat) -> ((m : Nat) -> m < n -> motive m) -> motive n) ->
  (n : Nat) -> motive n
```

`le_sum` and `eq_sum` are *definitions*, not theorems, so the kernel can
compute them on numerals; `eq_sum a a` computes to `left (Eq.refl a)`.
`Nat.strong_rec_aux n m (h : m <= n)` recurses structurally on `n`: at
`succ k` it decides with `eq_sum m (succ k)` whether `m = succ k` (then
`step` is applied to the hypothesis restricted to `j < succ k`) or, via
`le_sum m k`, whether `m <= k` (then it recurses at `k`). Termination is
by construction -- the recursive call is on the predecessor `k` and the
step only receives a hypothesis for strictly smaller arguments -- so no
general fixpoint is introduced. The computation rule holds by
definitional equality: `strong_rec 3` reduces to `step 3` with the
hypothesis restricted to `m < 3` (checked in
`tests/kernel/test_strong_rec.py`).

### What is still missing for `factor`

A computable `factor : Nat -> List Nat` is not yet in the library. With
`Nat.strong_rec` the non-structural recursion itself is available, but the
step still needs computable decision procedures and their specifications:

- `dvd` as data: a `Sumbool (dvd d m) (Not (dvd d m))` decision (a
  bounded search for the cofactor, in the style of `le_sum`/`eq_sum`);
- a least-divisor function with the proofs `1 < d` and `d | m`;
- a cofactor function with `m = d * k`;
- from those, `k < n` (needed to call the hypothesis at the proper
  divisor), then `factor n` by `Nat.strong_rec`, and the specification
  `product (factor n) = n` with all entries prime.

`Nat.strong_rec` removes the recursion obstacle; the remaining work is the
computable divisibility decision and its correctness lemmas.
## Lists of prime factors

```text
product  : List Nat -> Nat          -- product [] = 1, product (x :: xs) = x * product xs
all_prime : List Nat -> Prop       -- every element is prime

exists_factors_list :
  forall n, 1 < n -> Exists l, product l = n /\ all_prime l

Subtype A P : Sort u               -- Type-valued Sigma (A : Sort u) (P : A -> Prop)
PrimeFactorList n := Subtype (List Nat)
                        (fun l => product l = n /\ all_prime l)

factors_twelve      : PrimeFactorList 12
factors_twelve_list : Subtype.witness factors_twelve = [2, 2, 3]
```

### The representation

`PrimeFactorList n` is a **Type-valued Sigma**: it carries an actual
`List Nat` together with a proof that its `product` is `n` and that every
entry is prime. `factors_twelve` is the concrete inhabitant with list
`[2, 2, 3]`, and `factors_twelve_list` is proved by `rfl`: the kernel
evaluates the witness to `[2, 2, 3]`, so the list is really computed, not
just asserted. `factors_twelve` is a definition (not a theorem) exactly
so that this evaluation can reduce it.

`exists_factors_list` is the general existence statement, proved by
`strong_ind` on `n`: a prime divisor `p` of `n` gives `n = p * k` with
`k < n`; if `k = 1` the list is `[p]`, otherwise the induction hypothesis
gives a list for `k` and consing `p` gives one for `n`. It is stated in
`Prop` because that is what `strong_ind` produces.

### Finding: the missing kernel capability

A total *function* `Nat -> List Nat` (or `Nat -> Option (List Nat)`)
computing the factorisation cannot be defined directly with the kernel's
recursion principles:

- the only recursion is the **structural recursor** of an inductive type
  (`Nat.rec` recurses on the immediate predecessor), and
  `pylean.kernel.recursion` rejects any definition that refers to itself;
- there is **no course-of-values / well-founded recursor** for `Nat`
  into an arbitrary `Sort`, which is what `factor n` needs: its recursive
  call is at a proper divisor `k` of `n`, which is smaller but not the
  predecessor;
- `strong_ind` is derived from `Nat.rec` but lives in `Prop`, so it
  cannot produce the `List Nat` data.

A fuel-parameterised encoding (`factor_upto fuel m`, recursing on `fuel`)
is expressible in principle with `Nat.rec` plus `Bool`-valued decision
procedures (`le_bool`, `dvd_bool`) and their correctness proofs, but that
is a large separate development and is not completed here. What is
delivered instead is the strongest statement the kernel accepts today:
the computable `product`/`all_prime` predicates, the Prop-level existence
theorem over them, and a Type-valued witness evaluated on `12`.

### What uniqueness would still need

- The computable factorisation function above (or the missing recursor).
- A normal form for the witness: the current `factors_twelve` is a fixed
  list, but a general proof would need the function to be deterministic
  and to emit primes in a canonical order.
- **Euclid's lemma** (`p | a * b` gives `p | a` or `p | b`, already
  proved) to match primes across two factorisations.
- Permutation/multiset reasoning on lists to state that two factorisations
  of the same `n` are equal up to reordering.

## Computable factorisation

`src/pylean/stdlib/primes.py` also defines computable helpers over a small
two-constructor type `Bit` (the stdlib's `Bool` is declared with an extra
argument on each constructor, so `Bit` is used as the decision result):

| Name | Meaning |
| --- | --- |
| `eq_bit`, `le_bit`, `lt_bit` | decidable equality / order, as `Bit` |
| `and_bit`, `or_bit` | `Bit` connectives |
| `search_mul m d bound` | is there `k <= bound` with `m = d * k`? |
| `dvd_bit m d` | `search_mul m d m` |
| `least_from m fuel d` | least divisor of `m` in `[d, d + fuel)` |
| `least_div m` | `least_from m m 2` |
| `cofactor_aux` / `cofactor m d` | least `k` with `m = d * k` |
| `factor_fuel fuel m` | trial division, with explicit fuel |
| `factor n` | `factor_fuel n n` |

### What is proved

Only the concrete computations are kernel-checked (in
`tests/stdlib/test_primes.py`):

```text
factor 12 = [2, 2, 3]     factor 7 = [7]     factor 1 = []
product (factor 12) = 12
```

There is no general specification theorem yet. `factor` and all helpers are
axiom-free (`env.transitive_axioms(name) == []`).

### What remains (exact gap)

The general statement

```text
forall n, 1 < n -> product (factor n) = n /\ all_prime (factor n)
```

is not proved. It needs, for each helper, its correctness lemma:

- `eq_bit a b = Bit.one -> a = b` (and the corresponding negative case),
- `le_bit a b = Bit.one -> a <= b`,
- `dvd_bit m d = Bit.one -> dvd d m`,
- `1 < m -> 1 < least_div m /\ dvd (least_div m) m` (and the least-divisor
  minimality, which makes it prime),
- `dvd d m -> m = d * cofactor m d`,

and then an induction on the fuel showing that `factor_fuel` never runs out
and multiplies back to `m`. Each of these is an induction over the same
`Nat.rec` scans as the definitions; none is done yet.

`Nat.strong_rec` (PR #113) is not on `main`, so `factor` uses an explicit
fuel argument. The kernel's reducer has no sharing, so `factor_fuel` forces
the divisor and the cofactor to numerals before the recursive call;
otherwise the unevaluated argument would be recomputed at every occurrence
and `factor 12` would exceed the default reduction fuel.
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
## Computable factorisation

`src/pylean/stdlib/primes.py` also defines computable helpers over a small
two-constructor type `Bit` (the stdlib's `Bool` is declared with an extra
argument on each constructor, so `Bit` is used as the decision result):

| Name | Meaning |
| --- | --- |
| `eq_bit`, `le_bit`, `lt_bit` | decidable equality / order, as `Bit` |
| `and_bit`, `or_bit` | `Bit` connectives |
| `search_mul m d bound` | is there `k <= bound` with `m = d * k`? |
| `dvd_bit m d` | `search_mul m d m` |
| `least_from m fuel d` | least divisor of `m` in `[d, d + fuel)` |
| `least_div m` | `least_from m m 2` |
| `cofactor_aux` / `cofactor m d` | least `k` with `m = d * k` |
| `factor_fuel fuel m` | trial division, with explicit fuel |
| `factor n` | `factor_fuel n n` |

### What is proved

Only the concrete computations are kernel-checked (in
`tests/stdlib/test_primes.py`):

```text
factor 12 = [2, 2, 3]     factor 7 = [7]     factor 1 = []
product (factor 12) = 12
```

There is no general specification theorem yet. `factor` and all helpers are
axiom-free (`env.transitive_axioms(name) == []`).

### What remains (exact gap)

The general statement

```text
forall n, 1 < n -> product (factor n) = n /\ all_prime (factor n)
```

is not proved. It needs, for each helper, its correctness lemma:

- `eq_bit a b = Bit.one -> a = b` (and the corresponding negative case),
- `le_bit a b = Bit.one -> a <= b`,
- `dvd_bit m d = Bit.one -> dvd d m`,
- `1 < m -> 1 < least_div m /\ dvd (least_div m) m` (and the least-divisor
  minimality, which makes it prime),
- `dvd d m -> m = d * cofactor m d`,

and then an induction on the fuel showing that `factor_fuel` never runs out
and multiplies back to `m`. Each of these is an induction over the same
`Nat.rec` scans as the definitions; none is done yet.

`Nat.strong_rec` (PR #113) is not on `main`, so `factor` uses an explicit
fuel argument. The kernel's reducer has no sharing, so `factor_fuel` forces
the divisor and the cofactor to numerals before the recursive call;
otherwise the unevaluated argument would be recomputed at every occurrence
and `factor 12` would exceed the default reduction fuel.


### Specifications proved so far

- `is_one : Bit -> Prop` and `bit_cases : forall x, x = Bit.one \/ x = Bit.zero`
- `bit_zero_ne_one : Not (Bit.zero = Bit.one)`
- `eq_bit_true : forall a b, eq_bit a b = Bit.one -> a = b` (double induction)
- `le_bit_true : forall a b, le_bit a b = Bit.one -> a <= b`
- `le_bit_false : forall a b, le_bit a b = Bit.zero -> Not (a <= b)`

Still unproved: `dvd_bit_true`, the least-divisor minimality (`1 < least_div m`,
`least_div m | m`, and no smaller divisor), the cofactor equation
`m = d * cofactor m d` with `cofactor m d < m`, and the fuel induction giving
`product (factor_fuel f n) = n` and `all_prime (factor n)` for `1 < n` when
`f >= n`. These are inductions over the same `Nat.rec` scans as the definitions.

## Axiom footprint

Every declaration in the module has an **empty** axiom footprint:
`env.transitive_axioms(name) == []`. `tests/stdlib/test_primes.py` collects
all declarations added by `declare_primes`, asserts this for each of them,
asserts the environment contains no `AxiomDecl`, checks the shape of
`no_finite_primes`, and re-checks the stored proof terms of
`exists_prime_gt`, `no_finite_primes` and `two_distinct_primes` with the
kernel `TypeChecker`.
