# Type theory

The kernel implements a subset of the Calculus of Inductive Constructions
with an impredicative `Prop`. This is the rule listing checked in
`src/pylean/kernel/typecheck.py` and `src/pylean/kernel/inductives.py`.

## Judgements

```
Γ ⊢ e : A        e has type A in local context Γ
Γ ⊢ A : Sort l   A is a type at universe level l
```

`Γ` is a `LocalContext`, innermost declaration first. `Var(0)` refers to
the first entry.

## Terms

```
e ::= Sort l | Var i | Const c ls | App f a | Lam x A b | Pi x A B | Let x A v b | Meta m
```

## Core rules

**Sort**

```
Γ ⊢ Sort l : Sort (succ l)
```

**Variable**

```
Γ(Var i) = A
--------------
Γ ⊢ Var i : A
```

**Constant**

```
c : A  (declared with universe parameters ls)
---------------------------------------------
Γ ⊢ Const c ls : A[ls]
```

The number of levels must match the declaration.

**Lambda**

```
Γ ⊢ A : Sort l      Γ, x : A ⊢ b : B
--------------------------------------
Γ ⊢ Lam x A b : Pi x A B
```

**Pi**

```
Γ ⊢ A : Sort l1     Γ, x : A ⊢ B : Sort l2
------------------------------------------
Γ ⊢ Pi x A B : Sort (imax l1 l2)
```

`imax l zero = zero` makes `Prop` impredicative:
`Pi A : Type, A -> Prop` still lands in `Prop`.

**Application**

```
Γ ⊢ f : Pi x A B      Γ ⊢ a : A
-------------------------------
Γ ⊢ f a : B[a/x]
```

The function type is reduced to weak-head normal form first; a non-function
is an `application` error.

**Let**

```
Γ ⊢ A : Sort l    Γ ⊢ v : A    Γ, x : A := v ⊢ b : B
----------------------------------------------------
Γ ⊢ let x : A := v in b : B
```

**Metavariable**

```
m ∈ MetaContext,  type(m) = A
------------------------------
Γ ⊢ Meta m : A
```

Without a `MetaContext` the kernel rejects a metavariable (`kind="meta"`).
An assigned metavariable is dereferenced during conversion.

## Checking rules

`check(e, A)` accepts `e` in one of two ways:

1. If `e` is a `Lam` and `A` reduces to `Pi x B C`, check the lambda domain
   against `B` by definitional equality and check the body against `C`
   under the binder.
2. Otherwise infer `B` from `e` and require `B ≡ A` (definitional
   equality, [DESIGN.md](DESIGN.md)).

## Declarations

```
DefDecl / TheoremDecl:  Γ ⊢ type : Sort l    Γ ⊢ value : type
AxiomDecl:              Γ ⊢ type : Sort l
```

Inductive declarations additionally require constructor validation,
strict positivity, the `Prop` discipline and the elimination check
(`kernel/inductives.py`).

## Elimination and universes

A recursor for an inductive `I` in `Prop` without large elimination may
only eliminate into `Prop`: the motive's result level must be zero.
Data inductives and subsingleton propositions may eliminate into any
universe. See *singleton elimination* in [GLOSSARY.md](GLOSSARY.md).

## Reduction

Typing is up to the following definitional equalities: beta, delta, iota
and zeta reduction, eta for lambdas, and universe-level normalisation.
There is no proof irrelevance rule: two proofs of the same proposition
are not definitionally equal unless they reduce to the same term.
