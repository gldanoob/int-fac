# p-adic, CRT and Hensel-lifting relation sources for factoring

Status: 30 November 2026. Companion to
[faster-factoring-landscape.md](faster-factoring-landscape.md) and
[sub-190-survey.md](sub-190-survey.md). Scope: classical, general `N`,
one input from scratch. The question is whether congruences modulo prime
powers, Chinese-remainder constructions, or p-adic/Hensel lifting can
supply **square relations or factor certificates** without NFS-style
smoothness, and at what `L[1/3,c]` cost.

## 0. Verdict

**No such source is known, and none of the three mechanisms changes the
load-bearing quantity.**

- A congruence modulo a prime power `p^k` with `p ∤ N` is a polynomial-time
  function of public data. It carries **zero** information about the
  factorization. A congruence modulo `N^k` is public by definition.
- CRT is a **decoder**, not a source. Its input is a residue modulo a
  divisor of `N`; the CRT decomposition `Z/N ≅ ∏ Z/p_i^{e_i}` is
  polynomial-time equivalent to the factorization itself (Lemma 2.2).
  "Using CRT to factor" therefore consumes the answer as an input.
- Hensel lifting reduces a root modulo `p^k`. It does **not** reduce the
  archimedean size of the integers that must be smooth. That size is the
  only quantity that sets the `L`-exponent (Lemma 1.1).

Consequently every scheme below is either

- an `L[1/2]` method (the Hensel/CRT sieve is the quadratic sieve),
- a terminal step inside NFS that **inherits** `1.923` / `1.9019` and is
  strictly subdominant in the ledger, or
- circular / oracle-based, with no known way to produce the oracle answer.

**No scheme gives a general-`N`, per-input constant below `1.90`, and no
scheme is sub-`L[1/3]`.** The exact missing theorem is stated in §5. It is
not a CRT or p-adic theorem: it is a new **small-representative
congruence supply** with `α < 2/3`, which would already be a new
NFS-quality norm source.

Throughout, `x = ln N`, `ℓ = ln x`, and
`L_N[α,c] = exp((c+o(1)) x^α ℓ^{1-α})`. `L[c]` means `L_N[1/3,c]`.
Tags: **[proved]**, **[elementary]**, **[heuristic]**, **[open]**.

## 1. The master ledger: value size is the exponent

### 1.1 Definition of a relation source

A relation source produces integers `V_j` and certificates that
`V_j ≡ 0` in a quotient that yields a square congruence modulo `N`. In
the Dixon/QS encoding the certificate is `N | V_j`, with
`V_j = x_j² - a_j`; the useful part is the smooth value `a_j`. In the NFS
encoding there is no individual `N`-divisibility: the values are norms
`Norm(a-bα)` and `a-bm`, and a square congruence is assembled from a
product over many relations via `α ↦ m mod N`.

In both encodings a relation is useful only when its value factors over a
factor base. The cost is therefore set by

```
alpha  := the L-exponent of the value size,  log|V| = a x^alpha ℓ^(1-alpha),
beta   := log B / (x^(alpha/2) ℓ^(1-alpha/2)).
```

### 1.2 The saddle point **[heuristic]**

**Lemma 1.1.** Assume the standard relation heuristics: values behave as
random integers of the stated size, Dickman's law
`-log ρ(u) = u log u (1+o(1))` applies with `u = log|V|/log B`, the factor
base has `exp((1+o(1)) log B)` elements, about `log B` relations are
needed, and the linear algebra is quadratic in the number of columns.
Then the total cost is

```
L_N[ alpha/2, c(alpha) ],      c(alpha) = sqrt(2 a alpha).
```

*Sketch.* Write `log B = β x^{α/2} ℓ^{1-α/2}`. Then
`u = (a/β)(x/ℓ)^{α/2}` and `log u = (α/2)ℓ + O(\log ℓ)`, so
`u log u = (aα/(2β)) x^{α/2} ℓ^{1-α/2}`. Relation collection costs
`exp(log B + u log u)`, the linear algebra costs `exp(2 log B)`, and the
two are equal at `β = sqrt(aα/2)`, giving `c(α) = sqrt(2aα)`. ∎

The formula reproduces the known cases. For the quadratic sieve the values
are `x²-N ≈ N^{1/2}` on the sieve interval, so `α = 1`, `a = 1/2`, and
`c = sqrt(2·(1/2)·1) = 1`, i.e. `L[1/2,1]`. For NFS the optimized norm
size is on the `L[2/3]` scale, so `α = 2/3` and the exponent is `1/3`; the
constant is the usual two-sided norm ledger (`1.923` GNFS, `1.9019` MNFS).

**Corollary 1.2.** A smoothness-based method is sub-`L[1/3]` exactly when
its relation values satisfy `α < 2/3`. For a source calibrated to a
constant `c_0` at `α = 2/3`, **holding the norm coefficient `a` fixed**,
dropping below `1.90` requires

```
alpha  <  (2/3) (1.90 / c_0)^2.
```

For `c_0 = 1.9229994` (GNFS) this is `α < 0.65081`; for
`c_0 = 1.9018836` (MNFS) it is `α < 0.66535`. Since
`c ∝ sqrt(alpha)`, a `2.4%` reduction of the value-size exponent buys the
`1.2%` constant reduction from `1.923` to `1.90`.

This is the whole ledger in one line: **the exponent is half the
`L`-exponent of the value size.** Everything below is an audit of which
mechanism, if any, changes `α`.

## 2. Four structural facts, and one asymmetry

### 2.1 Public prime powers carry no factor information **[elementary]**

Let `p ∤ N`, let `k ≥ 1`, and let `F ∈ Z[X]` have public coefficients and
fixed degree. The roots of `F` modulo `p^k` are computable in
`poly(k log p)` bit operations: factor `F` modulo `p`, then Hensel-lift
each simple root. The answer is a function of `N mod p^k`, which is
public. Therefore:

- the transcript of any number of such queries is computable in
  polynomial time from `N` alone;
- it therefore adds **no computational content**: an algorithm that makes
  only such queries and polynomial work is a polynomial-time algorithm in
  `N`. It cannot certify a factor that is not already a polynomial-time
  function of `N`. (This is a reduction, not an information-theoretic
  independence claim about the number `N` itself.)

Equivalently, for `gcd(M,N)=1` the CRT isomorphism
`Z/(MN) → Z/M × Z/N` makes a residue modulo `M` independent of the second
coordinate. Local data at moduli coprime to `N` cannot encode which prime
powers divide `N`.

This is an information statement, not a time lower bound. It does say
that a "CRT relation source" built from small public primes has no
computational content: all of the difficulty would have to be supplied by
some other, non-public operation.

### 2.2 CRT decomposition is equivalent to factoring **[proved, classical]**

The following are randomized polynomial-time equivalent:

1. factor `N`;
2. exhibit a nontrivial idempotent `e² ≡ e (mod N)`, `e ∉ {0,1}`;
3. exhibit `u` with `u² ≡ 1 (mod N)`, `u ∉ {±1}`;
4. answer a square-root oracle on random squares modulo `N`;
5. exhibit the CRT decomposition `Z/N ≅ ∏ Z/p_i^{e_i}`.

*Proof.* `(2)⇒(1)`: `gcd(e,N)` is proper. `(1)⇒(2)`: CRT gives
`e ≡ 1 mod p_1^{e_1}`, `e ≡ 0` on the other components.
`(3)⇔(2)`: `u ↦ (u+1)/2` for odd `N`. `(1)⇒(4)`: Hensel/Tonelli–Shanks
locally, then CRT. `(4)⇒(1)`: query `a²`; a returned root `r` satisfies
`r ≡ ±a` at each prime power, so with probability at least `1/2` the signs
differ and `gcd(r-a,N)` splits. `(5)⇔(2)` is the standard idempotent
description of a product decomposition. ∎

This is Rabin's equivalence. The important direction for this note is
`(1)⇒(4)` and `(1)⇒(5)`: **CRT and Hensel are the easy directions.** A
scheme that "constructs the CRT decomposition" or "lifts the local square
roots and combines them" has already assumed a factorization.

The one non-circular use of Hensel/CRT in factoring is inside NFS: the
square root is taken in the **auxiliary** ring of integers `Z[α]`, not in
`Z/N`, and the map `α ↦ m mod N` converts the algebraic square into a
square congruence. That step is legitimate because `α` is a formal root of
a public polynomial, and the square is built from the relation product,
not from the factorization of `N`. Its cost is analysed in §3.4.

### 2.3 Planting prime powers is anti-helpful **[proved]**

**Lemma 2.3.** Let `V ∈ Z`, `N | V`, and `M | V` with `gcd(M,N)=1`.
Then `NM | V`. If `V ≠ 0`, then `|V| ≥ NM`.

In the Dixon encoding `V = x² - a`, the smooth object is `a = x² mod N`,
which already has size `N` (`α = 1`). Planting prime powers into the
multiplier `k = (x²-a)/N` multiplies the search range by `M` and leaves
`a` unchanged. It cannot reduce `α`. If `V = 0`, then `x² = a` over `Z`,
which factors `a`, not `N`; at most one `x` per `a` is of this type.

Thus "smoothness replaced by planted divisibility" fails at the first
step: the planted factors are in the wrong integer.

### 2.4 More `N`-adic precision is worse **[heuristic, same hypotheses as NFS]**

Suppose one finds `f` with `f(m) ≡ 0 (mod N^e)` and runs the NFS ledger.
Replacing `N` by `M = N^e` gives `log M = e x` and
`log log M = ℓ + O(1)`, so

```
L_M[1/3, c_0] = exp( c_0 (e x)^{1/3} ℓ^{2/3} ) = L_N[1/3, e^{1/3} c_0].
```

The constant is multiplied by `e^{1/3}`: `2^{1/3} = 1.2599`,
`3^{1/3} = 1.4422`, `4^{1/3} = 1.5874`. Working modulo `N²` costs about
`2.4228`, not `1.923`. Higher `N`-adic precision is not a resource; it is
a penalty. This is why the useful direction in §2.5 is the opposite one.

### 2.5 p-adic (low) information is the wrong direction **[proved / open]**

Hensel lifting produces **low-order** (`p`-adic) information. The useful
lattice theorems consume **archimedean smallness**. The asymmetry is
concrete.

- **Low bits, elementary [proved].** Let `p,q` be odd. If `p mod 2^k` is
  known and `2^k > p+q` (so `k > b/2` for a balanced semiprime), then
  `q ≡ N p^{-1} (mod 2^k)`, hence `s = p+q` is known modulo `2^k` and, since
  `s < 2^k`, exactly. Then `p,q` are the roots of `X² - sX + N`.
- **High bits [proved, Coppersmith].** If the top `b/4` bits of `p` are
  known for a balanced `N = pq`, the unknown offset `|x| < N^{1/4}` and
  Coppersmith's small-root theorem factors `N` in polynomial time.
- **Below a constant fraction [open].** No `o(b)`-bit theorem is known in
  either direction. An oracle giving a constant fraction of the bits would
  factor; producing those bits is the problem.

Hensel lifting gives low digits of a value modulo a **public** modulus,
not low digits of a hidden factor. The latter would already be an oracle;
the former is public arithmetic.

## 3. The candidate schemes, modelled

Each subsection gives: the query, its information, the number of
congruences needed, the lifting/assembly cost, and the resulting exponent.
The numbers feed the consolidated table in §4.

One congruence supplies **one `GF(2)` coordinate**: the parity of one
prime's exponent in one value. A relation needs *all* coordinates of that
value, i.e. its complete factorization over the factor base. A p-adic
congruence is therefore at best one marking event in a sieve; it is never
a relation by itself. The number of congruences needed per relation is the
number of distinct prime factors of the value, and collecting them all at
once is exactly the sieve. This is the query-count model behind every row
below.

### 3.1 Hensel sieve (= the quadratic sieve)

Choose a factor base of primes `p ≤ B`. For each `p`, compute the roots of
`x² ≡ N (mod p)` and Hensel-lift them to `p^k` up to the sieve precision.
Use them to mark the `x` with `p^k | x² - N`, and keep the `x` for which
`x² - N` is `B`-smooth. Solve the resulting `GF(2)` system.

- **Per query:** one root modulo `p^k`, `k log₂ p` bits. The factor
  information is `0` by §2.1.
- **Number needed:** one sieve per relation; `π(B)+1 ≈ L[1/2,0.5]`
  relations for a dependency; the smooth-value supply is the cost.
- **Lifting cost:** `O(k log² p)` per prime, `O(b log b)` bit operations
  in total for the whole base. Polynomial; not an `L`-row.
- **Exponent:** `L[1/2,1]` (values of size `N^{1/2}`, `α = 1`).

This is the honest "Hensel-lifting relation source." It is the quadratic
sieve with a p-adic root finder. It is not `L[1/3]` at all.

### 3.2 Multi-modulus CRT root assembly

Compute roots modulo many prime powers `p_j^{k_j}`, combine by CRT to a
residue `r mod M`, and reduce modulo `N`.

- If `gcd(M,N)=1`, `r mod N` is independent of the factorization
  (§2.1). No certificate.
- If `M` includes a prime power dividing `N`, the construction needs that
  prime power, i.e. a factor (§2.2).
- If one instead searches random `x` for `x² ≡ 1 (mod N)`, the success
  probability is `2^{ω(N)}/N` for squarefree `N` (there are `2^{ω(N)}`
  square roots of `1`), so the trial count is `N/2^{ω(N)} = exp(x(1-o(1)))`.
  This is fully exponential, worse than `L[1/2]`.

- **Exponent:** no better than §3.1; generically exponential.

CRT assembly buys nothing at leading order. This is also why the
large-prime variation in NFS—the one place where CRT-like cycle finding is
used—has a **zero leading-order gain**: the density improvement is exactly
consumed by the label charge
([smoothness-constant-shaving.md](smoothness-constant-shaving.md) §3, eq.
(3.4)–(3.5)).

### 3.3 `N`-adic Hensel of an NFS root

Given `f(m) ≡ 0 (mod N)`, one may Hensel-lift the root modulo `N²`, `N³`,
…. The lift is cheap (`O(e)` Newton steps, polynomial bit work), and the
lifted root is a deterministic polynomial-time function of the public data
`(f, m mod N, N)`. By §2.4 the ledger constant becomes `e^{1/3} c_0`.
Higher precision strictly worsens the exponent.

- **Information:** no factor content (the lift is computed from public
  data).
- **Exponent:** `L[1/3, e^{1/3}·1.923] ≥ 2.42` for `e ≥ 2`.

### 3.4 The NFS terminal algebraic square root

This is the only place where Hensel/CRT genuinely contributes. Given a
dependency among relations, compute
`γ ∈ Z[α]` with `γ² = ∏ (a_i - b_i α)`:

1. factor the product over prime ideals (known from the relation
   factorizations);
2. for each prime ideal `P` with odd exponent, compute a square root of
   the corresponding element modulo a sufficient power of `P`, by Hensel;
3. combine the local roots by CRT in `Z[α]`;
4. reduce `γ` modulo `N` through `α ↦ m`, and take a gcd.

- **Query:** not an oracle query; one lift per prime ideal with odd
  exponent.
- **Number needed:** at most the number of prime factors of the product,
  `≈ |S| · log(norm)/log B ≈ B·u = L[1/3, β+o(1)]`.
- **Cost:** standard treatments put this step at `L[1/3,c_sq]` with
  `c_sq < 1.5`; the optimized accounting (number of prime ideals
  `≈ B·u`) gives `c_sq ≈ β ≈ 0.95`. Either way it is strictly below the
  binding `1.923`/`1.9019` rows.
- **Exponent:** inherits the NFS constant; it does not change it.

The repository's r44 ledger prices "sparse solve and extraction"
(including the Hensel reconstruction) at `1.8896`, below its binding row
`1.94314031`
([randomized-epoch-blueprint.md](randomized-epoch-blueprint.md), row S8;
[r44-timer-variants.md](r44-timer-variants.md)). So even in the most
detailed internal model, the p-adic reconstruction has slack and cannot
be the route below `1.90`.

Two cautions on this scheme:

- It produces a **square congruence**, not a factor. The fruitfulness step
  is the same conditional step as in NFS
  ([coppersmith-mnfs-constant.md](coppersmith-mnfs-constant.md) §4). Hensel
  does not address it.
- The algebraic square root is not a source of relations; it consumes the
  relation matrix.

### 3.5 Approximate-divisor / p-adic Coppersmith

Suppose an oracle gives `p mod s` for a divisor `p | N` with
`s > N^{1/4+ε}` (or the top `b/4` bits). Then
Coppersmith/Howgrave-Graham/Cohn–Heninger recover `p` in polynomial time;
the repo records the CGHN corollary in
[order-and-crt-reductions.md](order-and-crt-reductions.md).

- **Information per query:** `log s > (1/4+ε)b` bits. This is the
  information the lattice needs; the remaining ambiguity is removed by
  the divisibility condition `p | N`.
- **Number of queries:** one residue modulo a divisor of size `> N^{1/4+ε}`.
- **Cost after the oracle:** polynomial.
- **The gap:** no public operation produces that residue. A p-adic lift
  modulo a **public** prime power is not a residue modulo a **divisor** of
  `N`.

The same boundary appears in the `N`-adic setting: Howgrave-Graham's
theorem needs `f(r) ≡ 0 (mod b)` for an unknown `b | N` with `b ≥ N^β`
**and** `|r| ≤ N^{β²/δ}`. The second condition is archimedean. Hensel
supplies precision modulo `p^k`, not a small real representative.

### 3.6 CRT decomposition to run a function-field-sieve analogue

`Z/N ≅ ∏ Z/p_i^{e_i}` would give a product of fields, the closest integer
analogue of the finite-field setting where FFS reaches
`L[1/3,1.526]`. Two independent obstructions:

1. **Constructing the decomposition is factoring** (§2.2). This is
   circular, not merely hard.
2. **Even with it, the characteristics are large.** The components are
   `F_{p_i}` with `p_i` of size up to `N`, not a small fixed `q`. The FFS
   saving comes from a small base field and Frobenius; a large prime field
   has neither. This is the same obstruction isolated in
   [ffs-transfer.md](ffs-transfer.md) §§4.1–4.2.

So the CRT route to an FFS analogue fails twice: it needs the answer, and
the answer would not have the required structure.

### 3.7 Oracle rows: order, totient, divisor sums

These carry real information and have strong reductions, but no source.

| Oracle | Reduction | Queries | Status |
|---|---|---|---|
| order multiples for small prime bases | Bach + Dirichlet GRH: deterministic poly factoring beyond the oracle; at most `b` queries ([order-and-crt-reductions.md](order-and-crt-reductions.md)) | `O(b)` | no known source |
| one exact `φ(N)` | Miller/Źrałek: deterministic poly factoring under GRH | 1 | no known source |
| factored `φ(N)` | Źrałek Thm 8.1: `L[1/3,1]` | 1 | no known source |
| chosen totients | Źrałek 2019: `L[1/3,72^{-1/3}]` | `O(1)` per level | no known source |
| `O(b/log b)` consecutive `σ(N^j)` | complete factorization in poly time ([divisor-sums-on-powers.md](divisor-sums-on-powers.md)) | `O(b/log b)` | answers cost `O(b²/log b)` bits each; production open |

These are **information contracts**, not algorithms. Producing the first
answer is at least as hard as the factoring problem they solve. In
particular `σ(N^j)` for arbitrary `N` is not available by Hensel or CRT;
the divisor-sum note says so explicitly ("Producing these divisor sums on
unrestricted inputs remains open here").

## 4. Consolidated ledger

`α` is the `L`-exponent of the value size from Lemma 1.1;
`exp.` is the resulting complexity. "info/query" is factor information,
not answer length.

| Scheme | Info/query | Congruences needed | Lifting/assembly cost | `α` | Exp. | `< 1.90`? |
|---|---|---:|---|---:|---|---|
| Hensel sieve / QS | `0` | `π(B)+1 ≈ L[1/2,0.5]` | `O(b log b)` | `1` | `L[1/2,1]` | no (not `L[1/3]`) |
| multi-modulus CRT root | `0` if `gcd(M,N)=1` | — | `poly(b)` | `1` | `L[1/2,1]` or none | no |
| planted-divisibility relation | `0` | one per planted prime | `O(k log²p)` | `1` | `≥ L[1/2]` | no |
| `N`-adic Hensel of NFS root | `0` | — | `O(e)` Newton | `2/3` | `L[1/3,e^{1/3}·1.923]` | no |
| NFS terminal Hensel+CRT | — | `1` per prime ideal, `L[1/3,β]` | `L[1/3,β]` | `2/3` | inherits `1.923`/`1.9019` | no |
| CRT idempotent | `b` bits, needs factor | `ω(N)` local | `poly` given factor | — | circular | — |
| random `x²≡1` search | `1` bit/trial | `N/2^{ω(N)}` trials | `poly` | `1` | `exp(x(1-o(1)))` | no |
| MSB oracle, `b/4` bits | `b/4` | `1` | Coppersmith `poly` | — | poly given oracle | no source |
| LSB oracle, `b/2` bits | `b/2` | `1` | elementary `poly` | — | poly given oracle | no source |
| order/totient oracle | `Θ(b)` | `O(b)` | — | — | poly given oracle | no source |
| `σ(N^j)` block | `Θ(b)` total | `O(b/log b)` | — | — | poly given oracle | no source |

The best exponent produced by a p-adic/CRT **mechanism itself** is
`L[1/2,1]`. The best exponent it can inherit is MNFS's `1.9019`, which it
neither improves nor needs to improve: the terminal row is already slack.

## 5. Can any of this give below `1.90` or sub-`L[1/3]`?

**No, on present knowledge.** But "no" here means "no known construction,"
not "proved impossible." The precise boundary is the following.

**The obstruction in one sentence.** The exponent is a function of the
archimedean size of the smooth representative (Lemma 1.1); CRT and Hensel
change the modulus and the p-adic precision but never that size, and every
CRT object that would encode a factor — a nontrivial idempotent, a
nontrivial `sqrt(1)`, the decomposition `Z/N ≅ ∏ Z/p_i^{e_i}` — is
polynomial-time equivalent to the factorization itself.

### 5.1 The exact missing theorem

> **(SRC) Small-representative congruence supply.** There is a
> polynomial-time-constructible family `(x_j, a_j)` with
> `x_j² ≡ a_j (mod N)`, `0 < |a_j| < exp(x^α)`, `α < 2/3`, such that the
> `a_j` factor over a factor base of size
> `exp(x^{α/2} ℓ^{1-α/2})`, the number of relations reaches the factor-base
> size, and a nontrivial dependency yields a factor with non-negligible
> probability.

By Lemma 1.1, `(SRC)` with any `α < 2/3` gives a sub-`L[1/3]` method, and
with `α ≤ 0.6508` (GNFS-calibrated) or `α ≤ 0.6653` (MNFS-calibrated) it
gives a constant below `1.90`.

`(SRC)` is **not** a statement about CRT or p-adic lifting. It is exactly
the statement that some algebraic source produces smooth values on the
`L[α]` scale with `α < 2/3`. The NFS family supplies it at `α = 2/3`;
nothing else does. A proof would be a new norm/height theorem, not a
congruence trick.

### 5.2 What each mechanism would have to deliver

- **Congruences modulo prime powers.** To get `(SRC)` from `p^k | a`, the
  modulus `p^k` must divide the *smooth value* `a`, not the multiplier.
  But `a = x² mod N` is determined by `x`, and forcing `p^k | a` for many
  `p` is exactly the sieve; the value still has size `N`. Planting into
  the multiplier is anti-helpful (Lemma 2.3). To get `α < 2/3` one would
  need `p^k | a` with `∏ p^k` of size `exp(x^α)`, while `a` itself is a
  reduced residue modulo `N`; no construction is known.
- **CRT.** Would have to construct a nontrivial idempotent without the
  factorization. That is factoring (§2.2), so this is not a gap but a
  restatement.
- **Hensel.** Would have to turn `p`-adic precision into archimedean
  smallness (§2.5). Low bits of a hidden factor need `Ω(b)` bits; high
  bits work only because of Coppersmith's lattice, and Hensel produces the
  wrong end. No known theorem converts `v_p(r)` into `|r|`.

### 5.3 The below-`1.90` target is a different asymptotic, not a constant shave

The constant gap is only `0.0019` (`1.9019 - 1.90`), which is `0.099%`.
But by `c ∝ sqrt(α)` it requires a `2.4%` reduction in the value-size
exponent (GNFS calibration), i.e. a norm source with
`log|V| ≤ x^{0.6508+o(1)}` rather than `x^{2/3+o(1)}`. That is not a
constant shave of the NFS ledger; it is a different asymptotic supply.
Conversely, *any* `α < 2/3`, however slight, gives sub-`L[1/3]`. So the
qualitative target (sub-`L[1/3]`) is easier than the quantitative one
(below `1.90`), and neither is known.

### 5.4 What is actually proved

- The equivalences of §2.2 and the planting lemma §2.3 are theorems.
- The low-bit identity §2.5 and the counting `2^{ω(N)}` are elementary.
- The Ledger of Lemma 1.1 is **heuristic**: Dickman, random-value
  independence, and full-rank assumptions. The constants `1.923` and
  `1.9019` are heuristic optimizations; Lee–Venkatesan prove randomized
  expected-time bounds for producing a **square congruence** at these
  constants, not for producing a factor
  ([coppersmith-mnfs-constant.md](coppersmith-mnfs-constant.md) §4).
- There is **no lower bound** saying `L[1/3]` is optimal for factoring,
  and none saying CRT/p-adic methods cannot reach it. The Zhu–Lv–Liu
  framework bound (`exponent ≥ 1/3`) applies only inside the NFS/tower
  framework, and its constant part is claimed rather than independently
  checked ([sub-190-survey.md](sub-190-survey.md) §4.5, §9.5).

## 6. Falsifiable checkpoints

The verdict would change if any of the following were exhibited.

1. **A small-representative family.** Explicit `(x_j,a_j)` with
   `x_j² ≡ a_j (mod N)`, `log|a_j| = O(x^α)`, `α ≤ 0.6508`, and enough
   relations to solve. This alone gives `< 1.90`. Check: the congruence,
   the size bound, the factor-base coverage, and a rank/fruitfulness
   argument.
2. **A low-bit-to-factor theorem.** A polynomial-time algorithm factoring
   balanced `N` from `p mod 2^k` with `k = o(b)`. This would be a major
   independent result; it is not implied by Hensel lifting, which
   computes low digits modulo public moduli.
3. **A CRT decomposition constructor.** Polynomial-time construction of a
   nontrivial idempotent. This is equivalent to factoring (§2.2), so it
   would be a complete solution, not a subroutine.
4. **An `N`-adic improvement.** A proof that `f(m) ≡ 0 (mod N^e)` with
   `e > 1` lowers rather than raises the ledger. §2.4 says the opposite
   under the standard scaling; a counterexample would require a new norm
   estimate.
5. **A proof of impossibility.** A lower bound showing any polynomial-time
   computable family of small congruences has `α ≥ 2/3`. This is not
   available and would be a circuit/arithmetic lower bound.

Checkpoints 1–4 are constructive; checkpoint 5 is the only route to a
theorem that the obstruction is absolute, and it is far out of reach.

## 7. Proved / heuristic ledger

| Statement | Status |
|---|---|
| roots mod public prime powers are poly-time computable; zero factor info | proved (elementary) |
| CRT idempotent / `sqrt(1)` / square-root oracle / CRT decomposition are equivalent to factoring | proved (Rabin) |
| `N\|V`, `M\|V`, `gcd(M,N)=1` ⇒ `NM\|V` | proved (elementary) |
| low `b/2` bits of `p` factor balanced `N` | proved (elementary) |
| high `b/4` bits of `p` factor balanced `N` | proved (Coppersmith) |
| `N^e` precision scales the constant by `e^{1/3}` | heuristic (NFS ledger) |
| value size `L[α]` ⇒ cost `L[α/2, sqrt(2aα)]` | heuristic (Dickman + independence + rank) |
| Hensel/CRT terminal row is `L[1/3,β]`, subdominant | heuristic (standard NFS accounting; r44 row `1.8896`) |
| best complete p-adic/CRT-native method is `L[1/2,1]` | follows from the above under the ledger |
| no sub-`L[1/3]`, no below-`1.90` p-adic/CRT method | **no known construction; not a lower bound** |

## 8. Reproduction

The constants, the `e^{1/3}` scaling, the `1.90` threshold, and the
low-bit toy check:

```python
from math import isqrt

GNFS = (64/9)**(1/3)                       # 1.9229994271
MNFS = ((92 + 26*13**0.5)/27)**(1/3)       # 1.9018836119
print(GNFS, MNFS)
for e in (2,3,4):
    print(e, e**(1/3), GNFS*e**(1/3))      # 2 -> 1.2599, 2.4228

def alpha_star(c0, target=1.90):
    return (2/3)*(target/c0)**2
print(alpha_star(GNFS))                    # 0.65081...
print(alpha_star(MNFS))                    # 0.66535...

# low-bit recovery: know p mod 2^k with 2^k > p+q
p, q = 1237, 1103
N = p*q
k = N.bit_length()//2 + 2
M = 1 << k
pm = p % M
s = (pm + (N*pow(pm, -1, M)) % M) % M      # p+q mod 2^k
disc = s*s - 4*N
r = isqrt(disc)
assert r*r == disc and (s+r)//2 == p
print("low-bit split ok", (s+r)//2, (s-r)//2)
```

The output is `1.9229994270765445`, `1.9018836118648392`,
`alpha_star(GNFS)=0.6508...`, `alpha_star(MNFS)=0.6653...`, and a verified
split.

## 9. References and internal cross-links

**External.**

- M. O. Rabin, *Digitalized signatures and public-key functions as
  intractable as factorization*, MIT/LCS/TR-212, 1979. Square roots
  modulo a composite are equivalent to factoring.
- D. Coppersmith, *Small solutions to polynomial equations, and low
  exponent RSA vulnerabilities*, J. Cryptology 10 (1997), 233–260.
  High-bit factoring and small roots.
- N. Howgrave-Graham, *Finding small roots of univariate modular
  equations revisited*, Cryptography and Coding 1997. Approximate
  divisors with a small archimedean root.
- D. Boneh, *Finding smooth integers in short intervals using CRT
  decoding*, J. Comput. System Sci. 64 (2002), 768–784. CRT decoding given
  residues at known levels.
- H. Cohn and N. Heninger, *Approximate common divisors via lattices*,
  ANTS 2012. Error-tolerant CRT/small-root recovery.
- A. K. Lenstra, H. W. Lenstra Jr. and L. Lovász, *Factoring polynomials
  with rational coefficients*, Math. Ann. 261 (1982), 515–534.
- D. Coppersmith, *Modifications to the number field sieve*,
  J. Cryptology 6 (1993), 169–180. MNFS `1.9019`.
- J. D. Lee and R. Venkatesan, *Rigorous analysis of a randomised number
  field sieve*, J. Number Theory 187 (2018), 92–159. Proved square
  congruence at the NFS constants; fruitfulness conditional.
- Y. Zhu, C. Lv and J. Liu, *On the complexity formulae of the number
  field sieve and its variants*, Des. Codes Cryptogr. 94 (2026), 51.
  Framework exponent `≥ 1/3` (constant part claimed).
- H. W. Lenstra Jr. and C. Pomerance, *A rigorous time bound for
  factoring integers*, J. Amer. Math. Soc. 5 (1992), 483–516. The proved
  `L[1/2]` general bound.

**Internal.**

- [order-and-crt-reductions.md](order-and-crt-reductions.md): Bach/Miller
  order queries, CRT decoding **with known levels**, CGHN residue
  theorem. The note is explicit that the residues must be supplied.
- [divisor-sums-on-powers.md](divisor-sums-on-powers.md): `O(b/log b)`
  divisor sums decode the factorization; production is open.
- [prime-power-witnesses.md](prime-power-witnesses.md): Hensel lifting of
  prime-form powers and the second-witness construction; the lifting is
  polynomial-cost, not a relation source.
- [smoothness-constant-shaving.md](smoothness-constant-shaving.md) §3:
  large-prime/CRT cycle finding has zero leading-order gain after the
  label charge.
- [coppersmith-mnfs-constant.md](coppersmith-mnfs-constant.md) §4:
  square congruence versus fruitfulness; the proved/conditional split.
- [higher-genus-source.md](higher-genus-source.md) §§2, 6: the generic
  group-source ledger and the `(SPR)`/`(ATT)` missing theorems; same
  structure as `(SRC)` here.
- [ffs-transfer.md](ffs-transfer.md) §§4.1–4.2: no small characteristic
  and no `F_q`-algebra structure on `Z/N` without the factorization.
- [randomized-epoch-blueprint.md](randomized-epoch-blueprint.md) row S8
  and [r44-timer-variants.md](r44-timer-variants.md): Hensel/extraction
  row `1.8896` below the binding `1.94314031`.
- [sub-190-survey.md](sub-190-survey.md) §4.5, §9.5: framework bound and
  the absence of a general sub-`L[1/3]` method.
