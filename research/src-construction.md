# Constructing the small-representative congruence supply

**Status.** Research note, 30 November 2026. It changes no existing file,
ledger, Lean file or Makefile. It attempts the construction of theorem
`(SRC)` of [padic-crt-source.md](padic-crt-source.md) §5.1:

> **(SRC).** A polynomial-time-constructible family `(x_j,a_j)` with
> `x_j^2 ≡ a_j (mod N)`, `0 < |a_j| < exp(x^α)`, `α < 2/3`, whose `a_j` factor
> over a factor base of size `exp(x^{α/2} ℓ^{1-α/2})`, with enough relations
> and a fruitful dependency.

Here `x = log N`, `ℓ = log x`, and
`L_N[α,c] = exp((c+o(1)) x^α ℓ^{1-α})`. Labels are **[proved]**,
**[elementary]**, **[heuristic]**, **[model]**, **[open]**.

**Verdict in one paragraph.** No construction with `α < 2/3` is known. The
literal statement is vacuous without a nontriviality clause: `x_j = t_j`,
`a_j = t_j^2` satisfies every size and smoothness condition with `α → 0` and is
useless. With nontriviality (`k_j = (x_j^2-a_j)/N ≠ 0` and `a_j` not a perfect
square), the root is forced to be a full-size residue, `|x_j| ≥ √(N-|a_j|)`,
which puts it outside Coppersmith's `N^{1/2-ε}` window and makes the
"choose `a`, solve for `x`" route Rabin-circular. Every search-based family we
can construct has density `A/N` and costs `exp(Ω(x))` or at best `L[1/2,1]`;
the only general-`N` `α = 2/3` source known to us is the NFS norm family, which
is two-sided and does not literally produce individual square congruences. A
unit-cost `(SRC)` with
`α < 2/3` would give a *one-sided* ledger cost `exp(o(H))`, i.e. `L[1/3,0]` —
strictly stronger than the `1.90` target. The missing ingredient is therefore
not a smoothness theorem but a construction theorem. We prove the model-level
obstructions below and isolate exactly what a construction would have to do.

---

## 0. Executive table

`H = x^{1/3}ℓ^{2/3}`, `D = (x/ℓ)^{1/3}`, so `DH = x^{2/3}ℓ^{1/3}`.

| Family | Value size | Number of relations at that size | Construction cost | `α` | Result |
|---|---|---|---:|---:|---|
| Trivial squares `x=t`, `a=t²` | `t²` | `√A` | polynomial | any | `k=0`; fruitfulness 0 **[proved]** |
| Random `x mod N` | `~N` | `R` | `RN/A` | `1` | exponential **[heuristic]** |
| Near-square `x=round√(kN)` | `2√(kN)` | `K` | `K` | `1` | QS `L[1/2,1]` **[elementary/heuristic]** |
| Continued fraction / Pell | `≤2√N` | period length | `R` steps | `1` | `L[1/2,1]` best **[heuristic]** |
| Rational reconstruction `x=u/v` | `N` unless `v²∣error` | — | `~N` | `1` | no gain **[elementary]** |
| CRT/Hensel assembly | uncontrolled mod `N` | — | — | — | circular **[proved]** |
| Coppersmith/LLL small root | — | — | poly | — | root outside window **[proved]** |
| NFS norm family | `exp(DH)` | `exp(bH)` | box + smoothness | `2/3` | `1.923` / `1.9019` **[heuristic]** |
| Hypothetical unit-cost `(SRC)` | `exp(x^α)` | `exp(bH)` | unit | `<2/3` | `L[1/3,0]` **[conditional]** |

The last row is the prize; no row above it reaches it.

---

## 1. The ledger, and the one-sided versus two-sided distinction

### 1.1 The two readings of the size condition

Write `log|a| = L_a`. There are two natural readings of `(SRC)`:

- **Strong reading:** `L_a = O(x^α)`, exactly as stated. This is *below*
  the standard `L[α,1]` scale, because it has no `ℓ^{1-α}` factor.
- **Natural `L`-reading:** `L_a = O(x^α ℓ^{1-α})`, the value size being
  `L[α,1]`. This is the reading implicitly used when one says "`α = 2/3` is
  the NFS norm scale".

The distinction matters for the constant. The companion note's Corollary 1.2
uses the second reading together with the **two-sided** NFS constant
`c_0 = 1.923` and derives the threshold `α < 0.6508`. A literal `(SRC)` is a
**single-value** Dixon source, so the correct ledger is one-sided. At
`α = 2/3` the one-sided constant is `2/√3 = 1.1547`, not `1.923`; below
`2/3` the `L[1/3]` coefficient tends to `0`. We spell this out because it
changes the quantitative target, though not the qualitative verdict.

### 1.2 One-sided Dickman ledger

Suppose a source supplies, at unit cost, values `a` with `log|a| ≤ L_a`, and
that the values behave as random integers of that size. Let the factor base be
`B = exp(b)`, so there are `B^{1+o(1)}` columns. The number of relations needed
is `B`, the smoothness parameter is `u = L_a/b`, and

```
-log ρ(u) = u log u (1+o(1)).
```

The cost is

```
C = max( B · ρ(u)^{-1}, B² ) · (cost per trial).        (1.1)
```

The second term is the sparse linear algebra; the first is relation collection.

**Case A: `L_a = x^α` (strong reading).** Put `b = β x^{α/2} ℓ^{1/2}`. Then
`u = (1/β) x^{α/2} ℓ^{-1/2}` and `log u ≈ (α/2)ℓ`, so
`u log u = (α/(2β)) x^{α/2} ℓ^{1/2}`. The collection exponent is
`(β + α/(2β)) x^{α/2} ℓ^{1/2}`, minimized at `β = √(α/2)`, giving
`√(2α) x^{α/2} ℓ^{1/2}`. The linear-algebra exponent is
`2β x^{α/2} ℓ^{1/2}`; at the optimum it is the same leading order. Hence

```
C = exp( (√(2α)+o(1)) x^{α/2} ℓ^{1/2} ).               (1.2)
```

For every `α < 2/3`, `x^{α/2}ℓ^{1/2} = o(x^{1/3}ℓ^{2/3}) = o(H)`, so
`C = exp(o(H))`, i.e. the `L[1/3]` coefficient is **0**. This is stronger
than merely sub-`L[1/3]`.

**Case B: `L_a = x^α ℓ^{1-α}` (natural reading).** Take
`b = β x^{α/2}ℓ^{1-α/2}` (for `α=2/3` this is `βH` with
`H = x^{1/3}ℓ^{2/3}`). Then `u = (1/β)x^{α/2}ℓ^{-α/2}`. For `α = 2/3`,
`u = (1/β)x^{1/3}ℓ^{-1/3}` and `log u ≈ ℓ/3`, so
`u log u = (1/(3β))H`. The collection exponent is `(β+1/(3β))H`, the
linear-algebra exponent is `2βH`; equating them gives `β = 1/√3` and

```
C = exp( (2/√3 + o(1)) H ) = L[1/3, 1.154700...].       (1.3)
```

For `α < 2/3`, the value scale is below `DH = x^{2/3}ℓ^{1/3}`, and the
coefficient in `L[1/3]` again tends to `0`. The transition is discontinuous in
the `L[1/3,c]` normalization: at `α = 2/3` one gets `1.155` (one-sided) or
`1.923` (two-sided NFS), while every `α < 2/3` gives coefficient `0`.

**Which constant applies to `(SRC)`?** The one-sided one. `(SRC)` produces one
smooth value `a_j` per relation and one free congruence `x_j² ≡ a_j`; there is
no second smooth side. The two-sided `1.923` is the NFS ledger, where the
rational value `a-bm` and the algebraic norm `Norm(a-bα)` must *both* be
smooth. Thus a literal `(SRC)` at `α = 2/3` would, *conditional on unit-cost
construction*, already give `1.155 < 1.90`, and any `α < 2/3` would give
coefficient `0`. The companion note's `0.6508` threshold is a conservative
calibration to the two-sided constant; it is not the threshold for the
one-sided source.

### 1.3 The load-bearing assumption

The ledger (1.1) prices *smoothness*, not *construction*. It assumes the
values `a` of size `L_a` can be produced at unit cost. In NFS this is true:
`a-bm` is a linear form, produced by enumerating a box. In `(SRC)` it is
exactly the missing theorem. We will see that every known way to produce a
small `a` costs at least the inverse density `N/A` per value, which destroys
the `L[1/3]` gain. **The `(SRC)` problem inverts the NFS difficulty:** in NFS
the values are cheap and smoothness is hard; in `(SRC)` smoothness would be
easy and construction is hard.

---

## 2. The trivial family, and why `(SRC)` needs a nontriviality clause

### 2.1 The trivial family

For any integer `t`, set `x=t`, `a=t²`. Then `x² = a` over `Z`, hence
`x² ≡ a (mod N)` for every `N`. If `|t| ≤ exp(x^α/2)`, then `|a| ≤ exp(x^α)`.
The number of such `t` is `exp(x^α/2)`, which is far larger than the factor
base `B = exp(x^{α/2}ℓ^{1-α/2})` for every `α > 0`. The values `a=t²` are
smooth whenever `t` is smooth, so the smoothness condition is also satisfied.

But every dependency is an identity over `Z`: if `∏ a_j` is a square, its
square root is `∏ t_j` exactly, and `X = ∏ x_j = ∏ t_j`. The final gcd is
`gcd(X - ∏t_j, N) = gcd(0,N) = N`, or `1` for the sign choice. No factor is
produced. This is a **[proved]** obstruction to the literal statement: size,
congruence and smoothness alone are vacuous. `(SRC)` must require that the
family is not an integer square identity.

### 2.2 The square-value dichotomy

**Proposition 2.1 [proved].** Let `a=c²` be a perfect square and suppose
`x² ≡ a (mod N)` with `x ≢ ±c (mod N)`. Then `gcd(x-c,N)` or `gcd(x+c,N)` is a
nontrivial factor of `N`.

*Proof.* `(x-c)(x+c) ≡ 0 (mod N)`. If both `x-c` and `x+c` were units modulo
`N`, their product would be a unit, contradiction. If `x-c ≡ 0` or
`x+c ≡ 0 (mod N)`, then `x ≡ ±c`, excluded. Hence one gcd is proper. ∎

Consequently a nontrivial `(SRC)` family cannot consist of perfect-square `a_j`
unless it already factors `N`. We may assume the `a_j` are nonsquares (or at
least that their squarefree parts are nontrivial). This also rules out the
"choose `a=c²` and solve for `x`" construction as a non-circular source.

### 2.3 Required nontriviality conditions

A meaningful `(SRC)` must include:

1. `k_j = (x_j²-a_j)/N ≠ 0` for all but `o(1)` of the relations;
2. `a_j` is not a perfect square (or the family is not an integer identity);
3. the `x_j` are not all congruent to a single small integer modulo `N`;
4. the dependency is nontrivial and the final gcd is proper with
   non-negligible probability.

The rest of the note assumes these conditions.

---

## 3. Nontriviality forces a full-size root

### 3.1 The basic inequality

**Proposition 3.1 [proved, elementary].** Suppose `x² ≡ a (mod N)`,
`0 < |a| ≤ A < N`, and `k = (x²-a)/N ≠ 0`. Then

```
|x| ≥ √(N - A).                                          (3.1)
```

*Proof.* `x² = kN + a`. Since `x² ≥ 0` and `|a| < N`, `k ≥ 1`. Hence
`x² ≥ N - |a| ≥ N - A`. ∎

Thus a nontrivial small representative is not a small root: it is a residue of
size `√N(1-o(1))`, i.e. a full-size element of `Z/N`. This is the first
structural fact that kills the naive lattice approaches.

### 3.2 Coppersmith's univariate window is missed

For `f(X) = X² - a` with `a` fixed modulo `N`, `f` is monic of degree `d=2`
and the modulus is the full `N` (`β=1`). Coppersmith's small-root theorem
finds a root `x₀` in polynomial time when

```
|x₀| ≤ N^{β²/d - ε} = N^{1/2 - ε}.                       (3.2)
```

By (3.1), every nontrivial `(SRC)` root satisfies
`|x| ≥ √(N-A)`. Since `A = exp(x^α) = N^{o(1)}`, we have
`N-A = N(1-o(1))`, hence `√(N-A) = N^{1/2-o(1)}`. For every fixed `ε > 0`
this exceeds `N^{1/2-ε}` for all sufficiently large `N`. **The root is
therefore outside the Coppersmith window for every fixed `ε`.** The gap is not
a power in the usual sense; the root sits just above the boundary `N^{1/2}`,
and the theorem is asymptotically tight there. This is a **[proved]**
obstruction to constructing `x` by a univariate small-root lattice once `a` is
known.

### 3.3 The bivariate determinant deficit

One might try to treat both `x` and `a` as small unknowns in

```
f(x,a) = x² - a,     f(x,a) = kN.
```

The standard Coron/Howgrave-Graham bivariate integer small-root condition is
`XY < W^{2/(3δ)}`, where `δ` is the total degree and
`W = max |f_{ij}| X^i Y^j`. Here `X = N`, `Y = A`, `δ = 2`, and
`W = max(N²,A) = N²`. The condition becomes

```
N · A < (N²)^{2/(3·2)} = N^{2/3},                        (3.3)
```

which fails by the factor

```
N^{1/3}/A.                                               (3.4)
```

For `A = exp(x^α)` this deficit is `exp((1/3-o(1))x)`, enormous. Even with the
most favorable bivariate formulation the determinant condition cannot be met,
because the target vector has `x`-coordinate `N`, not the `N^{1/2-ε}`
square-root window (and certainly not the `N^{1/4}` factor-recovery window).
This is the "lattice determinant" obstruction in its cleanest form: the lattice
that encodes `(x,a)` has determinant scale `N`, while the target is at the
Gaussian-heuristic boundary, not below it.

### 3.4 The `a`-first route is Rabin-circular

**Proposition 3.2 [proved, Rabin].** Suppose an algorithm takes a quadratic
residue `a mod N` and returns `x` with `x² ≡ a (mod N)`. Then the algorithm
factors `N` in randomized polynomial time: apply it to `a=r²` for random `r`,
and take `gcd(x-r,N)` (or `gcd(x+r,N)`).

Therefore any construction that *selects* a small `a` first and then solves
`x² ≡ a` is at least as hard as factoring. The only non-circular direction is
`x`-first: choose `x` by a formula independent of the factorization, then set
`a = x² mod N`. But then `a` is the least residue of `x²`, and Proposition 3.1
says a nontrivial small `a` requires `x ≥ √N`. So the `x`-first route must
solve a full-size Diophantine approximation problem.

This dichotomy is the conceptual center of the obstruction: the problem is not
that small `a` do not exist (they do), but that *finding a root of a chosen
small `a`* is the hard direction, and *finding `x` that makes the residue
small* is a density problem.

---

## 4. The density/search trade-off

### 4.1 Random `x`

Let `x` be uniform in `[1,N)`. For `A < N/2`, the least absolute residue
`a = x² mod N` is heuristically uniform over the `≈N/2` quadratic residues
(counting signs), so

```
Pr[|a| ≤ A] ≈ 2A/N.                                      (4.1)
```

The expected number of trials per relation is `N/(2A)`; for `R` relations the
work is

```
W_random ≈ R N/(2A).                                     (4.2)
```

With `R = B = exp(x^{α/2}ℓ^{1-α/2})` and `A = exp(x^α)`,

```
log W_random = x + x^{α/2}ℓ^{1-α/2} - x^α = x(1-o(1)).   (4.3)
```

This is `exp(Ω(x)) = N^{1-o(1)}`, far above any `L[1/3]` cost. The
uniformity (4.1) is a standard heuristic; for prime `N` it follows from
character sums only for intervals of length `≫N^{1/2+ε}`, and for
`A = exp(o(x))` it is open. We label (4.2)–(4.3) **[heuristic/standard]**.

### 4.2 Near-square enumeration (CFRAC/QS)

Set `k ≥ 1` and `x_k = round(√(kN))`. Then

```
|a_k| = |x_k² - kN| ≤ 2√(kN)+1.                          (4.4)
```

If we want `|a_k| ≤ A` for all `k ≤ K`, it suffices that
`2√(KN)+1 ≤ A`, i.e.

```
K ≤ A²/(4N).                                             (4.5)
```

Conversely, the number of `k ≤ K` with `|a_k| ≤ A` is heuristically
`≈ 2A√(K/N)` (the fractional parts of `√(kN)` are equidistributed). To obtain
`R` relations one needs

```
K ≈ N (R/(2A))².                                         (4.6)
```

With `R = B` and `A = exp(x^α)`,

```
log K = x + 2x^{α/2}ℓ^{1-α/2} - 2x^α = x(1-o(1)).        (4.7)
```

Again exponential. The special case `A ≈ √(KN)` is the classical CFRAC/QS
regime: `K ≈ B`, `A ≈ √(BN)`, so `log A ≈ (x + log B)/2 = x/2 + o(x)`, i.e.
`α = 1` with coefficient `1/2`, and the cost is `L[1/2,1]`. This is the best
known near-square family, and it cannot reach `α < 2/3`.

The elementary content is (4.4)–(4.5): the near-square family's values are at
least `√N` in the best case and grow like `√(kN)`. The counting (4.6) is the
standard equidistribution heuristic. **[elementary + heuristic]**

### 4.3 Continued fractions and Pell

The continued fraction of `√N` produces convergents `p_n/q_n` with

```
|p_n² - N q_n²| ≤ 2√N.                                   (4.8)
```

Setting `x=p_n`, `a=p_n²-Nq_n²` gives a family of square congruences with
`|a| ≤ 2√N`, hence `α = 1` with coefficient `1/2`. The number of distinct
values in the period is at most the period length, which is `O(√N log N)` in
the worst case and `O(√N)` generically; generating `R` of them costs `R`
continued-fraction steps.

If one uses these values with a factor base `B`, the smoothness parameter is
`u ≈ log(√N)/log B`, and the optimal factor base gives the quadratic-sieve
constant `L[1/2,1]`, not `L[1/3]`. To reach `A = exp(x^α)` one would need
`α = 1`; the Pell values cannot be smaller than `≈√N` without a nontrivial
square root of a small `a`, which is Proposition 3.2 again. **[elementary +
heuristic]**

### 4.4 Rational reconstruction

Try `x = u v^{-1} mod N` with small `u,v`. Then

```
x² ≡ a  ⇔  u² ≡ a v² (mod N).                            (4.9)
```

For a fixed small `a`, (4.9) is a Pell-type congruence; finding `(u,v)` is
equivalent to finding a square root of `a` modulo `N` (divide by `v²`), hence
Rabin-circular. If instead one chooses `u,v` first and sets
`a = (u² - kN)/v²`, one needs `v² | (u²-kN)` and the quotient small. The
probability that a random near-square error is divisible by a large square
`v²` is `≈1/v²`, and the resulting density is again `A/N`. This route
reproduces the near-square trade-off (4.6), not a new one. **[elementary]**

### 4.5 Summary of the density obstruction

All search-based families share the same feature: the set

```
S_A = { x ∈ [0,N) : |x² mod N| ≤ A }
```

has size `≈2A`, i.e. density `≈2A/N`. A method that samples `x` without
algebraic structure needs `≈N/A` trials per relation. For `A = exp(x^α)` this
is `exp(x(1-o(1)))`. The continued-fraction family improves the constant to
`√N/A` (because its values are `√N`-sized rather than `N`-sized), but this is
still exponential. **No known structured family beats `N^{1/2}` per relation
when `A = exp(o(x))`.** This is a heuristic statement, not a lower bound; a
proof would require a lower bound on the distribution of `x² mod N` in very
short intervals, which is related to the least quadratic residue and is open.

---

## 5. Lattice attempts in detail

### 5.1 Fix `a`, solve `x² ≡ a`

As in Proposition 3.2, this is the modular square-root problem. Rabin's theorem
makes it equivalent to factoring. A lattice cannot help because the root is not
small: by Proposition 3.1 it is `≥√(N-A) = N^{1/2-o(1)}`, outside the
`N^{1/2-ε}` square-root window (and far outside the `N^{1/4}`
factor-recovery window). **[proved]**

### 5.2 Univariate Coppersmith

For `f(X)=X²-a`, the lattice of shifted polynomials
`X^i f(X)^j N^{t-j}` has determinant scale `N^t X^{...}`; the short-vector
condition is exactly (3.2). The root bound is `N^{1/2-ε}`, and the actual root
is `N^{1/2-o(1)}`. The method is asymptotically tight at the boundary and
cannot cross it. **[proved, given Coppersmith]**

### 5.3 Bivariate Coppersmith / Howgrave-Graham

The bivariate condition (3.3) fails by `N^{1/3}/A`. The determinant of the
standard Coron lattice is dominated by `N` on the modular rows and by the
shift factors `X^iY^j` on the integer rows; the target vector has coordinates
of size `(N,A)` and is not shorter than the LLL bound whenever (3.3) fails.
Increasing the dimension only removes the `ε`; it does not change the exponent
`2/3` in (3.3). **[proved, within the standard construction]**

### 5.4 Linearizing `x²-kN=a`

The set of integer solutions is a quadric surface, not a lattice coset. If one
fixes `k` and writes `x=round√(kN)+u`, the equation becomes

```
2√(kN) u + u² + (round√(kN)²-kN) = a,                    (5.1)
```

which is a one-dimensional quadratic inequality in `u`; its solution set is an
interval of length `≈A/√(kN)`. For each `k` the number of integer `u` is
`≈A/√(kN)+1`, and the total over `k≤K` is `≈2A√(K/N)+K`. This is the counting
behind (4.6). There is no lattice structure because the quadratic term `u²`
is not linear; LLL/BKZ operate on linear forms. The "lattice" one can write
down has determinant `N` and dimension 2, but the target is a curved strip of
thickness `A/√(kN)`, not a short vector. **[elementary]**

### 5.5 Polynomial selection

The lattice

```
L_sel = { (c_0,...,c_d) ∈ Z^{d+1} : Σ c_i m^i ≡ 0 (mod N) }   (5.2)
```

has determinant `N`. LLL finds a vector of height `O(N^{1/(d+1)})`, improving
the base-`m` height `N^{1/d}` by a factor `N^{-1/(d(d+1))}`. On the `DH` height
scale this is a change of `o(1)` in the `L[1/3]` constant
([lattice-svp-factoring.md](lattice-svp-factoring.md) §6). A power-saving
height reduction `N^{1/d-δ}` with `δ>0` would require a vector substantially
shorter than the Gaussian heuristic `N^{1/(d+1)}`; no such construction is
known for general `N`. **[elementary + heuristic]**

### 5.6 CRT and Hensel

Any modulus `M` with `gcd(M,N)=1` leaves `x mod N` free: the CRT isomorphism
`Z/(MN) ≅ Z/M × Z/N` means a residue modulo `M` carries no information about
the `N`-coordinate. To pin down `x mod N` one needs a modulus divisible by `N`,
and then choosing `x mod N` with small `x²` is the original problem. Hensel
lifting produces low `p`-adic digits modulo a public prime power, not an
archimedean small representative. These are the circularities of
[padic-crt-source.md](padic-crt-source.md) §§2.1–2.5, specialized to `(SRC)`.
**[proved/elementary]**

### 5.7 Algebraic identities

**Proposition 5.1 [proved, elementary].** Suppose `x(P,N)`, `a(P,N)` are
polynomials with integer coefficients and

```
x(P,N)² - a(P,N) = k(P,N) N                             (5.3)
```

as an identity in `N` (for all `N`). Then setting `N=0` gives
`x(P,0)² = a(P,0)`. Hence `a` is a square in `Z[P]`, and the congruence is an
integer square identity; every dependency is trivial. If `x,a` are rational
functions, clearing denominators gives the same conclusion. If the
construction uses `floor`, `round` or division with remainder, it is not an
identity but the near-square family of §4.2. ∎

So "algebraic identities" cannot produce a nontrivial small `a`; they either
produce a square identity (trivial) or reduce to the approximation problem.

**Remark 5.2 (factorization circularity).** Suppose one constructs
`f(X)=(X²-a)g(X)` with small `a` and a known root `m` of `f` modulo `N`.
Then `(m²-a)g(m) ≡ 0 (mod N)`. If `g(m)` is a unit, `m²≡a`, which is `(SRC)`;
if `g(m)` is not a unit, `gcd(g(m),N)` is a proper factor. But constructing
such an `f` together with a root `m` for which `g(m)` is a unit requires
either a root of `X²-a` (circular) or a root of `g` (which gives no small
`a`). Factoring `f` over `Z` reveals the small quadratic factor `X²-a` but
not its root modulo `N`. Thus polynomial factorization does not bypass the
root problem. **[elementary]**

**Remark 5.3 (low-height rational functions).** If `x=P(N)/Q(N)` with `P,Q`
of small degree and height, then `x² ≡ P(N)² Q(N)^{-2} (mod N)`. The least
residue is a small integer only if `Q(N)²` divides `P(N)²` as integers, in
which case `x` reduces to a small rational and `a` is a square (trivial);
otherwise the residue is generically of size `N`. Thus closed-form rational
expressions in `N` cannot produce a nontrivial small `a`. Replacing the
rational function by its floor or nearest integer is the near-square family of
§4.2. **[elementary]**

---

## 6. The NFS norm family and the `2/3` floor

### 6.1 The two-sided norm trade-off

This is the only general-`N` family known to us that reaches `α = 2/3`. Let
`f` be a degree-`d` polynomial with integer coefficients, height `H_f`, and a
root `m` modulo `N`. Put `d = δD` and `m ≈ N^{1/d} = exp(DH/δ)`; take the
base-`m` height `H_f=N^{1/d}` (LLL selection changes it by `o(1)` on the `DH`
scale). For a relation `(a,b)` with `|a|,|b| ≤ B_box = exp(vH)`, the rational
value and the algebraic norm are bounded by

```
R = |a-bm|        ≲ N^{1/d} B_box = exp(DH/δ + vH),      (6.1)
A_n = |Norm(a-bα)| ≲ H_f B_box^d = exp(DH/δ + δD v H).   (6.2)
```

The box contains `V = B_box² = exp(2vH)` candidates. With factor base
`B_fb = exp(bH)`, the standard NFS ledger (Dickman, independence, rank) gives

```
collection:  2v ≥ b + u_R log u_R + u_A log u_A,
LA:          cost ≥ 2bH,
u_R = log R/(bH),   u_A = log A_n/(bH).
```

The optimization is carried out in
[coppersmith-mnfs-constant.md](coppersmith-mnfs-constant.md) §2. The result is

```
GNFS:   c = (64/9)^{1/3} = 1.922999...,
MNFS:   c = ((92+26√13)/27)^{1/3} = 1.901883...,
```

at value size `exp(DH) = exp(x^{2/3}ℓ^{1/3}) = L[2/3,1]`, i.e. `α = 2/3`.
MNFS improves the constant by using a fan of fields and decoupled cutoffs; it
does **not** change the `α = 2/3` value scale.

### 6.2 Why `α < 2/3` fails inside the family

The following is a **[model]** no-go: the norm inequalities (6.1)–(6.2) are
elementary, the smoothness loss is the standard Dickman heuristic, and the
bounds are upper bounds that the model assumes are attained in the typical
case. A family with systematically smaller norms is the SNFS special-form
exception, which is not available for general `N`.

Let `γ_A` be the exponent of the *typical* algebraic value and `γ_R` the
exponent of the rational value; the larger one controls the floor. The case
`γ_A≤1` is the `α≤2/3` regime; the strong reading has `γ_A` even smaller. Then

```
1/δ + v/D ≤ γ_R,      (6.3)
1/δ + δ v ≤ γ_A.      (6.4)
```

Inequality (6.4) is the binding one: `v ≤ (γ_A-1/δ)/δ`. The right side is
maximized over `δ>0` at `δ=2/γ_A`, where it equals `γ_A²/4`. Therefore

```
2v ≤ γ_A²/2 ≤ 1/2,   so   V = exp(2vH) ≤ exp(γ_A²H/2) ≤ exp(H/2).   (6.5)
```

The box volume is capped at `exp(H/2)`. On the other hand, the relation supply
requires

```
V · ρ(u_R) ρ(u_A) ≥ B_fb = exp(bH).                      (6.6)
```

For typical values of sizes `exp(γ_RDH)` and `exp(γ_ADH)` and large `D`
(so `u_R,u_A≫1`), the Dickman losses are `≈ γ_RH/(3b)` and `≈ γ_AH/(3b)`.
The rational loss only helps, so (6.6) requires at least

```
2v ≥ b + γ_A/(3b) ≥ 2√(γ_A/3)                           (6.7)
```

by AM–GM. But (6.5) gives `2v ≤ γ_A²/2`. The two inequalities are incompatible
for every `γ_A≤1`, because they would imply
`γ_A²/2 ≥ 2√(γ_A/3)`, i.e. `γ_A³ ≥ 16/3 > 1`. Contradiction. Hence
`γ_A > 1`: the algebraic value exponent must exceed `DH`, i.e. `α > 2/3`, or
`α = 2/3` with a constant larger than `1`. This is why the NFS optimum has
algebraic exponent about `2.04DH` and constant `1.923`, not `1`.

The inequality (6.7) is the quantitative content of the "`2/3` floor" inside
the linear-form/norm family. It does not apply to a *single-sided* source,
which has only one smoothness loss and no algebraic height term; that is
exactly the gap `(SRC)` would fill.

### 6.3 NFS does not literally satisfy `(SRC)`

Even at `α = 2/3`, NFS does not produce individual pairs `(x_j,a_j)` with
`x_j² ≡ a_j (mod N)` and `a_j` smooth. It produces:

- a rational value `a_j-b_j m` that is smooth, and
- an algebraic norm `Norm(a_j-b_j α)` that is smooth.

The square congruence is assembled only after a dependency: if
`γ² = ∏(a_j-b_j α)` in `Z[α]`, then applying `α ↦ m` gives
`X² ≡ ∏(a_j-b_j m) (mod N)`. The right side is a *product* of many smooth
values, not a single small `a_j`. So NFS is a different relation source; it
does not supply `(SRC)`. A literal `(SRC)` at `α = 2/3` would be a new
algorithm and would give the one-sided constant `1.155`, better than NFS.

This is the sharpest way to state the gap: **NFS buys its `α = 2/3` by using
two smooth sides and an algebraic square; `(SRC)` asks for one smooth side and
a rational square, which is strictly harder to construct but strictly cheaper
to run.**

---

## 7. Other algebraic sources

- **Higher-dimensional boxes (3D/4D/5D terminal forms).** The genuine field
  norm constant is `12^{1/3}=2.2894` (sublattice) or `(4000/243)^{1/3}=2.5438`
  (line sieve), worse than `1.923`. The `6^{1/3}=1.8171` value belongs to a
  non-norm accounting object with no prime ideals and no square certification.
  See [terminal-dimension-barrier.md](terminal-dimension-barrier.md) and
  [lattice-svp-factoring.md](lattice-svp-factoring.md) §5.3. No `α<2/3`.
- **MNFS field fan.** Improves the constant to `1.9019` but keeps `α=2/3`;
  the fan multiplies the number of algebraic norms per rational point, not the
  value-size exponent.
- **LLL polynomial selection.** Changes the height by `o(1)` on the `DH`
  scale; constant unchanged.
- **SNFS.** Uses a special-form `N=f(m)` with small coefficients, giving
  `1.526`. It is not a general-`N` construction; for a random `N` no such `f`
  exists.
- **Tori, unit groups, class groups, higher-genus Jacobians.** An attached
  group has size at least `p ≈ √N` in the worst case, so its smooth-order or
  discrete-log cost is `L[1/2]` or worse, never a finite `L[1/3]` coefficient.
  Auxiliary groups can have sub-`1.90` `L[1/3]` *discrete-log* constants, but
  the attachment map to a square congruence modulo `N` is missing. See
  [algebraic-tori-source.md](algebraic-tori-source.md) and
  [higher-genus-source.md](higher-genus-source.md).
- **Elliptic curves over `Z/N`.** The group law produces pseudorandom
  `x`-coordinates; finding one whose square is small is the same density
  problem. The gcd checks are the ECM attachment, which is `L[1/2]`.
- **Modular forms, theta values, automorphic data.** The objects attached to
  `N` have level/size `Ω(N)`, and the values reduce to residues, not small
  integers; the representation-size barrier applies.

None of these changes the `2/3` floor.

---

## 8. What a construction would have to do

### 8.1 A checklist for `(SRC)`

A valid construction must supply, for every composite `N`:

1. **Congruence:** explicit integers `x_j,a_j` with `x_j² ≡ a_j (mod N)`.
2. **Nontriviality:** `k_j=(x_j²-a_j)/N ≠ 0`, `a_j` not a perfect square, and
   the family is not an integer identity.
3. **Size:** `0 < |a_j| ≤ exp(x^α)` with `α < 2/3` (or `exp(x^αℓ^{1-α})` with
   `α<2/3` for the natural reading).
4. **Smoothness:** the `a_j` factor over a factor base of size
   `exp(x^{α/2}ℓ^{1-α/2})`; at least that many independent relations.
5. **Construction cost:** the total time to produce them is at most the
   one-sided ledger cost (1.2) or (1.3), i.e. `exp(o(H))` in the strong
   reading. This is the condition that all known families fail.
6. **Fruitfulness:** a nontrivial dependency yields a proper factor with
   non-negligible probability.

### 8.2 Equivalent formulations

- **Diophantine:** a polynomial-time algorithm that finds `x` with
  `|x² mod N| ≤ exp(x^α)` for `α<2/3`, without factoring `N`.
- **Polynomial roots:** a polynomial-time algorithm that finds a root of
  `f(X)=∏_{a≤A}(X²-a)` modulo `N` (or of a similar product of small
  quadratics) without factoring `N`. For such a root `m`, at each prime `p|N`
  there is an index `i(p)` with `m²≡a_{i(p)} (mod p)`. If the indices agree
  across all `p|N`, then `m²≡a_i (mod N)` for that `i`, which is `(SRC)`; if
  they differ, some `gcd(m²-a_i,N)` is a proper factor. Thus any root either
  factors `N` or gives `(SRC)`. This is the product-of-quadratics version of
  the square-value dichotomy of §2.2.
- **Norm source:** a new algebraic family whose *single* relation value has
  size below `exp(x^{2/3}ℓ^{1/3})` and which supplies enough smooth values,
  bypassing the two-sided NFS ledger.
- **Lattice:** a new short-vector theorem that finds the target vector of size
  `N^{1/2-o(1)}` in the Coppersmith lattice despite the determinant deficit
  (3.3), or a new lattice whose Gaussian heuristic is at least `N^{1/2}`; this
  would be a major Diophantine approximation result.

### 8.3 Falsifiable checkpoints

The verdict would change if any of the following were exhibited:

1. An explicit family with `α ≤ 0.6` (say) satisfying 1–6 above, verified on a
   range of `N`, with a rank/fruitfulness argument.
2. A proof that the least nontrivial constructible small square residue is
   `exp(o(x))` for all `N`, with an algorithm.
3. A new norm source with a *single* value size `exp(γDH)`, `γ<1`, and enough
   relations; this would contradict the model no-go of §6.2 and would be a new
   NFS-quality theorem.
4. A lower bound showing that any polynomial-time constructible family has
   `α ≥ 2/3`; this would be a circuit/arithmetic lower bound far beyond
   current techniques. No such bound is known.

The first three are constructive; the fourth is the only route to an absolute
impossibility theorem, and it is out of reach.

---

## 9. Proved / heuristic ledger

| Statement | Status | Where |
|---|---|---|
| Trivial family `x=t`, `a=t²` satisfies size/smoothness with `α→0`; fruitfulness 0 | **proved** | §2.1 |
| Nontrivial square `a=c²` with `x≠±c` factors `N` | **proved** | Prop. 2.1 |
| Nontrivial `(SRC)` root satisfies `|x| ≥ √(N-A)` | **proved** | Prop. 3.1 |
| Coppersmith univariate window is `N^{1/2-ε}`; nontrivial root is above it | **proved**, given Coppersmith | §3.2 |
| Bivariate `x²-a` condition fails by `N^{1/3}/A` | **proved**, within the standard construction | §3.3 |
| Solving `x²≡a` for chosen `a` is Rabin-equivalent to factoring | **proved** | Prop. 3.2 |
| Random `x` needs `≈N/A` trials per relation | **heuristic** (uniformity) | §4.1 |
| Near-square values satisfy `|a_k|≤2√(kN)+1`; `R` relations need `A≳√(RN)` | **elementary**; counting heuristic | §4.2 |
| CF/Pell values satisfy `|a|≤2√N`; best cost `L[1/2,1]` | **elementary + heuristic** | §4.3 |
| Rational reconstruction reduces to the same density | **elementary** | §4.4 |
| CRT/Hensel cannot control `x mod N` without factoring | **proved/elementary** | §5.6 |
| Polynomial identities give square identities, hence trivial | **proved** | Prop. 5.1 |
| NFS norm ledger: `1.923` / `1.9019`, value size `exp(DH)`, `α=2/3` | **heuristic** | §6.1 |
| Model no-go: two-sided linear-form family cannot have value exponent `γDH` with `γ≤1` and enough relations | **model** (norm inequalities + Dickman) | §6.2 |
| NFS does not literally produce `(SRC)` | **elementary** | §6.3 |
| Unit-cost `(SRC)` with `α<2/3` gives `L[1/3,0]` | **conditional on the construction** | §1.2 |
| Any construction with `α<2/3` | **open** | §8 |
| Lower bound `α≥2/3` for all constructible families | **open, far out of reach** | §8.3 |

---

## 10. Reproduction

The script checks the constants, the one-sided ledger, the near-square
trade-off, the Coppersmith gap, and the model no-go inequality. It touches no
repository file.

```python
import math

# constants
c_g  = (64/9)**(1/3)                       # 1.922999427
c_m  = ((92+26*math.sqrt(13))/27)**(1/3)   # 1.901883612
c_1s = 2/math.sqrt(3)                      # 1.154700538, one-sided alpha=2/3
print("GNFS %.12f  MNFS %.12f  one-sided %.12f" % (c_g, c_m, c_1s))

# one-sided ledger: minimize max(b + (L/b) log(L/b), 2b)
def ledger(L, n=4000):
    best = None
    for i in range(n):
        # logarithmic grid on (1e-12, L]
        b = math.exp(math.log(1e-12) + (math.log(L)-math.log(1e-12))*i/(n-1))
        u = L/b
        loss = u*math.log(u) if u > 1 else 0.0
        C = max(b+loss, 2*b)
        if best is None or C < best[0]:
            best = (C, b, u, loss)
    return best

for x in (10**6, 10**9, 10**12):
    ell = math.log(x)
    H = x**(1/3)*ell**(2/3)
    DH = x**(2/3)*ell**(1/3)
    print("x=%.0e  H=%.1f  DH=%.1f" % (x, H, DH))
    for alpha in (0.60, 2/3):
        # strong reading log A = x^alpha
        C,b,u,loss = ledger(x**alpha)
        print("  strong a=%.4f  C/H=%.4f  b/H=%.4f  u=%.2f" %
              (alpha, C/H, b/H, u))
        # natural reading log A = x^alpha * ell^(1-alpha)
        C,b,u,loss = ledger(x**alpha * ell**(1-alpha))
        print("  L[a,1] a=%.4f  C/H=%.4f  b/H=%.4f  u=%.2f" %
              (alpha, C/H, b/H, u))

# near-square trade-off: R relations at value A need K ~ N (R/(2A))^2
def near_square(bits, alpha):
    x = bits*math.log(2)
    ell = math.log(x)
    A = math.exp(x**alpha)
    B = math.exp(x**(alpha/2) * ell**(1-alpha/2))
    K = math.exp(x) * (B/(2*A))**2
    return math.log(K, 2), A, B
for bits, alpha in ((512, 0.6), (512, 2/3), (1024, 0.6)):
    lk, A, B = near_square(bits, alpha)
    print("bits=%d alpha=%.2f  log2 K=%.1f  log2 A=%.1f  log2 B=%.1f"
          % (bits, alpha, lk, math.log(A,2), math.log(B,2)))

# Coppersmith gap: root >= sqrt(N-A) = N^(1/2)(1-O(A/N)),
# window N^(1/2-eps).  A = exp(x^alpha) = N^(1-alpha+o(1)).
for bits in (512, 1024):
    for alpha in (0.6, 2/3):
        # log2(1 - 2^{-bits(1-alpha)}) is 0 for these sizes; print both terms
        corr = math.log2(1 - 2**(-bits*(1-alpha))) if bits*(1-alpha) < 1000 else 0.0
        print("bits=%d alpha=%.2f  log2 root=%.1f + %.2e  log2 N/2=%.1f"
              % (bits, alpha, bits/2, corr, bits/2))

# model no-go: v <= gamma^2/4, so 2v <= gamma^2/2;
# supply needs 2v >= b + gamma/(3b) >= 2 sqrt(gamma/3).
# These are incompatible for every gamma <= 1 since gamma^3 >= 16/3 is false.
for gamma in (0.25, 0.5, 1.0):
    cap = gamma**2/2
    need = 2*math.sqrt(gamma/3)
    print("gamma=%.2f  box cap 2v<=%.4f  supply needs>=%.4f" %
          (gamma, cap, need))
```

The output reproduces `1.922999427`, `1.901883612`, `1.154700538`, the
one-sided `C/H` values (decreasing to `0` for `α<2/3`), the exponential
near-square `K`, the Coppersmith `log2 root ≈ bits/2`, and the no-go
incompatibility `γ²/2 < 2√(γ/3)` for `γ≤1`. At `α=2/3` the tabulated
`L[a,1]` values are about `1.12` at `x=10^{12}`, converging slowly to
`2/√3=1.1547`; the `strong` values continue to decrease. The asymptotic
constants quoted in §1 are the limits.

---

## 11. References and internal links

**External.**

- D. Coppersmith, *Finding a small root of a univariate modular equation*,
  EUROCRYPT '96, LNCS 1070, 155–165.
- D. Coppersmith, *Finding a small root of a bivariate integer equation;
  factoring with high bits known*, EUROCRYPT '96, LNCS 1070, 178–189.
- N. Howgrave-Graham, *Finding small roots of univariate modular equations
  revisited*, Cryptography and Coding 1997.
- J.-S. Coron, *Finding small roots of bivariate integer polynomial equations
  revisited*, EUROCRYPT 2004, LNCS 3027, 492–505.
- M. O. Rabin, *Digitalized signatures and public-key functions as intractable
  as factorization*, MIT/LCS/TR-212, 1979.
- C. Pomerance, *A tale of two sieves*, Notices Amer. Math. Soc. 43 (1996),
  1473–1485.
- D. Coppersmith, *Modifications to the number field sieve*, J. Cryptology 6
  (1993), 169–180.
- J. D. Lee and R. Venkatesan, *Rigorous analysis of a randomised number field
  sieve*, J. Number Theory 187 (2018), 92–159.
- D. A. Burgess, *The distribution of quadratic residues and non-residues*,
  Mathematika 4 (1957), 106–112; the least-residue literature is the natural
  source of lower bounds for `S_A`.

**Internal.**

- [padic-crt-source.md](padic-crt-source.md): the `(SRC)` statement, the
  master ledger, the CRT/Hensel circularities.
- [coppersmith-mnfs-constant.md](coppersmith-mnfs-constant.md): the two-sided
  NFS/MNFS ledger and the `1.923`/`1.9019` constants.
- [lattice-svp-factoring.md](lattice-svp-factoring.md): Coppersmith root
  bounds, the density–dimension trade-off, LLL polynomial selection.
- [higher-genus-source.md](higher-genus-source.md) and
  [algebraic-tori-source.md](algebraic-tori-source.md): attached group size
  `≥p≈√N`, `L[1/2]` obstruction, auxiliary attachment gaps.
- [terminal-dimension-barrier.md](terminal-dimension-barrier.md),
  [terminal-3d-form.md](terminal-3d-form.md),
  [terminal-3d-cost.md](terminal-3d-cost.md): higher-dimensional norm
  constants `2.2894`/`2.5438`.
- [keybreak-linearized-square-sampler.md](keybreak-linearized-square-sampler.md):
  the polynomial-time short-square sampler for `X>N^{2/3}`; it does not reach
  the `exp(x^α)` regime and is the state of the art for linearized sampling.
- [represented-square-height.md](represented-square-height.md): small
  represented squares via quadratic forms and the continued-fraction
  obstruction.
- [non-nfs-paradigm-screen.md](non-nfs-paradigm-screen.md): the general
  screen and the four barriers.
- [smoothness-constant-shaving.md](smoothness-constant-shaving.md): the
  large-prime/CRT cycle finding has zero leading-order gain.

---

## 12. One-paragraph summary

The small-representative congruence supply `(SRC)` is not a smoothness
problem; it is a construction problem. Without a nontriviality clause it is
satisfied by `x=t`, `a=t²` for every `α`, and the resulting relations are
integer identities. With nontriviality, `x²=kN+a` with `k≠0` forces
`x≥√(N-A)`, so the root is a full-size residue and Coppersmith's
`N^{1/2-ε}` window, the bivariate determinant condition, and every small-root
lattice fail. Choosing `a` first and solving for `x` is Rabin-equivalent to
factoring; choosing `x` first and hoping the residue is small has density
`A/N`, so random search costs `N/A` and the near-square/continued-fraction
families cost `L[1/2,1]` or worse. The only known `α=2/3` source is the NFS
norm family, which is two-sided and does not literally produce individual
square congruences. A unit-cost `(SRC)` with `α<2/3` would give a one-sided
ledger cost `exp(o(H))`, i.e. `L[1/3,0]`, and would be a stronger result than
the `1.90` target. No such construction is known; a proof of impossibility
would be a new lower bound on constructible small quadratic residues, and is
far out of reach.
