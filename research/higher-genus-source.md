# Higher-genus class groups as an NFS terminal relation source

**Status.** Research note. It changes no existing file, ledger, Lean file or
Makefile, and makes no claim of a new general factoring bound. The constants
below are labelled **[proved]**, **[heuristic]**, **[accounting]** or **[open]**
as in `terminal-dimension-barrier.md`. The short answer is:

> No genus attached to `N` gives a *uniform* (worst-case) proved or heuristic
> `L[1/3,c]` coefficient below `1.90`. The best attached class-group source is
> the quadratic Lenstra–Pomerance `L[1/2,1]`; for an attached group, genus two
> and three are *not* `L[1/3]` at all (their fixed-genus index calculus is
> polynomial in the group size), and higher-degree number fields are
> `L[1/2,√(2(1−1/d))]`, which moves away from LP as `d` grows. In the
> growing-genus Enge–Gaudry–Thomé (EGT) model the constant is
> `(64κ/9)^{1/3}` with `κ = deg_X·deg_Y/g > 1`, so its infimum is exactly the
> GNFS value `1.923` and it is above MNFS `1.9019`. Heuristic constants below
> `1.90` exist for **unattached** auxiliary Jacobians (for example genus 2
> over a field of size `exp(Θ(H))`, or the EGT route with `Q=N^δ`,
> `δ < 0.964` at `κ=1`), but they price the discrete logarithm in the auxiliary group,
> not factoring `N`; they become a factoring source only with the missing
> norm-windowed short-product / sumset-expansion / attachment theorems.

The rest of the note derives this in the repository's `H = Λ(N)` units and
states the exact missing statements.

---

## 1. Units and the target row

Write

\[
  H=\Lambda(N)=(\log N)^{1/3}(\log\log N)^{2/3},\qquad
  D=\Bigl(\frac{\log N}{\log\log N}\Bigr)^{1/3},
\]

so `H = D log log N` and `log N = D² H`. A cost `exp((c+o(1))H)` has
coefficient `c`; an `L[α,c]`-type cost relative to a group of size `Q` is

\[
  L_Q[\alpha,c]=\exp\!\bigl(c(\log Q)^\alpha(\log\log Q)^{1-\alpha}+o(\cdot)\bigr).
\]

The NFS terminal row in the single-field accounting is
`(64/9)^{1/3}=1.922999427…`; MNFS is
`((92+26√13)/27)^{1/3}=1.901883612…`. A replacement relation source must

1. produce a relation supply at coefficient below `1.90`;
2. be **attached** to `N`: its relations must feed the same square congruence
   modulo `N`, not a discrete-log problem in an unrelated group;
3. be constructible uniformly in `N`;
4. supply enough independent rows (rank), not merely one representative per
   class.

Items 2 and 4 are where every class-group proposal below fails.

---

## 2. Generic class-group accounting

Let `G` be a finite abelian group (a class group or a Jacobian) with

\[
  |G|=\exp(\delta H),\qquad \delta>0,
\]

a factor base `S` of prime ideals/divisors of norm at most `exp(βH)`, so
`|S|=\exp((β+o(1))H)`, and suppose relations are smooth elements/divisors of
norm `exp(ξH)`. The Dickman probability is `ρ(u)` with `u=ξ/β`, and
`−log ρ(u)=u log u+O(u)`. One needs about `|S|` relations, so

\[
  \text{relation collection}=\exp\!\bigl([β+(\xi/β)\log(\xi/β)]H+o(H)\bigr),
\]

the sparse linear algebra costs `exp(2βH+o(H))`, and a target descent costs the
same smoothness factor as one relation.

There are two regimes.

**(a) `ξ=O(1)`.** Take `β=1/\sqrt{\log H}`. Then `u=ξ/β=O(\sqrt{\log H})`,
`u log u=O(\sqrt{\log H}\log\log H)=o(1)` in `H` units, and the whole cost is
`exp(o(H))`, coefficient **0**. This is the `r44` “relation / linear algebra
transport coefficient 0” of `r44-class-group-transport.md`. It is conditional
on two things that are not automatic:

* a smooth element of norm `exp(O(H))` exists in **every** target class;
* the resulting rows have full rank.

For an arbitrary class group neither is known; the first is **(SPR)** below.

**(b) `ξ=Θ(D)`.** Here the norm is on the larger `DH` scale,
`exp(ξ D H)=L[2/3,·]`, not on the `H` scale. Then `u=ξD/β`, and because
`D log log N=H`,
\[
  u\log u=\frac{\xi D}{\beta}\Bigl(\log D+\log\frac{\xi}{\beta}\Bigr)
  =\frac{\xi}{3\beta}H+o(H).
\]
The total coefficient is `β+ξ/(3β)`, minimized at `β=√(ξ/3)`, giving
\[
  c_{\text{rel}}=2\sqrt{\xi/3}. \tag{2.1}
\]
For the GNFS algebraic height at the terminal optimum, the height coefficient
is `1.5√C=2.079` (with rational height `A=√C/2`, box half-width `v=C/2`, and
field-degree coefficient `2/√C`), so (2.1) gives about `1.665`. This number is
**not** a factoring constant: it drops the
rational side and the square-lift condition. It is useful only as a warning:
an “algebraic-side-only” relation source can look below `1.90` while producing
no factor.

**The load-bearing point.** A class group by itself does not lower the
smoothness cost of the elements that represent its classes; it organizes
relations among them. The cost of a class-group relation source is bounded
below by the smoothness cost of whatever elements represent the classes. For an
attached number field those elements are reduced ideals of norm `√|Δ|` or the
NFS elements; neither gives an `L[1/3]` constant below `1.923` (§3). For a
curve over a small finite field the elements can be small-degree functions,
which is exactly what gives the EGT `L[1/3]` result (§4) — but then the curve
is not attached to `N`.

---

## 3. Number-field class groups: the honest `L[1/2]` calculation

This is the `L[1/2]` analogue of §2, with the factor base on the
`√(n log n)` scale rather than the `H` scale; the two scales should not be
mixed.

Let `K` have degree `d` over `Q` and discriminant `Δ_K`. The class number
satisfies `h=|Cl(K)|≈|Δ_K|^{1/2}`. If `K` is built from a polynomial `f` of
degree `d` with a root `m` modulo `N` (the NFS/NFS-like construction), then
`f` has coefficients of size `N^{1/d}` and

\[
  \log|\Delta_K|\le \log|\operatorname{disc} f|=(2-2/d)\log N+O(1).
\]

Write

\[
  \log|\Delta_K|=2\theta\log N+o(\log N),\qquad \theta\le 1-\frac1d,
\]

with equality in the worst case (an index-maximal `f`); a smaller field
discriminant only lowers `c`. For `d=2` this is the quadratic order `D=-N`
(up to a bounded factor), with
`θ=1/2`; for `d=3`, `θ=2/3`; as `d→∞`, `θ→1`.

**Group size.** `h=exp(θ log N+o(log N))=exp(θ n)`, `n=log N`.
This is exponential in `n`, not `H`.

**Arithmetic.** Composition and reduction in `Cl(K)` cost
`poly(d,\log N)` bit operations; with fast polynomial arithmetic this is
`exp(O(\log d+\log\log N))=\exp(o(H))`, because `d=O(D)` and
`\log D=O(\log n)`.
So per-operation arithmetic is free in `H` units. (A crude `d^d` bound would
contribute `\exp(O(d\log d))`; for the NFS degree `d\sim D` that is
`\exp(O(H))`, which is why one must use fast arithmetic, not the crude bound.)

**Element and smoothness data.** Reduced ideals have norm at most
`√|Δ_K|=\exp(θ n)`. Take a factor-base cutoff

\[
  y=\exp(\beta\sqrt{n\log n}),\qquad |S|=\exp(\beta\sqrt{n\log n}+o(\cdot)).
\]

For a random reduced ideal, `u=θ n/(\beta\sqrt{n\log n})=(θ/β)\sqrt{n/\log n}`,
and

\[
  -\log\rho(u)=u\log u
  =\frac{θ}{2β}\sqrt{n\log n}+o(\sqrt{n\log n}).
\]

The number of trials is `|S|/ρ(u)`, so the cost is

\[
  \exp\!\Bigl(\bigl(\beta+\frac{θ}{2β}\bigr)\sqrt{n\log n}+o(\cdot)\Bigr).
\]

Minimize over `β`: `β=√(θ/2)`, and

\[
  \boxed{\ c_{1/2}=\sqrt{2θ}=\sqrt{2(1-1/d)}\ } \tag{3.1}
\]

in `L[1/2,c]` units. The linear algebra cost is `|S|²`, i.e.
`2β√(n log n)=√(2θ)√(n log n)`, the same leading constant, so it does not
change (3.1).

| `d` | `θ=1−1/d` | `c_{1/2}=√(2θ)` | comment |
|---:|---:|---:|---|
| 2 | 0.5 | **1.000000** | exactly the LP quadratic-order constant |
| 3 | 0.6667 | 1.154701 | worse than LP |
| 4 | 0.75 | 1.224745 | worse |
| 5 | 0.8 | 1.264911 | worse |
| 10 | 0.9 | 1.341641 | worse |
| 100 | 0.99 | 1.407125 | worse |
| `∞` | 1 | **1.414214** | `√2`, the limit |

**Interpretation.** Higher-degree number fields do **not** improve the
class-group relation source. They increase `|Δ_K|`, hence the norm of a
reduced ideal, hence the smoothness loss. The NFS advantage of higher degree
comes from the *element* norm `N^{1/d}` shrinking, not from the class group;
a class-group relation source uses reduced ideals of norm `√|Δ_K|`, which grows
with `d`. The `d=2` row is exactly the Lenstra–Pomerance
`L[1/2,1]` benchmark, which is a consistency check on the accounting.

**Cross-`α` warning.** `L[1/2,1.414]` is not comparable to `L[1/3,1.923]`.
For `N=2^{1024}`, `n=709.78`, `H=31.27`:

\[
  \log_{10}L[1/2,1]=29.65,\quad
  \log_{10}L[1/2,√2]=41.93,\quad
  \log_{10}L[1/3,1.922999]=26.12.
\]

So even the *smallest* number-field constant, `1`, is about `10^{3.5}` times
worse than GNFS at 1024 bits, and the gap grows as
`n^{1/6}/(\log n)^{1/6}` in the exponent. A table entry “1.0 < 1.90” in
different `α` is meaningless.

---

## 4. Jacobians of higher-genus curves

### 4.1 Group size and arithmetic

For a curve `C/F_q` of genus `g`, the Jacobian has

\[
  Q=|J(C)(F_q)|=q^{g+o(g)}
\]

by the Weil bound. A divisor class is represented by a reduced divisor of
degree `g`; Cantor's algorithm composes and reduces in `poly(g,\log q)` field
operations. For `g=2` one can use Kummer-surface arithmetic, for `g=3` Cantor
or explicit Mumford arithmetic. In all cases the per-operation cost is
`poly(g,\log q)`, which is `exp(o(H))` as long as `g=\exp(o(H))` and
`\log q=\exp(o(H))`.

The relation probability depends on the regime.

### 4.2 Fixed genus 2 and 3: not `L[1/3]`

For fixed `g`, the factor base is essentially all places of small degree, and
relations are abundant; the bottleneck is linear algebra over roughly `q`
variables. The best known index-calculus complexities are

\[
  \widetilde O(q^{\,2-2/g})\quad(g\ge3),
  \qquad
  \widetilde O(q^{\,g/2})\ \text{(Pollard) for }g=2,
\]

from Gaudry–Thomé–Thériault–Diem. In terms of the group size `Q=q^g`,

\[
  \text{cost}=Q^{\,e_g},\qquad
  e_g=\frac{2(g-1)}{g^2}. \tag{4.1}
\]

| `g` | `e_g=2(g−1)/g²` | cost in `Q` | cost for attached `Q=p^g`, `p≈√N` |
|---:|---:|---|---|
| 2 | 0.5 | `Q^{1/2}` | `N^{1/2}` |
| 3 | 0.4444 | `Q^{4/9}` | `N^{2/3}` |
| 4 | 0.375 | `Q^{3/8}` | `N^{3/4}` |
| 5 | 0.32 | `Q^{8/25}` | `N^{4/5}` |
| 10 | 0.18 | `Q^{9/50}` | `N^{9/10}` |

These are **polynomial in `Q`**, i.e. `L_Q[1,c]` in `Q` units, not
`L_Q[1/3]`. When the curve is attached to `N` by reduction modulo a prime
factor `p≈√N`, the group size is `p^g` and the cost is `N^{g e_g/2}`, a
polynomial in `N`. For `g=2` this is `N^{1/2}`, no better than trial division;
for `g=3` it is `N^{2/3}`, worse. Both are far above the subexponential NFS
cost. For such an attached group there is therefore **no finite `L_N[1/3,c]`
coefficient at all**, let alone one below `1.90`. (If the same fixed-genus
group is auxiliary with `Q=exp(ηH)` in the notation of §4.5, the cost is
`L_N[1/3,e_gη]`.)

A one-line remark on the smooth-order (HECM) route: an ECM-style search on a
group of order `p^g` has `L_p[1/2,√(2g)]`, i.e. `√2` for `g=1`, `2` for
`g=2`, `√6=2.449` for `g=3`. Genus again increases the constant.

For **non-hyperelliptic genus 3** curves, Diem's index calculus is better:
`Õ(q)` group operations, i.e. `Q^{1/3+o(1)}`, against `Q^{4/9}` for the
hyperelliptic double-large-prime algorithm. For an attached curve `Q=p³` this
is still `p=N^{1/2}`; for an auxiliary `Q=exp(ηH)` it gives
`L_N[1/3,η/3]`, slightly better than the genus-2 auxiliary `η/2`. The
attachment conclusion is unchanged.

### 4.3 Growing genus: the EGT `L[1/3]` theorem

The `L[1/3]` regime requires `g→∞`, indeed `g≥(\log q)^ρ` with `ρ≥2`. EGT
prove the following.

> **EGT Theorem 7 [heuristic, Heuristics 5–6].** For a family of plane curves
> of genus `g_i` over `F_{q_i}` with degrees `n_i` in `Y` and `d_i` in `X`,
> suppose `n_i d_i/g_i≤κ`, `g_i≥(\log q_i)^ρ` (`ρ≥2`), and
> `n_i,d_i≫(g_i/M_i)^{1/3}`. Then the discrete logarithm in `Jac(C)(F_{q_i})`
> costs
> \[
>   L_{q_i^{g_i}}[1/3,\,c+o(1)],\qquad
>   c=\Bigl(\frac{64κ}{9}\Bigr)^{1/3}. \tag{4.2}
> \]

Here is the derivation in the EGT parameters, because it is the source of the
constant. Let `ν,δ` be the `Y`- and `X`-degree coefficients of a relation
function `φ`, and let `b` be the factor-base coefficient. The norm degree is

\[
  \deg_X \operatorname{Res}_Y(\varphi,C)
  \le κ(ν+δ)g^{2/3}M^{1/3}
  =\log_q L(2/3,\kappa(ν+\delta)),
\]

where EGT normalize `L(α,c)` by `log_q L(α,c)=c g^α M^{1-α}`; the final
`L_{q^g}[1/3,c]` below is the standard one. The factor base has `L(1/3,b)`
elements, the smoothness probability is
`L(1/3,-\kappa(ν+\delta)/(3b))`, and the number of distinct `φ` is
`L(1/3,\kappaνδ)`. The relation supply and the sparse linear algebra give

\[
  \kappaνδ-\frac{\kappa(ν+\delta)}{3b}=b,\qquad
  \kappaνδ=2b.
\]

Hence `ν+δ=3b²/κ`, `νδ=2b/κ`. The quadratic in `X` has real roots iff

\[
  \Bigl(\frac{3b^2}{κ}\Bigr)^2\ge \frac{8b}{κ}
  \iff b^3\ge \frac{8κ}{9},
\]

and the total coefficient is `c=2b=(64κ/9)^{1/3}`. At `κ=1`:
`b=(8/9)^{1/3}=0.96150`, `ν=δ=1.38672`, `c=1.922999` exactly the GNFS
constant. At `κ=2`: `b=1.21141`, `c=2.422827`.

### 4.4 The geometric floor `κ>1`

The parameter `κ=n d/g` is not free. If a smooth curve of genus `g` has two
independent maps of degrees `n` and `d` to `P^1`, the product map has image a
curve of bidegree `(n,d)` in `P^1×P^1`, whose arithmetic genus is
`(n−1)(d−1)` by adjunction. Hence

\[
  g\le(n-1)(d-1)<nd,
  \qquad
  κ=\frac{nd}{g}>\frac{nd}{(n-1)(d-1)}>1. \tag{4.3}
\]

For a smooth plane model of degree `n=d`, the genus bound is
`g≤(n−1)(n−2)/2`, so `κ≥2n²/((n−1)(n−2))→2`, giving `c→2.4228` rather than
`1.923`. For the `C_{ab}` curves used by EGT, `g=(n−1)(d−1)/2`, so `κ≈2` and
the same `2.4228` appears. The value `κ=1` is an infimum approached only by
extremal families with `g≈(n−1)(d−1)`; it is not attained by a smooth plane
curve.

Consequently, **within the EGT model the constant is strictly greater than
`1.923` for every actual curve family, with infimum `1.923`.** In particular it
never reaches `1.90`, let alone goes below it. The only way to lower (4.2) is a
new relation function whose norm degree is smaller than
`κ(ν+δ)g^{2/3}M^{1/3}`, i.e. a new short-product/norm-bound theorem; the
genus alone cannot do it.

### 4.5 Attaching an EGT curve to `N`

The EGT group is a Jacobian over a finite field `F_q`. To use it as a factoring
relation source one must attach it to `N`, which in practice means reducing a
curve modulo a prime factor `p|N`; then `q=p`.

> **Lemma (EGT–attachment incompatibility) [elementary, given EGT's
> hypotheses].** Let `p` be the smallest prime factor of `N`. Suppose the
> relation source is the reduction modulo `p` of a genus-`g` curve, so
> `Q≥p^g`, and suppose the EGT regime applies: `g≥(\log p)^ρ`, `ρ≥2`.
> If `p≥N^{ρ_0}` for a fixed `ρ_0>0` (the regime where trial division is not
> already cheaper), then
> \[
>   \log Q\ge g\log p\ge(\log p)^{ρ+1}
>   \ge (\rho_0\log N)^{ρ+1},
> \]
> which is `ω(\log N)`, and the `L[1/3]` coefficient of `Q` converted to `N`
> units diverges. Conversely, if `Q=N^δ` with `δ=O(1)`, then
> `g=δ\log N/\log p=O(δ/\rho_0)=O(1)`, contradicting `g≥(\log p)^ρ→∞`.

In words: **the EGT `L[1/3]` regime needs a small base field and a large
genus; attachment to `N` needs a large base field `p` and hence a small genus
if the group is to have size `N^δ`. The two requirements are incompatible.**
An attached curve is therefore either in the fixed-genus polynomial regime
(§4.2, `N^{1/2}` or `N^{2/3}`) or in a super-polynomial group whose `L[1/3]`
coefficient diverges.

The lemma is a **worst-case** statement. A general factoring bound is the
maximum over inputs; the maximum has `p≈√N`, and then `Q≥N^{g/2}`. For fixed
`g` the attached cost is polynomial in `N` (`N^{g e_g/2}`), and for the EGT
growing-genus regime the coefficient diverges. Inputs with smaller `p` may be
cheaper, but trial division already gives coefficient at most `1` there, so
they do not lower the worst-case coefficient. This is why the verdict below is
stated uniformly in `N`.

The only way to realize the EGT `L[1/3]` saving is an **auxiliary** curve over
a small `F_q`, with `Q=q^g=N^δ` and `g≈(δ\log N)^{2/3}`,
`q≈\exp((δ\log N)^{1/3})`. Then (4.2) gives

\[
  L_Q[1/3,c]=L_N[1/3,\,c\,\delta^{1/3}],\qquad
  c=\Bigl(\frac{64κ}{9}\Bigr)^{1/3}. \tag{4.4}
\]

For `κ=1` this is `1.922999·δ^{1/3}`. It is below `1.90` exactly when

\[
  \delta<\Bigl(\frac{1.90}{1.922999}\Bigr)^3=0.96455. \tag{4.5}
\]

So, for example, an auxiliary genus-`g` curve with `Q=N^{1/2}` would give the
heuristic coefficient `1.922999·2^{-1/3}=1.5257`, and `Q=N^{1/4}` would give
`1.2114`. These are genuine EGT-model `L[1/3]` constants below `1.90` — but
they are constants for the **discrete logarithm problem in the auxiliary
Jacobian**, not for factoring `N`. Nothing in the EGT theorem maps the
auxiliary relations to a square congruence modulo `N`.

The factor-base/group-size constraint gives a narrow lower edge:
`|S|≤|Q|` requires `bδ^{1/3}≤δ`, i.e. `δ≥b^{3/2}`. For `κ=1`,
`b=0.96150` and `δ≥0.94281`; the sub-`1.90` window is therefore
`δ∈[0.94281,0.96455)`, about a 2% range, and it exists only at `κ≈1`, i.e.
only for extremal curve families approaching the adjunction bound. At `κ=2`
the constraint is `δ≥1.333`, already above the threshold `0.482`, so no
sub-`1.90` value is possible.

**Fixed-genus auxiliary groups.** There is a second unattached route that does
not need the EGT growing-genus hypotheses. Take a fixed genus `g=2` or `3`
curve over a finite field `F_q` with `Q=q^g=exp(ηH)`, so `q=exp(ηH/g)`. The
fixed-genus index calculus of §4.2 then costs

\[
  q^{2-2/g}=\exp(e_g\eta H)=L_N[1/3,\,e_g\eta],\qquad
  e_g=\frac{2(g-1)}{g^2}. \tag{4.6}
\]

For `g=2` this is `L_N[1/3,η/2]`, below `1.90` for `η<3.8`; for `g=3` it is
`L_N[1/3,4η/9]`, below `1.90` for `η<4.275`. These are positive `H`-coefficients,
not the coefficient-`0` EGT row: the EGT construction uses a much smaller base
field and a growing genus, and its `L_Q[1/3]` cost is `exp(o(H))` when
`Q=exp(ηH)`. The fixed-genus route is therefore a fallback for a source
restricted to genus 2/3, not an improvement on EGT. It is still a constant for
the discrete logarithm in the auxiliary Jacobian. Nothing in (4.6) maps a
relation to a square congruence modulo `N`; `(ATT)` is still missing. For `g`
growing beyond the fixed-genus range, the EGT row (4.4) takes over.

The numerical message is that the auxiliary class-group source is **not
expensive in `H` units** — the EGT route with `Q=exp(ηH)` is `exp(o(H))`, and
the fixed-genus routes are positive but small coefficients. The obstruction is
structural: the attachment `(ATT)` and the norm-window/short-product condition
`(SPR-g)`, not a large constant. This is the same conclusion as
`r44-class-group-transport.md`, now for a higher-genus source.

---

## 5. What the smoothness and rank steps actually assume

For the number-field calculation of §3 the gaps are the standard ones:

* **[heuristic]** Dickman's `ρ(u)` applies to reduced ideal norms, uniformly
  over classes. The average-case version is the KeyBreak-type input used
  elsewhere in this repository; the every-class version is not proved.
* **[heuristic/GRH]** A factor base of small prime ideals generates `Cl(K)`
  and the relation matrix has full rank. Bach's bound gives generation under
  GRH, not rank or smoothness in each prescribed class.

For the EGT calculation of §4 the gaps are EGT's own:

* **Heuristic 5 [heuristic].** The affine divisor of a uniformly random
  polynomial `φ` with the imposed degree bounds is as likely to be
  factor-base-smooth as a random effective divisor of the same degree. The
  smoothness of *random* divisors is proved (EGT Proposition 2, arithmetic
  semigroups); the distribution of *principal* divisors is the assumption.
* **Heuristic 6 [heuristic].** The relations found span the full relation
  lattice with the same probability as random relations.

Neither heuristic gives a bound below `1.923`; Heuristic 5 is exactly the
relation-probability input that produces the `L(1/3,-κ(ν+δ)/(3b))` factor, and
Heuristic 6 is the rank input that lets the linear algebra finish.

---

## 6. The exact missing theorem

There are two distinct gaps, and both must be closed for a class-group source
to replace the NFS terminal relation supply.

### 6.1 The norm-windowed short-product / expansion theorem

This is the gap already isolated in `r44-class-group-transport.md`, stated here
for a higher-genus source.

> **(SPR-g).** For every curve `C/F_q` in the auxiliary family, with
> `G=Jac(C)(F_q)` of size `exp(δH)`, every target class `c∈G`, and every level
> `y` of the NFS terminal schedule, there is a principal divisor `(φ)` of
> class `c` whose norm lies in the prescribed window
> `[exp(yH),exp(g(y)H)]`, whose prime factorization uses only places of degree
> at most `μ=exp(βH)`, which is a product of at most `L=y/β` such places, and
> which is constructible in `exp((δ/4+o(1))H)` time and memory.

The stronger nested version `(SPR+)` requires the same for the whole
parent/child chain of the terminal descent, not just one top class. The
birthday/meet-in-the-middle variants replace `(SPR-g)` by

> **(EXP).** The Cayley graph of `G` generated by the factor base has diameter
> at most `L`, and the structured product sets meet every target coset with
> probability at least `1/2` after `exp((δ/4+o(1))H)` samples;

or by the complete-sequence statement

> **(CSP).** There is a constructible set of `t=log₂|G|+O(log log|G|)` small
> places whose subset sums cover `G`, searchable in `2^{t/2} poly` time.

GRH plus Bach's generation theorem does not imply `(SPR-g)`, `(EXP)` or
`(CSP)`. The worst case is a cyclic group with one generator (diameter `h`),
and redundant generators can have tiny sumsets.

### 6.2 The attachment theorem

Even `(SPR-g)` only represents classes in the auxiliary Jacobian. A factoring
source also needs

> **(ATT).** A polynomial-time map from the auxiliary relation lattice (or a
> quotient of it) to the NFS square congruence modulo `N`, such that a
> nontrivial dependency in `G` yields a nontrivial factor of `N` with
> non-negligible probability.

For a curve over `Z/N`, `(ATT)` is supplied by the gcd checks in Cantor
arithmetic (the HECM route), but then `q=p` and Lemma 4.5 applies, so the
group is too large for the EGT saving. For an auxiliary curve over a small
`F_q`, `(ATT)` is exactly what is missing: the curve has no `N`-dependence, and
there is no known homomorphism from its Jacobian to a square congruence
modulo `N`.

A proof of `(SPR-g)` alone would make the coefficient-`0` transport row of §2
real for an auxiliary class group. A proof of `(SPR-g)+(ATT)` would turn the
sub-`1.90` EGT constants of (4.4)–(4.5) into a factoring coefficient. Neither
is known.

---

## 7. Comparison table and verdict

| Source | Group size | Arithmetic | Relation/smoothness | Coefficient | Status |
|---|---|---|---|---|---|
| Quadratic order `D=−N` (LP) | `exp(n/2)` | `poly(log N)` | reduced ideals, norm `exp(n/2)` | `L[1/2,1]` | **proved**, general |
| Degree-`d` number field, `d=3` | `exp(2n/3)` | `poly(d,log N)` | reduced ideals, norm `exp(2n/3)` | `L[1/2,1.1547]` | heuristic |
| Degree-`d` number field, `d→∞` | `exp(n)` | `poly(d,log N)` | reduced ideals, norm `exp(n)` | `L[1/2,√2]` | heuristic |
| Genus 2 curve, fixed `g` | `p²` | Kummer/Cantor | abundant divisors, linear algebra | `N^{1/2}` (no `L[1/3]`) | heuristic |
| Genus 3 curve, fixed `g` | `p³` | Cantor | abundant divisors, linear algebra | `N^{2/3}` (no `L[1/3]`) | heuristic |
| EGT growing `g`, `κ→1` (infimum) | `q^g` | `poly(g,log q)` | smooth principal divisors | `L_Q[1/3,1.923]` | heuristic |
| EGT growing `g`, plane/`C_{ab}`, `κ≈2` | `q^g` | `poly(g,log q)` | same | `L_Q[1/3,2.4228]` | heuristic |
| Attached EGT curve (`q=p`) | `≥p^g` | `poly(g,log p)` | same | coefficient diverges | **incompatible** (Lemma 4.5) |
| Auxiliary EGT, `Q=exp(ηH)` | `exp(ηH)` | `poly(g,log q)` | smooth principal divisors | `L_N[1/3,0]` (`exp(o(H))`) | heuristic, **unattached** |
| Auxiliary EGT, `Q=N^δ`, `δ<0.964` | `N^δ` | `poly(g,log q)` | same | `L_N[1/3,1.923δ^{1/3}]` | heuristic, **unattached** |
| Auxiliary genus 2, `Q=exp(ηH)` | `exp(ηH)` | Kummer/Cantor | abundant divisors | `L_N[1/3,η/2]` | heuristic, **unattached** |
| Auxiliary genus 3, `Q=exp(ηH)` | `exp(ηH)` | Cantor | abundant divisors | `L_N[1/3,4η/9]` | heuristic, **unattached** |
| Auxiliary non-hyperelliptic genus 3, `Q=exp(ηH)` | `exp(ηH)` | Diem | abundant divisors | `L_N[1/3,η/3]` | heuristic, **unattached** |
| NFS terminal row | — | — | — | `1.922999` | heuristic/accounting |
| MNFS | — | — | — | `1.901884` | heuristic |
| r44 headline | — | — | — | `1.9431417` | conditional |

**Verdict.**

1. **No attached genus gives a uniform `L[1/3,c]` with `c<1.90`.** Fixed genus 2 and 3
   are polynomial in `N` (`N^{1/2}`, `N^{2/3}`); growing genus attached to `N`
   is incompatible with the EGT regime (Lemma 4.5); higher-degree number
   fields are `L[1/2,√(2(1−1/d))]`, with `d=2` giving exactly LP's
   `L[1/2,1]` and larger `d` giving a larger `L[1/2]` constant.
2. **The EGT constant is `>1.923` for every actual smooth curve family in the
   EGT class, with infimum `1.923`**, because `κ>1` by adjunction. The infimum
   is the GNFS value, approached only asymptotically; it is above MNFS
   `1.9019`.
3. **Heuristic sub-`1.90` constants exist only for unattached auxiliary
   Jacobians** — the EGT route with `Q=exp(ηH)` (coefficient `0`, i.e.
   `exp(o(H))`), the EGT route with `Q=N^δ`, `δ<0.964` (coefficient
   `1.923δ^{1/3}`), or a fixed genus 2/3 curve with `Q=exp(ηH)` (coefficients
   `η/2`, `4η/9`, or `η/3` for non-hyperelliptic genus 3). They price the
   discrete logarithm in that Jacobian, not factoring `N`. Turning them into a
   factoring source requires `(SPR-g)`/`(EXP)`/`(CSP)` **and** `(ATT)`.
4. **The best attached class-group source remains LP `L[1/2,1]`** — proved,
   general, and asymptotically far above any `L[1/3,c]` with fixed `c`.

---

## 8. Reproduction

The following Python 3 script checks the constants and the optimization. It
touches no repository file.

```python
import math

c_g = (64/9)**(1/3)
c_m = ((92+26*math.sqrt(13))/27)**(1/3)
print("GNFS  ", c_g)
print("MNFS  ", c_m)

# number-field L[1/2] constant
for d in [2,3,4,5,10,100,10**9]:
    th = 1 - 1/d
    print("d=%s theta=%.6f c=%.9f" % (d, th, math.sqrt(2*th)))

# EGT optimization and the kappa>1 floor
def egt(kappa):
    b = (8*kappa/9)**(1/3)
    c = 2*b
    nu = math.sqrt(2*b/kappa)
    supply = kappa*nu*nu - kappa*(2*nu)/(3*b)
    return b, c, nu, supply

for k in [1, 1.1, 2, 3]:
    b, c, nu, supply = egt(k)
    print("kappa=%.2f b=%.9f c=%.9f nu=%.9f supply=%.9f" %
          (k, b, c, nu, supply))

# attached fixed-genus exponents
for g in range(2, 11):
    e = 2*(g-1)/g**2
    print("g=%d e_g=%.6f e_g*g=%.6f" % (g, e, e*g))

# auxiliary conversion and thresholds
for delta in [0.5, 0.94281, 0.96455, 1.0]:
    print("delta=%.5f c_H=%.6f" % (delta, c_g*delta**(1/3)))
print("delta threshold for 1.90:", (1.90/c_g)**3)
print("factor-base edge kappa=1:", ((8/9)**(1/3))**1.5)

# cross-alpha at 1024 bits
n = 1024*math.log(2)
for a, c in [(1/2,1), (1/2,math.sqrt(2)),
             (1/3,c_g), (1/3,c_m)]:
    print("L[%s,%.6f] log10=%.6f" %
          (a, c, c*n**a*math.log(n)**(1-a)/math.log(10)))
```

The checks reproduce
`1.922999427`, `1.901883612`, `1.386722549` (`ν=δ` at `κ=1`), the equality of
the EGT supply, the table `c_{1/2}=1,1.1547,1.2247,…`, and the threshold
`δ<0.96455`.

---

## 9. Status ledger

| Step | Status | Where |
|---|---|---|
| `h=|Δ|^{1/2+o(1)}`, `|Δ|≤N^{2-2/d+o(1)}` | [proved upper bound; Siegel for the asymptotic] | §3 |
| `L[1/2,√(2(1−1/d))]` optimization | [heuristic] (Dickman, GRH) | §3 |
| Fixed-genus `Q^{2(g−1)/g²}` | [heuristic] (Gaudry–Thomé–Thériault–Diem) | §4.2 |
| EGT `L[1/3,(64κ/9)^{1/3}]` | [heuristic] (EGT Heuristics 5–6) | §4.3 |
| `κ>1` adjunction floor | [proved] (Castelnuovo/adjunction) | §4.4 |
| EGT/attachment incompatibility | [elementary] given EGT hypotheses | Lemma 4.5 |
| `L_N[1/3,1.923δ^{1/3}]` for `Q=N^δ` | [heuristic] (EGT) | §4.5 |
| `(SPR-g)`, `(EXP)`, `(CSP)` | [open] | §6.1 |
| `(ATT)` | [open] | §6.2 |
| Any uniform attached `L[1/3,c<1.90]` | **no known theorem or heuristic** | §7 |

**Which assumption is essential.** The `1.923` floor is the adjunction
inequality `g≤(n−1)(d−1)`, not a smoothness heuristic. The smoothness/rank
heuristics (EGT 5–6) affect whether the EGT algorithm meets its `L[1/3,c]`
cost, not whether `c≥1.923`. To go below `1.923` one needs a relation function
with a smaller norm degree than the EGT bound, or a different attachment that
does not require `q=p`; neither is known.

**What would change the answer.** A curve family with `κ<1` (impossible for a
smooth curve with two independent maps by (4.3)); a proof of `(SPR-g)+(ATT)`
for an auxiliary `Q=N^δ` with `δ<0.964`; or a new norm bound
`deg_X Res_Y(φ,C)=o(κ(ν+δ)g^{2/3}M^{1/3})` that lowers the EGT constant
directly. Absent one of these, the higher-genus source does not beat the
`1.923` wall and does not reach MNFS `1.9019`.

---

## References

- H. W. Lenstra, Jr. and C. Pomerance, *A rigorous time bound for factoring
  integers*, J. Amer. Math. Soc. **5** (1992), 483–516.
  `L[1/2,1]` class-group factoring.
- A. Enge, P. Gaudry and E. Thomé, *An `L(1/3)` discrete logarithm algorithm
  for low degree curves*, J. Cryptology **24** (2011), 24–41; arXiv:0905.2177.
  Theorem 7, Heuristics 5 and 6, and the `(64κ/9)^{1/3}` constant.
- P. Gaudry, E. Thomé, N. Thériault and C. Diem, *A double large prime
  variation for small genus hyperelliptic index calculus*, Math. Comp.
  **76** (2007), 475–495. Fixed-genus `q^{2−2/g}`.
- C. Diem and E. Thomé, *Index calculus in class groups of non-hyperelliptic
  curves of genus three*, J. Cryptology **21** (2008), 593–611.
- D. Coppersmith, *Modifications to the number field sieve*, J. Cryptology
  **6** (1993), 169–180. MNFS constant.
- J. Lee and R. Venkatesan, *Rigorous analysis of a randomised number field
  sieve*, J. Number Theory **187** (2018), 92–159. Heuristic square-congruence
  bounds at `1.923` and `1.9019`.
- `research/r44-class-group-transport.md`: `(SPR)`, `(EXP)`, `(CSP)`, the
  norm-window gap, and the coefficient-`0` transport.
- `research/terminal-dimension-barrier.md`: `H = Λ(N)` accounting, the
  box-guard constant `6^{1/3}`, and the status labels.
- `research/coppersmith-mnfs-constant.md`: the NFS/MNFS/SFNS constants in the
  same `L[1/3,c]` units.
