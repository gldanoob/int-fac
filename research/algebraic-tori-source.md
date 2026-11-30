# Algebraic tori, unit groups and S-unit equations as a relation source

**Status.** Research note. It changes no existing file, ledger, Lean file or
Makefile, and makes no claim of a new general factoring bound. Constants are
labelled **[proved]**, **[elementary]**, **[accounting]**, **[heuristic]** or
**[open]** as in `terminal-dimension-barrier.md` and `higher-genus-source.md`.
The short answer is:

> No attached algebraic torus, no unit group of `Z[1/S]`, and no S-unit
> equation gives a general-`N` per-input `L[1/3,c]` coefficient below `1.90`.
> The obstruction is the **group size**, not a smoothness constant: a group
> scheme attached to `N` by reduction modulo a prime factor `p` has at least
> `p` points at `p`, and in the worst case `p ≈ √N = exp(Θ(D²H))`, which is
> `ω(H)` in the `L[1/3]` scale. Its smooth-order or discrete-log cost is
> therefore `L[1/2]` in `N` (constant at least `1`), never `L[1/3]`. The unit
> group of `Z[1/S]` reduces to the same `L[1/2]` (QS/Dixon) ledger. The only
> attached `L[1/3]` route is the **S-unit group of the NFS number field**,
> where the *elements* have norm `N^{1/d}`; that is exactly NFS and does not
> beat `1.9230`/`1.9019`. Sub-`1.90` constants exist only for **unattached**
> auxiliary tori; they price a discrete logarithm in the auxiliary group, not
> factoring `N`, and become a factoring source only with the missing
> attachment theorem `(ATT-T)`.

The rest of the note derives this in the repository's `H = Λ(N)` units,
separates split from non-split rank, and states the exact missing statements.

---

## 1. Units, the two cost shapes, and the attachment rule

Write

\[
  H=\Lambda(N)=(\log N)^{1/3}(\log\log N)^{2/3},\qquad
  D=\Bigl(\frac{\log N}{\log\log N}\Bigr)^{1/3},
\]

so `H = D log log N` and `log N = D² H`. A cost `exp((c+o(1))H)` has
coefficient `c`.

There are two distinct subexponential shapes in this area, and they must not
be mixed.

**(G) Group-order smoothness.** Let `G` be a finite abelian group of size
`exp(m)`. The `p−1`/`p+1`/ECM-style attack raises an element to a smooth
exponent and hopes that the group order (or the element order) is smooth. The
Dickman ledger gives the heuristic cost

\[
  \exp\bigl((\sqrt2+o(1))\sqrt{m\log m}\bigr)
  =L_G[1/2,\sqrt2]. \tag{1.1}
\]

For a `d`-dimensional torus at `p`, `m = d\log p`, and (1.1) gives
`L_p[1/2,√(2d)]`. This is the shape that all torus and unit-group attacks
follow.

**(N) Norm smoothness.** The NFS does not use a group of size `exp(m)`. It
uses algebraic numbers `a−bα` whose **norm** is `N^{1/d}·E^d`, not `N`. The
smoothness is on the `DH` scale, and the two-sided ledger gives
`L_N[1/3,1.9230]` (GNFS) or `L_N[1/3,1.9019]` (MNFS). The reason NFS reaches
`1/3` is precisely that the elements are small, not that a group is small.

**Attachment rule.** A relation source must produce a square congruence modulo
`N`, i.e. `x² ≡ y² (mod N)` with `x ≢ ±y`, or an element that is trivial at one
prime factor of `N` and non-trivial at the other. There are three known maps.

1. **Reduction mod `p` plus gcd.** A group scheme `G` over `Z/N` reduces to
   `G(F_p)` at each `p|N`. An exponent `E` that kills `G(F_p)` but not `G(F_q)`,
   or an element `t` with `t^E=1 mod p` and `t^E≠1 mod q`, gives a proper
   divisor by `gcd(N, t^E−1)`. This is the `p−1`, `p+1`, ECM and torus
   attachment. It is **gated by `|G(F_p)|`**.
2. **Norm/evaluation `α ↦ m`.** If `f(m) ≡ 0 (mod N)` and `α` is a root of
   `f` in a number field `K`, then `a−bα ∈ K` maps to `a−bm mod N`. A
   dependency with even valuations gives a square in `K` and a square
   congruence modulo `N`. This is the NFS attachment, and it is the only one
   in this note that reaches `L[1/3]`.
3. **Auxiliary group.** A group over a finite field `F_q` unrelated to `N`
   has no `N`-dependence. A relation there is a discrete-log relation in the
   auxiliary group. Turning it into a square congruence modulo `N` requires a
   map `(ATT-T)`; none is known. Without that map, the auxiliary group's cost
   is **not** a cost for factoring `N`.

> **Lemma 1 (attached group size) [elementary/accounting].**
> Let `G` be a group scheme over `Z/N` with non-trivial reduction at every
> `p|N`, and let `p` be the smallest prime factor of `N` in the worst case,
> `p ≈ √N`. If `dim G(F_p) ≥ 1`, then
> \[
>   \log|G(F_p)|\ge \log p+O(1)=\tfrac12\log N+O(1)=\tfrac12 D^2H+O(1).
> \]
> A smooth-order cost (1.1), or any cost at least `L[1/2]` in `|G(F_p)|`
> (including the generic `exp(m/2)` discrete-log cost, which is larger), is
> therefore
> \[
>   \exp\bigl(\Theta(D^{3/2})\sqrt{\log D\,\log\log N}\bigr)
>   =\exp(\omega(H)),
> \]
> which has **no finite coefficient** in `L_N[1/3,c]`. To obtain a finite
> `L[1/3]` coefficient the attached group must have `log|G(F_p)|=O(H)`, which
> for `dim ≥ 1` and `p≈√N` would require `dim = O(H/\log N)=O(D^{-2})\to0`,
> impossible for a non-trivial torus.

The lemma is an **accounting** statement, not an unconditional lower bound for
factoring. It says: *this family of attachments cannot be `L[1/3]`*, because
the group it exposes to the attacker is exponentially larger than `H`. The
escape is a norm-based source (NFS), where the elements, not the group, are
small.

**Why `p ≈ √N` is the relevant case.** A general-`N` per-input bound is the
maximum over inputs. If `N` has a small prime factor `p ≤ exp(o(H))`, then
trial division already factors `N` in `exp(o(H))` time, coefficient `0`, and
the torus attack is also cheap. The maximum is attained at balanced `N`, where
the smallest prime factor is `≈√N`. Thus the worst-case constant is the
`p ≈ √N` value, not the small-`p` value. This is the same worst-case convention
as `higher-genus-source.md` §4.5.

---

## 2. Algebraic tori: structure, split and non-split rank

### 2.1 Group size

Let `T` be an algebraic torus over `Q` of dimension `d`, with character
lattice `X^*(T)` of rank `d`. Let `r_s` be its **split rank** (the dimension of
the maximal `Q`-split subtorus, i.e. the rank of the `Gal(\bar Q/Q)`-invariant
part of `X^*(T)`), and write

\[
  T \cong \mathbb G_m^{r_s}\times T_{\rm ns},
\]

where `T_{\rm ns}` has no `Q`-split factor. The **non-split rank** is
`d−r_s` in the crude sense; the finer invariant is the decomposition of
`T_{\rm ns}` into simple tori `T_j` of dimensions `d_j`:

\[
  T \cong \mathbb G_m^{r_s}\times\prod_j T_j,
  \qquad d=r_s+\sum_j d_j. \tag{2.1}
\]

For a prime `p` of good reduction, `T(F_p)` is a finite abelian group. If `T`
splits over an extension of degree `e` and the Frobenius acts on the character
lattice with residue degrees `f_i` and multiplicities `m_i`, then

\[
  |T(F_p)|=\prod_i(p^{f_i}-1)^{m_i}
  =p^{\,d+o(1)}. \tag{2.2}
\]

(The individual factors are quotients/norm-one pieces of the
`\mathbb F_{p^{f_i}}^\times`; only the order formula is needed below.)

The split rank `r_s` is the number of `f_i=1` factors. The **size** is
`p^{d+o(1)}` regardless of the split/non-split split; only the factorization
of the order changes.

### 2.2 Standard examples

| Torus `T` | `d` | `r_s` | `|T(F_p)|` | Characteristic order |
|---|---:|---:|---|---|
| `G_m` | 1 | 1 | `p−1` | `p−1` (`p−1` method) |
| norm-one quadratic `R^1_{\mathbb Q(\sqrt a)/\mathbb Q}\mathbb G_m` | 1 | 0 | `p+1` (non-split) or `p−1` (split) | `p−χ(p)` (`p+1` method) |
| `G_m^r` | `r` | `r` | `(p−1)^r` | `p−1` (exponent) |
| norm-one cubic | 2 | 0 | `p²+p+1` (inert) | `Φ_3(p)` |
| norm-one degree-`d` field | `d−1` | 0 | `Φ_d(p)` | `p^{d−1}+…+1` |
| cyclotomic norm-one `Q(ζ_m)` | `φ(m)` | 0 | `Φ_m(p)` | `Φ_m(p)` |
| product of `r` distinct quadratic tori | `r` | 0 | `∏(p−χ_i(p))` | `∏(p−χ_i(p))` |

The split rank is `r_s=1` for `G_m`, `0` for a norm-one torus, and `r_s` for
`G_m^r`. The **total dimension** `d` is the size exponent; the **simple-factor
dimensions** `d_j` are what the smoothness constant depends on (below).

### 2.3 Arithmetic cost

A group operation in `T(Z/N)` or `T(F_p)` costs `poly(d,\log N)` bit
operations:

- `G_m^r`: `r` modular multiplications, `O(d\log N)` bit operations.
- norm-one torus of a degree-`d` field: polynomial arithmetic modulo `N` in
  degree `d`, `O(M(d)\log N)` or `O(d²\log N)` bit operations.
- general explicit torus: `poly(d,\log N)`.

Since `d = exp(o(H))` in every construction relevant here, the per-operation
arithmetic is `exp(o(H))` and has coefficient `0`. A hypothetical
`exp(Θ(d²))` overhead would exceed `H` only if `d = Θ(√H)`, which is not the
regime of the `L[1/3]` sources; the torus routes below never reach `L[1/3]` in
any case.

---

## 3. The order-smoothness attack on an attached torus

### 3.1 Algorithm

Let `T` be defined over `Z` with good reduction at all `p|N` (bad primes are
removed by finitely many trial divisions). Given `N`:

1. Choose a smoothness bound `y` and set `E = \operatorname{lcm}(1,\dots,y)`
   (or `E = ∏_{\ell≤y}\ell^{⌊\log y/\log\ell⌋}`).
2. Pick `t ∈ T(Z/N)` (random, or a fixed generator).
3. Compute `t^E` by square-and-multiply: `O(log E)=O(y)` group operations.
4. If `t^E = 1` modulo one prime factor `p|N` but not the other, a coordinate
   gcd splits `N`. (For `G_m`, test `gcd(N,t^E−1)`; for a torus, test the
   coordinates of `t^E−1` in an integral model.)

Success requires that `|T(F_p)|` is `y`-smooth for exactly one `p|N`. For a
random pair of prime factors, the probability is `≈2ρ(u)(1−ρ(u))`, with

\[
  u=\frac{\log|T(F_p)|}{\log y}=\frac{d\log p+O(1)}{\log y}. \tag{3.1}
\]

The cost is `y·ρ(u)^{-1}·poly(d,\log N)`.

### 3.2 The constant

Use the standard smooth-order optimization. Put `m=d\log p` and
`\log y=β\sqrt{m\log m}`. Then

\[
  u=\frac{m}{\log y}=\frac1β\sqrt{\frac{m}{\log m}},
  \qquad
  u\log u=\frac1{2β}\sqrt{m\log m},
\]

so

\[
  \log C=\log y+u\log u
  =\Bigl(β+\frac1{2β}\Bigr)\sqrt{m\log m}
  \ge \sqrt2\,\sqrt{m\log m},
\]

with equality at `β=1/√2`. Hence

\[
  \boxed{\;C=L_p[1/2,\sqrt{2d}\,]\;}
  \tag{3.2}
\]

**[heuristic]** (Dickman with uniformity; the same shape as `p−1`/ECM).
At `p=N^{1/2}`, `\log p=\tfrac12\log N`, `\sqrt{\log p\log\log p}
=(1/\sqrt2)\sqrt{\log N\log\log N}`, so

\[
  \boxed{\;C=L_N[1/2,\sqrt d\,]\;}
  \tag{3.3}
\]

**[accounting]** given (3.2) and the worst-case `p≈√N`.

For `d=1` this is `L_N[1/2,1]`, exactly the Lenstra–Pomerance constant. For
`d=2` it is `L_N[1/2,√2]`, for `d=3` `L_N[1/2,√3]`, and so on: **larger
tori are worse, not better.**

### 3.3 Split versus non-split rank: the precise role

The formula (3.2) uses `d` as the size exponent of a **simple** factor. The
correct general statement is subtler and is worth recording, because it is the
one place where split rank matters.

- **Repeated identical factors are free in the constant.** For `G_m^r`, the
  group is `(F_p^\times)^r` and its **exponent** is `p−1`, not `(p−1)^r`. The
  condition `t^E=1` for all coordinates is `E` divisible by `p−1`; the
  probability is `ρ(u)` with `u=\log p/\log y`, not `ρ(u)^r`. The cost is
  multiplied by `r` (the arithmetic), but `r=exp(o(H))`, so the constant is
  still `√2` in `L_p`, i.e. `1` in `L_N`. The split rank `r_s` is therefore
  **free** in the leading constant.
- **A product of distinct simple factors costs the sum of their dimensions.**
  For `T=\prod_j T_j` with independent orders `|T_j(F_p)|≈p^{d_j}`, killing
  the whole group requires each order to be `y`-smooth; the probability is
  `∏_jρ(u_j)`, and the loss is `∑_j u_j\log u_j`. If all `u_j` are
  comparable, this is the same as a single simple factor of dimension
  `d_{\rm eff}=\sum_j d_j`, giving `L_p[1/2,\sqrt{2d_{\rm eff}}]`. A product of
  `r` distinct quadratic tori has `d_{\rm eff}=r`, so its constant is
  `√(2r)`, not `√2`.
- **A simple torus of dimension `d`** has `d_{\rm eff}=d` and constant
  `√(2d)`.

Thus the **best** torus (a single 1-dimensional simple factor, or repeated
copies of one) gives `√2` in `L_p`, and every other torus is no better. This
is enough for the no-go: even the best case is `L_N[1/2,1]`, which is not
`L[1/3]`.

| `T` | `d_{\rm eff}` | `L_p` constant | `L_N` constant (`p≈√N`) |
|---|---:|---:|---:|
| `G_m`, norm-one quadratic, `G_m^r` | 1 | `√2=1.414214` | **1.000000** |
| norm-one cubic | 2 | `2.000000` | `√2=1.414214` |
| norm-one degree-`d` | `d−1` | `√(2(d−1))` | `√(d−1)` |
| cyclotomic `Q(ζ_m)` | `φ(m)` | `√(2φ(m))` | `√(φ(m))` |
| product of `r` distinct quadratics | `r` | `√(2r)` | `√r` |

### 3.4 Why no attached torus reaches `L[1/3]`

The smallest non-trivial torus has `|T(F_p)|≈p`. In the worst case
`p≈√N=exp(\tfrac12D²H)`, so

\[
  \log|T(F_p)|=\tfrac12D²H+O(1)=\omega(H).
\]

The smooth-order cost is `exp(Θ(√{D²H·\log(D²H)}))=exp(Θ(D^{3/2}√{\log D\,\log\log N}))`,
which is `exp(ω(H))`, not `exp(O(H))`. Equivalently, in `L_N[1/3,c]` units the
coefficient is **infinite**; there is no finite `c` at all, let alone `c<1.90`.

To get a finite `L[1/3]` coefficient, the attached group would need
`\log|G(F_p)|=O(H)`. For a torus, `\log|G(F_p)|=d\log p+O(1)`. With
`\log p=\tfrac12D²H`, this requires `d=O(D^{-2})\to0`, which is impossible for
`d≥1`. This is a **structural** obstruction, not a missing smoothness theorem:
no amount of better smoothness analysis can make `p` smaller than `√N` in the
worst case.

**Torsion subgroups do not help.** One might try to use only the `\ell`-torsion
`T[\ell](Z/N)`, which has small order `\ell^{O(d)}` and is easy to compute.
But `T[\ell](F_p)` has the **same** order at both prime factors `p,q` (for
good reduction), so an exponent killing it modulo `p` also kills it modulo
`q`; no split. The separation comes from the difference between the full
group orders `|T(F_p)|` and `|T(F_q)|`, not from a proper subgroup.

**Status.** (3.2)–(3.3) are **[heuristic]** for the smoothness step and
**[accounting]** for the conversion to `N`. The no-go (3.4) is a structural
accounting statement, not an unconditional lower bound for factoring. The
`p−1`/`p+1`/ECM upper bounds are heuristic (ECM's correctness is proved, its
time bound is heuristic); HECM's `L_p[1/2,2]` is proved by
Lenstra–Pila–Pomerance.

---

## 4. The unit group of `Z[1/S]`

### 4.1 Structure

Let `S` be a finite set of primes and `R=Z[1/S]`. Its unit group is

\[
  R^\times=U_S=\{±1\}\times\prod_{p∈S}p^{\mathbb Z}
  \cong\{±1\}\times\mathbb Z^{|S|}. \tag{4.1}
\]

The rank is `|S|`. Reduction modulo `N` gives a subgroup

\[
  \pi_N(U_S)\subseteq(\mathbb Z/N\mathbb Z)^\times,
  \qquad |\pi_N(U_S)|\le\varphi(N)\le N. \tag{4.2}
\]

The group `U_S` is infinite, but the **finite object exposed to the attacker**
is its image modulo `N`, of size at most `N`. This is the first place the
`L[1/2]` obstruction appears: `\log N=D²H`, not `H`.

### 4.2 Three S-unit attacks and their costs

**(a) Smooth order of the image.** The group `\pi_N(U_S)` has size at most `N`,
so the smooth-order ledger (1.1) with `m=\log N` gives `L_N[1/2,√2]`. The
`p−1` method is the special case that uses the smaller factor group
`(\mathbb Z/p)^\times` of order `p≤√N`; its worst-case constant is
`L_N[1/2,1]`. The generalization to several generators is a product of tori
`G_m^{|S|}`, which by §3.3 has the same `L_p` constant `√2` when the factors
are repeated (cost multiplied by `|S|`). If `|S|=exp(o(H))`, the extra `|S|`
is `exp(o(H))`. Either view is `L[1/2]`; the best is `1`. **[heuristic]**

**(b) Birthday collision.** Find `u,v∈U_S` with `u≡v (mod N)`, `u≠v`. The
group has size at most `N`, so the birthday cost is `√N`. But

\[
  \sqrt N=\exp(\tfrac12\log N)=\exp(\tfrac12D²H)=L_N[1,\tfrac12],
\]

which is `exp(Θ(D²H))=exp(ω(H))` in the `L[1/3]` scale; it has no finite
`L[1/3]` coefficient. A collision gives a multiple of `N`, not a factor; to
get a factor one needs a square-root collision `u²≡v²` with `u≢±v`, which is
the same `√N` birthday cost. **[elementary/accounting]**

**(c) Dependency / linear algebra.** Collect `|S|+1` relations
`∏_{p∈S}p^{e_{ip}}\equiv x_i^2 (mod N)` (Dixon/QS). The relation matrix has
`|S|` columns; a kernel vector with even exponents gives `x²≡y²`. This is
exactly the quadratic-sieve ledger:

\[
  \text{factor base }B,\quad |S|=B^{1+o(1)},\quad
  u=\frac{\log N}{\log B},\quad
  \text{trials}=\frac{B}{ρ(u)},\quad
  \text{cost}=\frac{B}{ρ(u)}\,\operatorname{poly}(\log N). \tag{4.3}
\]

At the QS optimum `B=L_N[1/2,\tfrac12]` one has `ρ(u)≈1/B`, so the trials are
`≈B²=L_N[1/2,1]`; the `poly` is `exp(o(H))`. This is **[heuristic]** for QS;
Dixon's random-squares variant is `L_N[1/2,2√2]` **[proved, expected]**. The
group size is `N`, so the smoothness cutoff is on the `n=\log N` scale, not
the `DH` scale.

**(d) S-unit equation `x+y=1`.** The equation

\[
  x+y=1,\qquad x,y∈U_S \tag{4.4}
\]

has finitely many solutions (Siegel; effectively by Baker's theory), and the
number of solutions is at most `\exp(O(|S|))` (Evertse-type bounds). For
`|S|=B/\log B` with `B=\exp(βH)`, this is `\exp(\exp(βH))` — doubly
exponential in `H`. The known algorithms for S-unit equations are polynomial
in the height but exponential in the rank `|S|`, so their cost is at least
`\exp(Θ(|S|))=\exp(\exp(Θ(H)))`. This is far worse than any `L[1/2]` method,
let alone `L[1/3]`. **[elementary/heuristic for the algorithm cost]**

An S-unit equation gives a **multiplicative relation**, not a square
congruence. To convert it into a factor one still needs even exponents and a
dependency; the equation alone does not factor `N`.

### 4.3 Why the unit group of `Z[1/S]` cannot reach `L[1/3]`

The exposed group has size `≤N`, so the smoothness parameter is
`u=n/\log B` with `n=\log N=D²H`. The optimal `B` is `L_N[1/2,·]`, and the
cost is `L_N[1/2,c]` with `c≥1`. An `L[1/3]` cost would require the smooth
values to be of size `\exp(DH)` rather than `N`; the rational S-unit group has
no norm reduction that shrinks `x² mod N` below `N`. This is the same
"load-bearing point" as `r44-class-group-transport.md` §2: a unit/class group
organizes relations, but it does not lower the smoothness cost of the
elements that represent them.

| Attack on `Z[1/S]` | Exposed object | Cost | `L[1/3]` coefficient |
|---|---|---|---:|
| smooth order of `π_N(U_S)` | group of size `≤N` | `L_N[1/2,√2]` | infinite |
| birthday collision | group of size `≤N` | `√N=L_N[1,1/2]` | infinite |
| QS/Dixon dependency | `|S|` columns, values `~N` | `L_N[1/2,1]` (heur.), `L_N[1/2,2√2]` (proved) | infinite |
| S-unit equation `x+y=1` | rank `|S|=\exp(βH)` | `\exp(\exp(βH))` | infinite |

---

## 5. S-unit attacks: what they are and what they are not

An **S-unit attack** on `N` is any attempt to factor `N` by finding a
non-trivial relation among the S-units of a ring or field, reduced modulo `N`.
The three concrete variants are:

1. **Collision attack:** find `u,v∈U_S` with `u≡v (mod N)`, `u≠v`. Cost `√N`
   (§4.2b). Gives a multiple of `N`, not a factor.
2. **Dependency attack:** find `|S|+1` smooth values `x_i` with
   `x_i²≡∏ p^{e_{ip}}`, and a kernel vector. Cost `L_N[1/2,1]` (QS) or
   `L_N[1/2,2√2]` (Dixon). This is the rational-smooth relation source.
3. **Equation attack:** solve `x+y=1` in S-units, possibly with a congruence
   condition modulo `N`. Cost `\exp(\exp(βH))` without the congruence; the
   congruence version is an open problem and has no known algorithm below the
   sieve.

For the **number field** `K` of the NFS, the S-unit group `K_S^*` is different:
it is infinite of rank `r=r_1+r_2−1+|S|`, and the NFS relation is
`a−bα∈K_S^*` together with `a−bm` smooth. That route is treated in §6. It is
the only S-unit route that reaches `L[1/3]`, and it is exactly NFS.

**The exact missing theorem for a sub-`1.90` S-unit attack.** The classical
S-unit equation has no congruence/height condition. To use it as a relation
source one needs:

> **(SUS-congruence) [open].** For every `N`, every target residue class
> modulo `N`, and every level of the relation schedule, there is a solution
> `x+y=1` with `x,y∈U_S`, `x,y` of height at most `\exp(yH)`, satisfying the
> prescribed congruence modulo `N`, and constructible in
> `\exp((c+o(1))H)` time with `c<1.90`. The number of such solutions must be
> at least the number of independent relations needed for the linear algebra.

No such theorem is known. The unconditional S-unit equation theory gives
finiteness and an `\exp(O(|S|))` solution count, not a congruence/height
supply. Even the unconstrained equation is doubly exponential in `H` for the
factor-base size `|S|=\exp(βH)`.

---

## 6. The S-unit group of a number field and the NFS

### 6.1 Relation and attachment

Let `K=\mathbb Q(α)` have degree `d`, and let `f∈\mathbb Z[x]` be the minimal
polynomial of `α` with `f(m)≡0 (mod N)`. Let `S` be the **finite** set of
prime ideals of `K` above the rational factor-base primes; the archimedean
places are already accounted for by `r_1+r_2−1`. The S-unit group is

\[
  K_S^*\cong\mu(K)\times\mathbb Z^{r},
  \qquad r=r_1+r_2-1+|S|. \tag{6.1}
\]

A relation is a pair `(a,b)` with

\[
  a-bα∈K_S^*,\qquad a-bm∈\mathbb Z_{(S)}. \tag{6.2}
\]

The **attachment is present**: reducing `α↦m` gives `a−bα↦a−bm`, and a
product of relations whose exponent vector has even valuations **and** trivial
class-group/unit character is a square in `K`, hence a square modulo `N`. A
dependency yields `x²≡y² (mod N)` and a factor. This is the NFS square-lift;
no `(ATT)` is missing here.

### 6.2 Norm and constant

The algebraic norm is

\[
  |N_{K/\mathbb Q}(a-bα)|=|F(a,b)|
  \asymp N^{1/d}\cdot E^{d}, \tag{6.3}
\]

where `E` is the box size and `F` is the homogenized polynomial. With
`d=δD`, the norm is on the `DH` scale, the factor base is `L[1/3]`, and the
two-sided ledger gives

\[
  c_{\rm GNFS}=(64/9)^{1/3}=1.922999,\qquad
  c_{\rm MNFS}=((92+26\sqrt{13})/27)^{1/3}=1.901884. \tag{6.4}
\]

Both are **[heuristic]** (standard NFS smoothness/rank/fan assumptions).

**The unit group does not lower the constant.** The rank `r` of `K_S^*`
determines the number of columns/relations in the linear algebra (the matrix
size is `|S|`, and the unit/torsion columns handle the square-lift), but it
does **not** change the smoothness probability of `F(a,b)`. The cost is set by
the **norm size** (6.3), not by the group size. This is exactly the point of
`higher-genus-source.md` §2 and `r44-class-group-transport.md` §2, now for
S-units: a class/unit group organizes relations; it does not make the
represented elements smaller.

The unit rank `r` also enters the **S-unit equation** `x+y=1`: the number of
solutions is `\exp(O(r))`, and the rank is `r≈|S|`. Solving the equation is
therefore at least `\exp(Θ(|S|))`, far above the sieve. The NFS does not solve
the S-unit equation; it **sieves** for the membership (6.2), which is why it
is competitive.

### 6.3 What would lower the constant

The only way to lower (6.4) within this route is a **norm-windowed
short-product / smooth S-unit supply theorem**:

> **(SPR-K) [open].** For every `N`, every level `y` in the descent schedule,
> and every target class/coset `c` in the relation lattice, there is an
> S-unit `u=∏_{i=1}^{L}\mathfrak p_i^{e_i}` with `N(\mathfrak p_i)≤\exp(βH)`,
> `L≤y/β`, whose norm lies in the prescribed window
> `[\exp(yH),\exp(g(y)H)]`, whose rational value `a−bm` is smooth, which is
> constructible in `\exp((c+o(1))H)` time with `c<1.90`, and whose relation
> rows have full rank and a non-trivial square-lift.

This is the S-unit analogue of `(SPR)` in `r44-class-group-transport.md` and
`(SPR-g)` in `higher-genus-source.md`. It is not known. The standard NFS
supply is the **heuristic** that makes (6.4) work; no theorem supplies it.
A stronger, nested version `(SPR-K+)` is needed for the whole parent/child
chain of the terminal descent.

Equivalently, one could try to make the **height** smaller than the generic
base-`m` height, i.e. an SNFS-height polynomial for general `N`. That is a
density-zero property by the counting theorem in
`norm-reduction-auxiliary.md` §3.3: the SNFS height is special-form, not a
general construction. So `(SPR-K)` cannot be replaced by "find a short
polynomial" for general `N`.

---

## 7. Auxiliary tori: the sub-`1.90` constants and the missing map

### 7.1 Discrete logarithms in a torus over a finite field

Let `T/F_q` be a torus of dimension `d`, and let `Q=|T(F_q)|=q^{d+o(1)}`. The
discrete logarithm in `T(F_q)` embeds in the discrete logarithm in
`F_{q^d}^\times` (via the character lattice), so:

- **NFS/FFS in `F_{Q}`:** `L_Q[1/3,c]` with `c=(64/9)^{1/3}=1.9230` for the
  general (large-`q`) NFS, or `c=(32/9)^{1/3}=1.5263` for the function-field
  sieve with small `q` **[heuristic]**.
- **Fixed small dimension:** for `d` fixed and `q` large, the best known
  index calculus is `L_Q[1/3,c]` as above; for `d=1`, the DLP in `F_q^\times`
  is `L_q[1/3,1.9230]` (NFS) or `L_q[1/3,1.5263]` (FFS, small `q`).

If `Q=N^δ`, then

\[
  L_Q[1/3,c]=L_N[1/3,c\,\delta^{1/3}]. \tag{7.1}
\]

For `c=1.9230`, this is below `1.90` iff

\[
  \delta<\Bigl(\frac{1.90}{1.9230}\Bigr)^3=0.96455. \tag{7.2}
\]

For `c=1.5263` (FFS), it is below `1.90` for every `δ≤1` (the threshold is
`1.929`). If `Q=\exp(ηH)` (an exponentially smaller auxiliary group), then
`L_Q[1/3,c]=\exp(o(H))`, coefficient `0`.

### 7.2 The map is missing

These are genuine sub-`1.90` constants for the **discrete logarithm in the
auxiliary torus**, but the torus is over `F_q` and has no `N`-dependence.
Nothing in the index calculus maps a relation in `T(F_q)` to a square
congruence modulo `N`. The exact missing statement is:

> **(ATT-T) [open].** A polynomial-time map from the relation lattice of the
> auxiliary torus `T(F_q)` (or a quotient of it) to the NFS square congruence
> modulo `N`, such that a non-trivial dependency in `T(F_q)` yields a
> non-trivial factor of `N` with non-negligible probability.

Without `(ATT-T)`, the cost (7.1) is a cost for a **different problem**. It
must not be attached to `N` as a factoring coefficient. This is the same rule
as `higher-genus-source.md` §4.5: "do not attach an auxiliary group cost to
`N` without a map."

### 7.3 Attached versus auxiliary: the incompatibility

If the torus is attached by reduction modulo `p|N`, then `q=p`. The
`L[1/3]` DLP regime for `F_{q^d}` needs a small base field `q` and a large
degree `d` (the FFS/EGT-style regime); attachment needs a large `p` and hence
a small dimension if the group is to have size `N^δ`. The two requirements are
incompatible, exactly as in `higher-genus-source.md` Lemma 4.5 (which is
stated for curves; the torus case is the same size argument). Concretely:

- `q=p≈√N`, `d=1`: group size `p≈√N`, DLP cost `L_p[1/3,1.923]`, which in
  `N` units is `L_N[1/3,1.923·(1/2)^{1/3}]=L_N[1/3,1.526]` — but this is a
  DLP in `F_p`, and solving it does not factor `N`.
- `q=p`, `d` growing so that `q^d=N^δ`: `d=δ\log N/\log p=O(1)` for
  `p≈√N`, so the `L[1/3]` growing-dimension regime is not available.
- `q` small, `d` large (the `L[1/3]` regime): `Q=q^d` has no relation to `N`;
  `(ATT-T)` is missing.

This is the torus version of the EGT/attachment incompatibility. It is a
worst-case statement: inputs with a small prime factor may be cheap, but trial
division already handles them at coefficient `0`; the maximum is at balanced
`N`, where the attached torus is too large for `L[1/3]`.

---

## 8. Comparison table and verdict

### 8.1 Constants

All entries are in `L_N[1/3,c]` units unless the row says otherwise. "No finite
`c`" means the cost is `\exp(\omega(H))`, i.e. not `L[1/3]` at all.

| Source | Group size | Arithmetic | Relation/smoothness | Coefficient | Status |
|---|---|---|---|---|---|
| `G_m` (`p−1`) | `p` | `poly(log N)` | smooth `p−1` | `L_p[1/2,√2]`; `L_N[1/2,1]` | heuristic |
| norm-one quadratic (`p+1`) | `p` | `poly(log N)` | smooth `p+1` | `L_p[1/2,√2]`; `L_N[1/2,1]` | heuristic |
| `G_m^r` (split rank `r`) | `(p−1)^r`, exponent `p−1` | `poly(r,log N)` | smooth `p−1` | `L_p[1/2,√2]`; `L_N[1/2,1]` (cost `×r`) | heuristic |
| simple torus, dim `d` | `p^d` | `poly(d,log N)` | smooth order | `L_p[1/2,√(2d)]`; `L_N[1/2,√d]` | heuristic |
| cyclotomic norm-one `Q(ζ_m)` | `Φ_m(p)≈p^{φ(m)}` | `poly(φ(m),log N)` | smooth `Φ_m(p)` | `L_N[1/2,√(φ(m))]` | heuristic |
| `Z[1/S]` smooth order | `≤N` | `poly(log N)` | smooth order | `L_N[1/2,√2]` | heuristic |
| `Z[1/S]` birthday | `≤N` | `poly(log N)` | collision | `√N=L_N[1,1/2]` | elementary |
| `Z[1/S]` QS | `|S|` columns | sieve | smooth `x² mod N` | `L_N[1/2,1]` | heuristic |
| Dixon | `|S|` columns | trial division | smooth `x² mod N` | `L_N[1/2,2√2]` | proved (expected) |
| S-unit equation `x+y=1` | rank `|S|=\exp(βH)` | `\exp(Θ(|S|))` | algebraic | no finite `c` (`\exp(\exp(βH))`) | no finite `c` |
| NFS `K_S^*` | norm `N^{1/d}`, rank `r` | `poly(d,log N)` | `F(a,b)` smooth | **`1.922999`** | heuristic |
| MNFS fan | norm `N^{1/d}` | `poly` | fan OR | **`1.901884`** | heuristic |
| auxiliary torus, `Q=N^δ` | `N^δ` | `poly` | DLP in `T(F_q)` | `c_{DL}δ^{1/3}` | heuristic, **unattached** |
| auxiliary torus, `Q=\exp(ηH)` | `\exp(ηH)` | `poly` | DLP in `T(F_q)` | `0` (`\exp(o(H))`) | heuristic, **unattached** |

### 8.2 Verdict

1. **Attached tori give `L[1/2]`, not `L[1/3]`.** The best case is
   `L_N[1/2,1]` (`G_m`, `p+1`, repeated split factors); a simple torus of
   dimension `d` gives `L_N[1/2,√d]`, worse. No attached torus produces a
   finite `L_N[1/3,c]` coefficient, let alone `c<1.90`, because its `F_p`-group
   has size `≥p` and `p≈√N` in the worst case (Lemma 1).
2. **The unit group of `Z[1/S]` gives `L[1/2]`.** The exposed image has size
   `≤N`; smooth order is `L_N[1/2,√2]`, QS is `L_N[1/2,1]`, Dixon is
   `L_N[1/2,2√2]`; birthday is `√N=L_N[1,1/2]`; the S-unit equation is doubly
   exponential in the rank. No `L[1/3]`.
3. **The S-unit group of the NFS field is the only attached `L[1/3]` route.**
   It is exactly NFS: `1.922999` (GNFS) / `1.901884` (MNFS), both above
   `1.90`. The unit group organizes the relations but does not lower the
   norm/smoothness cost. To go below `1.90` one needs `(SPR-K)`/`(SPR-K+)`,
   which are open.
4. **Sub-`1.90` constants exist only for unattached auxiliary tori.** The
   FFS-style DLP in an auxiliary torus with `Q=N^δ`, `δ<0.96455` (NFS
   constant) or any `δ≤1` (FFS constant `1.5263`), is below `1.90`, and
   `Q=\exp(ηH)` gives coefficient `0`. These are discrete-log constants, not
   factoring constants, until `(ATT-T)` is proved. No such map is known.
5. **No general-`N` per-input `c<1.90` comes from tori, unit groups or S-unit
   equations.** The group size forces `L[1/2]` or worse for every attached
   group-based variant. The best attached constant among these variants is
   `L[1/2,1]` (the same scale as LP), which is not comparable to `L[1/3,c]`
   and is asymptotically far larger; the `L[1/3]` sources remain GNFS/MNFS.

### 8.3 Cross-`α` warning

`L[1/2,1]` is not a small constant in the `L[1/3]` table. At `N=2^{1024}`,
`n=709.78`, `H=31.27`:

\[
  \log_{10}L[1/2,1]=29.65,\quad
  \log_{10}L[1/2,\sqrt2]=41.93,\quad
  \log_{10}L[1/3,1.922999]=26.12.
\]

So even the *smallest* attached torus constant, `1` in the `L[1/2]` scale, is
about `10^{3.5}` times worse than GNFS at 1024 bits, and the gap grows as
`n^{1/6}/(\log n)^{1/6}` in the exponent. A row "`1 < 1.90`" in different `α`
is meaningless.

---

## 9. Status ledger

| Step | Status | Where |
|---|---|---|
| `|T(F_p)|=p^{d+o(1)}`, split rank = number of `p−1` factors | [proved] (torus/Frobenius) | §2 |
| Group arithmetic `poly(d,log N)` | [proved] for explicit tori | §2.3 |
| `L_p[1/2,√(2d)]` smooth-order optimization | [heuristic] (Dickman) | §3.2 |
| `L_N[1/2,√d]` at `p≈√N` | [accounting] | §3.3 |
| Repeated/split factors free in the constant | [elementary] + [heuristic] | §3.3 |
| Lemma 1 (attached group size) | [elementary/accounting] | §1 |
| No attached torus reaches `L[1/3]` | **structural accounting**, not a factoring lower bound | §3.4, §8 |
| `Z[1/S]` rank `|S|`, image size `≤N` | [proved] | §4.1 |
| QS `L_N[1/2,1]` | [heuristic] | §4.2 |
| Dixon `L_N[1/2,2√2]` | [proved, expected] | §4.2 |
| S-unit equation solution count `\exp(O(|S|))` | [proved] (Evertse-type) | §4.2 |
| S-unit equation algorithmic cost `\exp(Θ(|S|))` | [heuristic/standard] | §4.2 |
| `(SUS-congruence)` | [open] | §5 |
| NFS `K_S^*` attachment `α↦m` | [proved] | §6.1 |
| GNFS/MNFS constants | [heuristic] | §6.2 |
| `(SPR-K)`, `(SPR-K+)` | [open] | §6.3 |
| Auxiliary-torus DLP constants | [heuristic] (NFS/FFS) | §7.1 |
| `(ATT-T)` | [open] | §7.2 |
| Any attached `L[1/3,c<1.90]` from these sources | **no known theorem or heuristic** | §8 |

**Which assumption is essential.** The `L[1/2]` scaling for attached tori is
the inequality `|T(F_p)|≥p` together with `p≈√N`; it is not a smoothness
heuristic. The smoothness heuristic (Dickman) affects whether the
`L[1/2,√d]` upper bound is attained, not whether the group is too large. The
`L[1/3]` NFS route uses the **norm** `N^{1/d}`, not a group of size `N^{1/d}`;
this is why it escapes the group-size obstruction. Any attempt to use a group
of size `exp(O(H))` attached to `N` must explain how the group is smaller than
`p`, which is impossible for a reduction-mod-`p` attachment.

**What would change the answer.** One of:

- a proof of `(ATT-T)` mapping an auxiliary torus relation lattice to a square
  congruence modulo `N`, with `Q=N^δ`, `δ<0.96455` (or an FFS auxiliary torus
  with any `δ≤1`);
- a proof of `(SPR-K)` or `(SUS-congruence)` giving a smooth S-unit/relation
  supply at height below the GNFS norm for general `N`;
- a new attachment of a group of size `exp(O(H))` to `N` that is not the
  reduction-mod-`p` map.

Absent one of these, tori, unit groups and S-unit equations do not give a
general-`N` per-input constant below `1.90`, and the group size forces
`L[1/2]` or worse for every attached variant.

---

## 10. Reproduction

The following Python 3 script checks the constants and conversions. It touches
no repository file.

```python
import math

c_g = (64/9)**(1/3)                 # 1.922999427
c_m = ((92+26*math.sqrt(13))/27)**(1/3)  # 1.901883612
c_ffs = (32/9)**(1/3)               # 1.526285657
print("GNFS %.12f  MNFS %.12f  FFS %.12f" % (c_g, c_m, c_ffs))

# torus: L_p[1/2, sqrt(2d)] -> L_N[1/2, sqrt(d)] at p = N^(1/2)
for d in [1, 2, 3, 4, 5, 10]:
    print("simple torus d=%2d: L_p c=%.6f -> L_N c=%.6f"
          % (d, math.sqrt(2*d), math.sqrt(d)))

# split G_m^r: constant sqrt(2) in L_p, 1 in L_N (cost multiplied by r)
print("split G_m^r: L_p c=%.6f -> L_N c=%.6f" % (math.sqrt(2), 1.0))

# auxiliary conversion L_Q[1/3,c] = L_N[1/3, c*delta^(1/3)]
for c in [c_g, c_m, c_ffs, (128/9)**(1/3)]:
    print("c=%.6f delta_threshold(1.90)=%.6f"
          % (c, (1.90/c)**3))
for delta in [0.25, 0.5, 0.9, 0.94281, 0.96455, 1.0]:
    print("delta=%.5f  c_g*delta^(1/3)=%.6f  c_ffs*delta^(1/3)=%.6f"
          % (delta, c_g*delta**(1/3), c_ffs*delta**(1/3)))

# cross-alpha at 1024 bits
n = 1024*math.log(2)
H = n**(1/3)*math.log(n)**(2/3)
print("n=%.4f H=%.4f" % (n, H))
for a, c in [(1/2,1), (1/2,math.sqrt(2)), (1/2,math.sqrt(3)),
             (1/3,c_g), (1/3,c_m)]:
    print("L[%s,%.6f] log10=%.4f"
          % (a, c, c*n**a*math.log(n)**(1-a)/math.log(10)))

# group size: sqrt(N) = exp((1/2) log N) = exp(Theta(D^2 H))
print("sqrt(N)=exp(n/2)=exp(%.3f H)" % (n/2/H))
```

The checks reproduce `1.922999427`, `1.901883612`, `1.526285657`, the table
`√d = 1, 1.414214, 1.732051, …`, the threshold `δ<0.96455` for the GNFS
constant, and `√N=exp(11.35 H)` at 1024 bits.

---

## 11. References

- H. W. Lenstra, Jr., *Factoring integers with elliptic curves*, Ann. of
  Math. **126** (1987), 649–673. ECM and `L_p[1/2,√2]`.
- H. W. Lenstra, Jr., J. Pila and C. Pomerance, *A hyperelliptic smoothness
  test I*, 1993. HECM `L_p[1/2,2]`.
- H. W. Lenstra, Jr. and C. Pomerance, *A rigorous time bound for factoring
  integers*, J. Amer. Math. Soc. **5** (1992), 483–516. `L[1/2,1]`.
- J. D. Dixon, *Asymptotically fast factorization of integers*, Math. Comp.
  **36** (1981), 255–260. `L[1/2,2√2]`.
- C. Pomerance, *A tale of two sieves*, Notices Amer. Math. Soc. **43**
  (1996), 1473–1485. QS `L[1/2,1]`.
- J.-H. Evertse, *On equations in S-units and the Thue–Mahler equation*,
  Invent. Math. **75** (1984), 561–584. S-unit equation bounds.
- T. Ono, *Arithmetic of algebraic tori*, Ann. of Math. **74** (1961), 101–139;
  V. E. Voskresenskii, *Algebraic Groups and Their Birational Invariants*,
  AMS (1998). Split/non-split rank and `|T(F_p)|`.
- A. Enge, P. Gaudry and E. Thomé, *An `L(1/3)` discrete logarithm algorithm
  for low degree curves*, J. Cryptology **24** (2011), 24–41. The
  `L[1/3]` DLP regime and the growth/attachment incompatibility used in §7.
- D. Coppersmith, *Modifications to the number field sieve*, J. Cryptology
  **6** (1993), 169–180. MNFS `1.9019`.
- J. Lee and R. Venkatesan, *Rigorous analysis of a randomised number field
  sieve*, J. Number Theory **187** (2018), 92–159.
- `research/r44-class-group-transport.md`: `(SPR)`, `(EXP)`, `(CSP)`, the
  norm-window gap, and the coefficient-`0` transport.
- `research/higher-genus-source.md`: `(SPR-g)`, `(ATT)`, the EGT/attachment
  incompatibility, and the `L[1/3,c]` bookkeeping.
- `research/norm-reduction-auxiliary.md`: the norm ledger and the density-zero
  theorem for SNFS-height polynomials.
- `research/ffs-transfer.md` §6: the one-paragraph "tori give `L[1/2]`, not
  `L[1/3]`" summary.
- `research/terminal-dimension-barrier.md`: `H=Λ(N)` accounting and the status
  labels.
