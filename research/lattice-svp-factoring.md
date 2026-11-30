# Lattice, SVP and CVP approaches to factoring: LLL, BKZ, Schnorr, Coppersmith, and lattice sieving

Status: 30 November 2026. Literature survey and model audit. This note changes
no existing file, ledger, Lean file or Makefile, and claims no new factoring
bound. It asks a narrow question:

> Does any classical, uniform, per-input, general-`N` lattice/SVP/CVP method
> give a constant `c < 1.90` in `L_N[1/3,c]`, or a better asymptotic than the
> number field sieve?

The answer is **no**, in both readings. The note records what is proved, what
is heuristic, what is refuted, and the two exact obstructions that separate
lattice methods from the NFS regime. Labels follow the repository convention:
**[source]**, **[elementary]**, **[heuristic]**, **[proved]**, **[refuted]**,
**[open]**, **[structural]**, **[category error]**.

Companion notes: [faster-factoring-landscape.md](faster-factoring-landscape.md)
(the `1.9019` frontier), [sub-190-search.md](sub-190-search.md) (the 2020–2026
claim audit), [coppersmith-mnfs-constant.md](coppersmith-mnfs-constant.md)
(the MNFS ledger), [terminal-3d-form.md](terminal-3d-form.md) and
[terminal-3d-cost.md](terminal-3d-cost.md) (the internal 3D lattice-sieve
model), [non-nfs-paradigm-screen.md](non-nfs-paradigm-screen.md) §10.2 (the
short lattice screen), and [ffs-transfer.md](ffs-transfer.md) (the
`θ<0.92909` height-threshold calculation).

---

## 0. Executive verdict

1. **No lattice/SVP/CVP method gives a per-input general-`N` classical
   constant below `1.90`, and none gives an asymptotic better than
   `L[1/3,c]`.** The best published single-input general constant remains
   Coppersmith's multiple number field sieve,
   `c_MNFS = ((92+26√13)/27)^{1/3} = 1.9018836…` (heuristic), with GNFS at
   `(64/9)^{1/3} = 1.9229994…`. Both are **sieve** algorithms; both already use
   lattices internally. "Lattice-based" is not an alternative to NFS at the
   frontier; it is a tool inside it.

2. **The lattice toolkit contains six different objects that are routinely
   conflated** (§2): a prime-number/relation lattice (Schnorr, Adleman), a
   Coppersmith small-root lattice, a special-`q` lattice sieve inside NFS, an
   LLL/BKZ polynomial-selection lattice, a lattice/SAT hybrid for the
   linear algebra, and the internal 3D terminal box. Only the second is a
   genuine polynomial-time factoring algorithm, and only with **partial
   information** or a **small factor**. The general-`N` algorithms built from
   it cost `N^{1/4}`–`N^{1/5}`, polynomial in `N`, not `L[1/3]`.

3. **Schnorr's 2021 SVP claim is refuted, not merely unverified.** Ducas's
   `SchnorrGate` test found `0` factoring relations in `1000` trials at the
   claimed 400-bit parameters (`n = 47`); the reduced vectors are typically a
   single `1` and a single `-1`, i.e. trivial relations. The quantum-assisted
   variant fails beyond about 70–80 bits even with a perfect optimizer, and the
   2023–2026 experimental literature agrees that the smoothness density, not
   the reduction quality, is the wall (§4).

4. **The only lattice method used for relation collection in the NFS regime
   is the special-`q` lattice sieve.** It is an **exact 2-dimensional
   enumeration**, with no approximation factor; it changes constants and
   memory, not the `L`-exponent.
   Higher-dimensional lattice sieving (2019–2021) is a practical DLP tool and
   does not change the integer constant. The internal 3D terminal box, priced
   as a lattice sieve, gives `12^{1/3} = 2.2894` for the genuine field norm
   (line sieve: `2.5438`); the `6^{1/3} = 1.8171` value belongs to a ternary
   accounting object with no prime ideals and no square certification (§5.3).

5. **LLL-based polynomial selection is the most credible "lattice improves
   NFS" variant, and it improves only the `o(1)` term.** It reduces the
   algebraic coefficient height from `N^{1/d}` to `N^{1/(d+1)}`, a relative
   factor `N^{-1/(d(d+1))}`. On the `DH = L[2/3]` height scale this changes
   the height exponent by `1/(δ²D) = o(1)`, so the `L[1/3,c]` constant is
   unchanged: `1.923` (GNFS) and `1.9019` (MNFS) survive (§6).

6. **The exact obstruction for relation lattices is a density–dimension
   trade-off; for direct factor lattices it is the root bound.** A lattice
   relation source needs `π(B)` columns (one per smoothness prime), so exact
   SVP in that dimension costs `exp(Θ(π(B))) = exp(exp(Θ(Λ)))`; shrinking the
   factor base makes the smoothness search cost `ρ(u)^{-1}` with
   `u = log N/log B`. The minimum over `B` of the maximum of the two is
   `N^{Θ(1)}` — numerically `N^{0.68}` at 400 bits and `N^{0.72}` at 8192 bits
   in the simple model — whereas NFS is `exp(Θ(Λ)) = N^{o(1)}` (§7). In one
   line: **the NFS tests `L[1/3,b]` candidates at polynomial cost each and then
   solves a sparse linear system in polynomial time; a lattice method must
   either solve SVP in dimension `L[1/3,b]` or search `N^{Ω(1)}` candidates.**

7. **The different asymptotics that lattices do give are polynomial-exponent
   ones.** Coppersmith + guessing gives deterministic `N^{1/4+o(1)}`;
   Harvey–Hittmeir give `N^{1/5+o(1)}`; the 2025 rank-3/second-vector
   refinement of Gao–Feng–Hu–Pan improves the logarithmic factors of the
   `N^{1/5}` bound. These are proved, deterministic, and far slower than NFS
   asymptotically. The best fully proved general method is still
   `L[1/2,1]` (Lenstra–Pomerance, randomized expected time), not a lattice
   method.

8. **What would change the verdict.** A polynomial-time algorithm for SVP in
   dimension `L[1/3,b]` (SVP is NP-hard under randomized reductions, so this
   is a major complexity breakthrough), or a new short-vector source with
   fac-relation density `1` at dimension `o(Λ)`, or a way to use Coppersmith's
   method on an unknown factor without guessing (i.e. breaking the `N^{1/4}`
   root bound). None is known (§7.5).

---

## 1. Notation and the lattice toolbox

Write

```
L_N[1/3,c] = exp((c + o(1)) Λ),
Λ = (log N)^{1/3} (log log N)^{2/3},
D = (log N / log log N)^{1/3},
```

so `log N = D² Λ` and `Λ = D log log N`; a quantity `e^{xΛ}` has coefficient
`x`, and heights live on the larger `DΛ = L[2/3]` scale. Unlike the NFS ledger
notes, this note rarely needs the `D` scale; the key point is that `Λ` is
**sublinear** in `log N`, while `log N` is linear in the bit length.

Let `L ⊂ R^m` be a lattice of determinant `det L` and dimension `m`. The
Gaussian heuristic puts the shortest vector at

```
GH(L) ≈ sqrt(m/(2πe)) · det(L)^{1/m}.                                  (1.1)
```

The reduction algorithms and their guarantees:

| Algorithm | Output guarantee | Cost | Status |
|---|---|---|---|
| LLL (Lenstra–Lenstra–Lovász 1982) | `‖b₁‖ ≤ 2^{(m−1)/4} det(L)^{1/m}`; root-Hermite factor `δ_LLL = 2^{1/4} ≈ 1.1892` | `poly(m, log ‖B‖)` | **[proved]** |
| BKZ-`β` (Schnorr–Euchner 1994) | `‖b₁‖ ≤ δ_β^{m} det(L)^{1/m}`, `δ_β ≈ (β/(2πe))^{1/(2(β−1))}` (Chen 2013); `log₂ δ_β ≈ log₂ β/(2β)` | enumeration `2^{O(β log β)}`; sieving `2^{0.292β+o(β)}` time, `2^{0.208β+o(β)}` memory (BDGL 2016) | output bound **[source]**; `δ_β` **[heuristic]** |
| exact SVP | `β = m`; returns a shortest vector | `2^{0.292m+o(m)}` time (sieving) | **[heuristic]** constants; SVP is NP-hard under randomized reductions (Ajtai 1998) |
| CVP / Babai | approximation `2^{m/2}` (Babai), better with BKZ | same order | **[source]** |

Two consequences are used repeatedly.

**(L1) LLL is cheap but weak.** Its factor `2^{m/4}` is exponential in the
dimension. It is useful only when the planted vector is shorter than the
Gaussian heuristic by a factor that is at most `2^{m/4}` — or when the lattice
determinant is deliberately engineered so that the target sits at
`det^{1/m}` (the Coppersmith trick).

**(L2) BKZ quality is bought exponentially.** To gain a factor `F` below the
Gaussian heuristic with dimension `m`, one needs roughly

```
β ≈ m / (2 log₂ F)                                                      (1.2)
```

(with the `log₂ β` refinement from `δ_β`), and the cost is `2^{Θ(β)}`. Exact
SVP (`β = m`) is the only setting that *guarantees* the shortest vector; for
`β < m` the factor `δ_β^m` grows with `m`.

SVP hardness is a *lower-bound* tool, not a factoring algorithm: Ajtai's
theorem says SVP is NP-hard under randomized reductions, so a polynomial-time
SVP solver would be a major complexity breakthrough and would break RSA and
much more. It does not say factoring is hard for lattices; it says the lattice
problem that Schnorr's reduction produces is hard in the worst case.

---

## 2. Six things called "lattice factoring"

Conflating these is the main source of inflated claims.

| # | Object | Dimension | Approximation factor | Cost | What it changes | Verdict |
|---|---|---|---:|---|---|---|
| (a) | Prime-number / relation lattice (Schnorr 1991, 2021; Adleman 1995) | `n = π(B)` or `t ≈ 6300` at 512 bits | exact SVP / near-exact | `2^{0.292n}` per reduction, or `poly` given an SVP oracle | nothing proved for general `N`; a reduction, or a refuted claim | no algorithm at cryptographic size |
| (b) | Coppersmith / Howgrave–Graham small roots | `m = O(d/ε)`, constant for fixed `ε` | `2^{m/4}` (LLL) | `poly(log N)` | finds a root only if `X ≤ N^{β²/d}` (or `XY < W^{2/(3d)}`) | **[proved]** polynomial time, **partial information only** |
| (c) | Special-`q` lattice sieve in NFS | 2 | none (exact enumeration) | number of lattice points | constant-factor sieve speedup | exponent unchanged |
| (d) | LLL/BKZ polynomial selection | `d+1` | `2^{(d+1)/4}` | `poly(log N)` | coefficient height `N^{1/d} → N^{1/(d+1)}` | `Δc = o(1)`, constant unchanged |
| (e) | Lattice/SAT hybrid for the sparse matrix | `π(B)` | — | `exp(Θ(π(B)))` | nothing; sparsity is destroyed | worse than Wiedemann |
| (f) | Internal 3D terminal box | 3 | — | sublattice/line sieve | `2.2894` (genuine norm) or `1.8171` (non-norm object) | blocked; no field norm |

The precise taxonomy matters because a statement about (a) is often presented
as a statement about factoring, and a statement about (d) is often presented as
a constant improvement. Neither is.

---

## 3. Direct factor lattices: Coppersmith and Howgrave–Graham

This is the one branch of lattice factoring that is a **theorem**, and it is
worth stating exactly, because its limits are the cleanest obstruction.

### 3.1 Univariate modular small roots

> **Theorem 3.1 (Coppersmith 1996; Howgrave-Graham 1997).** Let `f ∈ Z[x]` be
> monic of degree `d`, let `b ≥ N^β` divide `N`, and let `x₀` be an integer
> with `f(x₀) ≡ 0 (mod b)` and `|x₀| ≤ X`. If
> `X ≤ N^{β²/d − ε}`, then `x₀` can be found in time polynomial in
> `(log N, d, 1/ε)`. The lattice has dimension `m = O(d/ε)`; LLL is run once.

**[source]** The proof builds the lattice of shifted polynomials
`x^i f(x)^j N^{t−j}` evaluated at `xX`, uses LLL to find a polynomial that
vanishes over the integers at `x₀`, and extracts the root. The LLL factor
`2^{m/4}` is absorbed into the `ε`: one takes `m ≈ d/ε`, which is
**independent of `N`** for fixed `ε`.

For factoring, two choices matter:

- **Known high bits.** If `p₀` is known with `|p − p₀| ≤ N^{1/4}`, set
  `f(x) = p₀ + x` and `b = p` (so `β = 1/2`, `d = 1`). The bound is
  `N^{β²/d} = N^{1/4}`: Coppersmith recovers `p` in **polynomial time**.
  This is the classical "factoring with the top half of the bits known"
  theorem. **[proved]**
- **No bits.** The root `p` itself is `≈ N^{1/2}`, above the `N^{1/4}` bound
  by a factor `N^{1/4}`. The lattice does not contain a usable short vector;
  increasing `m` only reduces `ε`.

### 3.2 Bivariate integer roots and `xy = N`

> **Theorem 3.2 (Coppersmith 1996; Coron 2004).** Let `f(x,y) ∈ Z[x,y]` have
> degree at most `δ` in each variable, and put
> `W = max_{ij} |f_{ij}| X^i Y^j`. If `(x₀,y₀)` is an integer root with
> `|x₀| ≤ X`, `|y₀| ≤ Y` and `XY < W^{2/(3δ)}`, then it can be found in
> polynomial time.

**[source]** For the exact-divisor polynomial `f(x,y) = xy − N`, `δ = 1`,
`X = Y = N^{1/2}`, and `W = max(N, XY) = N`. The condition becomes

```
XY = N < N^{2/3},
```

which is **false by a factor `N^{1/3}`**. The exact-divisor polynomial
`xy − N` therefore does **not** factor `N` from `N` alone, for balanced or
unbalanced factors: the condition `XY < N^{2/3}` fails for every factorization
because `XY = N`. The high-bits factoring result is the *modular* /
unknown-divisor Theorem 3.1, not this integer-root theorem.

Two recent checks reinforce the bound:

- **Ding–Zhang–Dai–Yan–Chen, ePrint 2026/2984** (preprint, not yet
  peer-reviewed) prove that the small-root bounds achievable by **Coron's
  lattice construction** are optimal, via "quasi-Newton polygons". This does
  not rule out a different construction, but it removes the hope that the
  standard bivariate lattice has a mis-optimized exponent.
  **[proved, within the construction; preprint]**
- The `xy = N` gap is exactly the `N^{1/3}` that no amount of x-shifts and
  y-shifts removes: the asymptotic bound `W^{2/(3δ)}` is independent of the
  number of shifts. The shifts only remove the `ε`.

### 3.3 Guessing, and the deterministic `N^{1/4}`/`N^{1/5}` records

The unknown factor can be searched. Guess `p₀` on a grid of step `N^{1/4}`
over `[N^{1/2}/2, N^{1/2}]`; one guess satisfies `|p − p₀| ≤ N^{1/4}`, and
Theorem 3.1 recovers `p` in polynomial time. There are `N^{1/4}` guesses, so

```
deterministic factoring in N^{1/4+o(1)} bit operations.                (3.1)
```

**[elementary, given Theorem 3.1]** This is a valid but slow lattice
algorithm. The state of the art improves the exponent:

- Harvey–Hittmeir (Math. Comp. 2022): deterministic `N^{1/5+o(1)}`
  (`N^{1/5} log^{16/5}N/(log log N)^{3/5}` for balanced semiprimes).
- Gao–Feng–Hu–Pan (ePrint 2025/1004; Math. Comp.): a rank-3 lattice using
  the **second** LLL vector to avoid trivial BSGS collisions, giving
  `N^{1/5} log^{13/5}N/(log log N)^{3/5}` for balanced `N = pq`, and
  `N^{1/5}`-type improvements for sums/differences of powers and `r`-power
  divisors. **[proved]** This is the strongest recent genuine lattice
  factoring result, and it is still **polynomial-exponent**, not `L[1/3]`.

For comparison at large `N`:

```
N^{1/4}  ≫  N^{1/5}  ≫  L[1/2,1] = e^{√(log N log log N)}  ≫  L[1/3,1.923].
```

The last inequality is the whole point: the lattice records are on the far
side of the subexponential boundary.

### 3.4 Why more dimension does not break the root bound

A natural objection: "use a larger lattice, as in the NFS." The Coppersmith
bound is not a dimension bound; it is a **determinant/root-size** bound. The
lattice is built so that the target polynomial vanishes at `x₀` over the
integers only when its coefficients are smaller than `b^t`; the condition
`X ≤ N^{β²/d}` is exactly the condition that the target is shorter than the
LLL output bound. Adding shifts multiplies both the determinant and the
number of variables, and the exponent `β²/d` is unchanged to leading order.
**[elementary, from the determinant scaling]** The `ε` in `N^{β²/d−ε}` is the
only thing dimension buys. This is the **root-bound wall**.

---

## 4. Relation lattices: Schnorr's SVP claim

### 4.1 The 1991 reduction (real, but an oracle result)

Schnorr's *Factoring integers and computing discrete logarithms via
diophantine approximation* (EUROCRYPT '91) reduces factoring `N` to finding
integer vectors `(e₁,…,e_t)` that make a certain product close to `N` in both
the `∞`- and `1`-norms. The lattice dimension `t` is **polynomial in `log N`**,
but large: about `6300` for `N ≈ 2^{512}`. Given an oracle for that
Diophantine-approximation/CVP problem, factoring is polynomial. **[source]**

This is a **reduction**, not an algorithm. Equivalently, it is a CVP-type
instance; Babai's nearest-plane algorithm and its BKZ variants have the same
approximation-factor wall as SVP (§1). It already shows the scale of the
honest dimension: thousands, not tens. Ajtai's later NP-hardness of SVP under
randomized reductions explains why the oracle is not available.

### 4.2 The 2021 claim

Schnorr's *Fast Factoring Integers by SVP Algorithms, corrected*
(ePrint 2021/933; earlier 2021/232) claims:

- construct `n` triples `(u, v, |u − vN|)` of `p_n`-smooth integers, where
  `p_n` is the `n`-th prime (a "fac-relation");
- obtain them from a nearly shortest vector of a lattice
  `L(R_{n,f})` of dimension `n+1`, with a permutation `f` of `[1,n]` and
  `N' = N^{1/(n+1)}`;
- factor `N ≈ 2^{400}` with `n = 47`, and `N ≈ 2^{800}` with `n = 95`, in
  `4.2·10⁹` and `8.4·10^{10}` arithmetic operations;
- "This destroys the RSA cryptosystem."

**[source, claim]** The parameter `n ≈ log N/log log N` is the leading-order
dimension at which a product of a subset of the first `n` primes can reach
`N` (since `log ∏_{i≤n} p_i ≈ p_n ≈ n log n ≈ log N`). That is the apparent
elegance of the construction.

### 4.3 Verification: the claim is refuted

- **Ducas, `SchnorrGate`** (Sage implementation of the 3 March 2021 version):
  at `b = 400`, `n = 47`, `t = 1000` trials, **`0` factoring relations**.
  At `b = 10`, `353/1000`; at `b = 20`, `65/1000`; at `b = 40`, `0/1000`.
  Inspection of typical shortest vectors showed the exponent vector is
  "typically very sparse, say a single `1` and a single `-1`" — a trivial
  relation `p_i/p_j ≈ 1`, not `u ≈ N`. **[refuted, experimentally]**
- **Khattar–Yosri** (arXiv:2307.09651) implemented the hybrid
  quantum/classical variant: it factors only up to about 70 bits and fails to
  find enough relations for random 80-bit integers and beyond, **even with a
  perfect optimizer** instead of QAOA. **[refuted, experimentally]**
- **Aboumrad–Widdows–Kaushik** (arXiv:2308.07804): the density of smooth
  numbers decays exponentially, lattice-based factoring does not scale, and
  quantum enhancements do not change that. **[heuristic/experimental]**
- **Vehale–Kushwah–Neiwal–Saxena**, *Survey of Integer Factorization Using
  Lattice-Based Algorithms*, SN Computer Science 7:655 (2026): all known
  lattice approaches suffer "exponential growth in lattice dimension and
  reduction cost"; experiments remain far below cryptographic sizes; lattice
  methods are "not yet practical competitors" to NFS. **[peer-reviewed
  survey]**
- The paper is not peer-reviewed; it was revised from 2021/232 to 2021/933
  ("corrected"), and no independent implementation reproduces the operation
  counts. The 2009 Eurocrypt rump talk made a similar polynomial-time claim;
  it was never published in a peer-reviewed venue and is part of the same
  history.

**The invalid steps, explicitly.** (i) The assertion that a near-shortest
vector of `R_{n,f}` is a fac-relation is unproved and is false at the claimed
parameters. (ii) The operation count `4.2·10⁹` ignores the factor
`ρ(u)^{-1} ≈ 2^{295}` from the smoothness condition on `|u − vN|`. (iii) The
volume/permutation calculation does not account for the many shorter trivial
vectors, so the reduced basis is not the planted one. (iv) There is no
peer-reviewed proof and no independent reproduction; the experiments refute
the claim.

### 4.4 Why it fails: the density–dimension trade-off

The failure is not a coding bug; it is a counting fact. Let

```
u = log N / log p_n,        ρ(u) ≈ e^{−u log u}                        (4.1)
```

be the Dickman exponent for a number of size `N` to be `p_n`-smooth. For
`n = 47`, `p_47 = 211`, `log N = 277.26`, so `u ≈ 51.8` and

```
ρ(u)^{-1} ≈ e^{204.6} ≈ 2^{295} ≈ N^{0.74}.                            (4.2)
```

So even if every reduction returned a fresh short vector, the chance that it is
a fac-relation is about `2^{−295}`; `1000` trials is nothing. To make
`ρ(u)^{-1}` small, one must increase `p_n`, hence `n`, hence the lattice
dimension and the SVP cost. This is the trade-off.

**Proposition 4.1 (density–dimension, [heuristic]).** Consider a
Schnorr-style relation lattice with `n` primes in the base and dimension
`n+1`. Each reduction costs at least `T_SVP(n) = 2^{0.292n+o(n)}` (sieving;
`2^{Θ(n log n)}` for enumeration), and each reduced vector is a fac-relation
with probability at most `ρ(u)`, `u = log N/log p_n`. In the simple model in
which one reduction yields one independent candidate, collecting `π(p_n)`
relations costs

```
T(n) ≈ π(p_n) · T_SVP(n) / ρ(u_n).                                     (4.3)
```

Minimizing over `n` gives a cost that is **polynomial in `N`**, not
`L[1/3,c]`. The model uses exact primes `p_n`:

| bits | best `n` | `p_n` | `log₂(1/ρ)` at that `n` | `log₂ T` (model) | `log₂` GNFS | `log₂` MNFS |
|---:|---:|---:|---:|---:|---:|---:|
| 400 | 163 | 967 | 215 | **270** | 57.2 | 56.6 |
| 1024 | 384 | 2657 | 584 | **705** | 86.8 | 85.8 |
| 2048 | 658 | 4931 | 1233 | **1434** | 116.9 | 115.6 |
| 4096 | 1234 | 10061 | 2547 | **2917** | 156.5 | 154.8 |
| 8192 | 2347 | 20873 | 5228 | **5924** | 208.5 | 206.2 |

The model is deliberately generous: it charges one exact SVP per relation and
uses the best sieving exponent. The conclusion is robust: the model cost is
`N^{0.68}` at 400 bits and `N^{0.72}` at 8192 bits, and the exponent increases
slowly with the bit length (about `0.80` at `10^7` bits in the same model),
while NFS is `N^{o(1)}`. At the optimum the SVP term is actually subdominant:
the density term `ρ^{-1}` alone is `2^{215} = N^{0.54}` at 400 bits and
`2^{5228} = N^{0.64}` at 8192 bits, so the conclusion does not depend on the
sieving exponent. Even the "small lattice" branch, which avoids the
`π(B)`-dimensional SVP, pays the `ρ^{-1}` factor; the "large lattice" branch,
which sets `n = π(B)`, pays `2^{0.292π(B)} = exp(exp(Θ(Λ)))`, which exceeds
`L[1/3,C]` for every constant `C`.

Two subsidiary reasons, both visible in the experiments:

- **The planted vectors are not the shortest.** The lattice has many shorter
  vectors (including the trivial `p_i/p_j` relations); the fac-relation
  vectors sit above the Gaussian heuristic. The `n = 47` lattice is dominated
  by trivial vectors, which is exactly Ducas's observation.
- **The volume/permutation optimization does not change the density.** The
  permutation `f` balances the diagonal against `N' log p_i`, but it cannot
  create smooth values of `|u − vN|`; it only changes which short vectors the
  reducer prefers.

**Verdict.** Schnorr 2021 is **[refuted]**. It supplies no `c`, no asymptotic,
and no candidate. The 1991 reduction remains a valid oracle statement.

### 4.5 Tensor-network and quantum-assisted descendants

- *Integer Factorization via Tensor Network Schnorr's Sieving*
  (arXiv:2410.16355; PRA 2026) reports factoring up to 100 bits and a
  numerical polynomial fit up to 130 bits. It is a **numerical scaling
  study**, not an asymptotic theorem; the bond dimension and optimizer costs
  are not proved polynomial. **[empirical]**
- The 2022 "sublinear resources on a superconducting processor" claim and its
  QAOA/VQE variants are refuted at 80+ bits by Khattar–Yosri and Aboumrad et
  al.; Grebnev–Gavreev–Kiktenko (arXiv:2303.04656) document the pitfalls.
- None of these changes the classical `L[1/3,c]` question.

---

## 5. Lattice sieving inside the NFS

### 5.1 The special-`q` lattice is exact and 2-dimensional

Pollard's lattice sieve and the special-`q` method choose a prime `q` and
restrict the sieve to pairs `(a,b)` with `a ≡ r b (mod q)` for a root `r` of
the algebraic polynomial mod `q`. The admissible pairs form a 2-dimensional
lattice of determinant `q`, and the sieve enumerates its points in a box. The
enumeration is **exact**; there is no approximation factor and no
high-dimensional SVP. Its cost is the number of points, i.e. the sieve cost.
**[source]** Bernstein's multiple-lattice NFS is a variant of the same idea.
The asymptotic `L[1/3,c]` is unchanged: the sieve's smoothness ledger sets
`c`, not the lattice.

### 5.2 Higher-dimensional lattice sieving (2019–2021)

*Higher-dimensional sieving for the NFS algorithms* (2019) and *Lattice
sieving in three dimensions for discrete log in medium characteristic* (2021)
generalize the enumeration to dimension 3, 4 and 6. They improve practical
DLP computations (e.g. a 133-bit subgroup in `F_{p^6}`) and are hard beyond
dimension 6. They do **not** change the asymptotic integer-factoring
constant; the dimension is a constant, and the smoothness exponent is
untouched. **[source/heuristic]**

### 5.3 The internal 3D terminal box

The repository's `terminal-dimension-barrier.md` and
`terminal-3d-form.md` analyze a 3-dimensional terminal relation source. The
result is directly relevant here:

- for the **genuine field norm** of `α = a − bθ − cθ²`, the coefficient scale
  is `M^{2(1+2H)}`, and the guarded constant is
  `12^{1/3} = 2.289428…` (free thin box: `(256/27)^{1/3} = 2.116535…`);
- priced as a concrete lattice sieve (`terminal-3d-cost.md`): sublattice
  sieve `2.289428`, standard line sieve `(4000/243)^{1/3} = 2.543809`, dense
  ambient sieve `3.053`;
- the `6^{1/3} = 1.817121…` value (sublattice) belongs to the ternary
  homogeneous **accounting object** `F = F₀ + 2GR`, which satisfies the
  height assumption but has no prime ideals, no child labels and no square
  certification. It is not a terminal NFS relation source.

So the "3D lattice sieve gives `1.817`" reading is a **[category error]** in
the natural field-norm model. The genuine 3D norm is worse than the 2D
`1.923`, and the 2D form remains optimal among power-basis norms. This is the
same conclusion as §3.4: extra lattice dimension does not buy a smaller
constant when the norm growth is honest.

### 5.4 Linear algebra

The NFS dependency step is a sparse `GF(2)` system with `π(B) = L[1/3,b]`
columns and `π(B)^{1+o(1)}` nonzeros. Wiedemann/Lanczos solve it in
`π(B)^{2+o(1)} = L[1/3,2b]`, which is the second binding row of the MNFS
ledger. A lattice reduction of the matrix would have dimension `π(B)` and
cost `exp(Θ(π(B)))`; it also destroys sparsity. There is no gain. The
`ω<2` sparse-solver lever is analyzed separately in
[sparse-la-lever.md](sparse-la-lever.md); it is a linear-algebra question, not
a lattice one.

---

## 6. The most credible lattice variant: polynomial selection inside NFS

This is the one place where a lattice demonstrably improves the NFS, and it is
worth deriving the size of the improvement, because it is often reported as a
constant gain when it is only an `o(1)` gain.

### 6.1 The selection lattice

For a degree-`d` polynomial `f` with root `m` mod `N`, the coefficient vectors
`(a₀,…,a_d)` with `Σ a_i m^i ≡ 0 (mod N)` form a lattice

```
L_sel = { a ∈ Z^{d+1} : Σ a_i m^i ≡ 0 (mod N) },   det(L_sel) = N.      (6.1)
```

LLL/Minkowski finds a nonzero vector of length `O(√d · N^{1/(d+1)})`, i.e. a
polynomial of height `≈ N^{1/(d+1)}`. The base-`m` construction has height
`≈ m ≈ N^{1/d}`. The ratio is

```
N^{1/(d+1) − 1/d} = N^{−1/(d(d+1))}.                                    (6.2)
```

**[elementary]** This is the standard Coppersmith/Minkowski polynomial
selection; it is used in practice to reduce coefficient sizes.

### 6.2 The ledger calculation

On the `DΛ = L[2/3]` height scale, the base-`m` algebraic height exponent is
`A = 1/δ` (with `d = δD`), and the LLL height is

```
A_LLL = 1/δ − 1/(δ²D) + O(1/D²).                                       (6.3)
```

The algebraic smoothness loss is `s_A = (A + δv)/(3a)`, so

```
Δs_A = ΔA/(3a) = 1/(3aδ²D) = o(1).                                     (6.4)
```

Since `c = b + u` and `u` is increasing in `s_A`, the change in the
`L[1/3,c]` constant is `O(1/D) → 0`. At 1024 bits, `D ≈ 4.76`, `δ ≈ 1.44`,
and the finite-size saving `1/(3bδ²D)` is a few hundredths of `c`; this is
the source of the practical value of good polynomial selection, but it is a
**finite-size correction, not a new constant**. In the limit the constant is
exactly the GNFS/MNFS value.

**[elementary + heuristic]** The `1/δ` height and the Dickman loss are the
standard NFS inputs (see [coppersmith-mnfs-constant.md](coppersmith-mnfs-constant.md)
§1–§2). The conclusion `Δc = o(1)` is the same phenomenon as the
`θ<0.92909` threshold in [ffs-transfer.md](ffs-transfer.md): a relative
height saving of `1/(d+1)` is `o(1)` on the `L`-exponent because
`d = δD → ∞`.

### 6.3 Composition with GNFS and MNFS

LLL polynomial selection does not add a field to the fan, does not change the
relation-supply law, and does not change the cutoff optimization. It only
makes each algebraic norm smaller by an `o(1)` factor. Therefore:

- GNFS + LLL selection: `c = (64/9)^{1/3} = 1.922999…` (unchanged).
- MNFS + LLL selection: `c = ((92+26√13)/27)^{1/3} = 1.9018836…`
  (unchanged).

This is the honest answer to "can lattices improve the constant": they can
improve the *implementation* and the lower-order term, not the leading
constant of the relation-collection ledger.

---

## 7. Comparison table and the exact obstruction

### 7.1 The table

| Method | Model | Lattice dimension | Approximation factor | Cost | `c` in `L[1/3,c]` | Status |
|---|---|---|---:|---|---:|---|
| Coppersmith, top half of `p`'s bits known (window `N^{1/4}`) | single, partial info | `O(1/ε)` | `2^{m/4}` (LLL) | `poly(log N)` | — (partial info) | **[proved]** |
| Coppersmith + guessing | single, general | `O(1/ε)` per guess | `2^{m/4}` | `N^{1/4+o(1)}` | not `L[1/3]` | **[proved]** |
| Harvey–Hittmeir / Gao et al. | single, general | rank-3 / BSGS | `2^{m/4}` | `N^{1/5+o(1)}` | not `L[1/3]` | **[proved]** |
| Bivariate `xy=N` | single, general | `O(1)` | `2^{m/4}` | fails `XY<N^{2/3}` | — | **[proved failure]** |
| Schnorr 1991 prime-number lattice | single, oracle | `t ≈ 6300` at 512 bits | exact CVP | `poly` given oracle | — | **[reduction]** |
| Schnorr 2021 fac-relation lattice | single, claimed | `n+1 = 48` (400 bits) | near-exact SVP | `4.2·10⁹` claimed; `≥2^{295}` density cost at `n=47`; `0/1000` relations | — | **[refuted]** |
| Special-`q` lattice sieve | inside NFS | 2 | none (exact) | sieve cost | 1.923 / 1.9019 | **[source]** |
| 3D terminal box, genuine norm | inside NFS | 3 | — | sublattice sieve | 2.2894 | **[blocked]** |
| 3D terminal box, non-norm object | accounting | 3 | — | sublattice sieve | 1.8171 | **[category error]** |
| LLL polynomial selection | inside NFS | `d+1` | `2^{(d+1)/4}` | `poly(log N)` | `Δc=o(1)` | **[elementary]** |
| MNFS (reference) | single, general | — | — | `L[1.9019]` | **1.9018836** | **[heuristic]** |
| GNFS (reference) | single, general | — | — | `L[1.9230]` | **1.9229994** | **[heuristic]** |

### 7.2 The two exact obstructions

> **Obstruction A (density–dimension).** A lattice relation source on `Z/N`
> must contain, or feed, `π(B)` smoothness columns. If it is a single lattice
> of dimension `n ≥ π(B)`, exact SVP costs `2^{0.292n+o(n)} =
> exp(exp(Θ(Λ)))`, which exceeds `L[1/3,C]` for every constant `C`. If it is a
> small lattice of dimension `n ≪ π(B)`, each reduction produces a
> fac-relation with probability `ρ(u)`, `u = log N/log B`, so the number of
> reductions is at least `ρ(u)^{-1}`; optimizing `ρ(u)^{-1}` against
> `2^{0.292n}` gives `N^{Θ(1)}`, not `N^{o(1)}`. **[heuristic, from the
> Dickman density]**

> **Obstruction B (root bound).** A direct factor lattice has constant
> dimension and runs in polynomial time, but the Coppersmith root bound is
> `N^{β²/d}` (univariate, unknown divisor `N^β`) or `W^{2/(3d)}` (bivariate
> integer). For a balanced `N` these are `N^{1/4}` and `N^{2/3}`, while the
> required root/factor sizes are `N^{1/2}` and `N`; the gaps are `N^{1/4}` and
> `N^{1/3}`, and they are **independent of the lattice dimension** to leading
> order. Increasing the dimension only removes the `ε`. **[proved]**

### 7.3 Why the NFS escapes both

The NFS is not a short-vector algorithm. It:

1. enumerates the sieve region with a **2-dimensional exact lattice sieve**,
   testing each candidate in `poly(log N)` time (trial division / ECM /
   cofactorization);
2. accepts `L[1/3,b]` relations, each of which is a smooth-value certificate;
3. solves a **sparse** linear system in `π(B)^{2+o(1)} = L[1/3,2b]` time.

The lattice is used only for the 2-dimensional enumeration in step 1; the
high-dimensional step (3) is sparse linear algebra, not SVP. This is the
structural reason the NFS is subexponential while SVP-based relation finding
is not.

### 7.4 The approximation-factor wall, quantified

For the small-lattice branch, the planted fac-relation vectors are a factor
`F ≈ ρ^{-1/n}` above the Gaussian heuristic. At the Schnorr dimension
`n ≈ log N/log log N`, one has `u ≈ n`, so `ρ^{-1} ≈ e^{n log n}` and
`F ≈ n`. The number of lattice vectors at radius `F·GH` is `F^n ≈ ρ^{-1}`,
and only a `ρ` fraction of them are fac-relations; exact SVP, by contrast,
returns the shortest vector at the Gaussian radius, where the expected number
of relations is `ρ ≪ 1`. This is why even exact reduction at `n = 47` returns
trivial vectors: the reducer reaches the shortest vectors, but those are not
the planted fac-relations. To obtain a relation one must either enumerate the
shell at `F·GH` (cost `ρ^{-1}`) or increase `n`. The approximation factor
needed is therefore not a small constant: it is the full density gap, and the
cost is the density cost of §4.4. **[heuristic]**

### 7.5 What a genuine lattice breakthrough would require

1. **A polynomial-time SVP algorithm in dimension `L[1/3,b]`.** By Schnorr's
   1991 reduction, this would factor general `N` in `L[1/3,b]`; by Ajtai's
   NP-hardness, it would be a major complexity breakthrough. No such
   algorithm is known; the best is `2^{0.292n}`.
2. **A short-vector source with fac-relation density `1` at dimension
   `o(Λ)`.** This is exactly what Schnorr 2021 claimed and what the density
   calculation rules out: for any dimension `n = o(Λ)` the factor-base primes
   satisfy `log p_n = o(Λ)`, so `u = log N/log p_n = ω(Λ)` and the smoothness
   probability `ρ(u) = e^{−u log u}` is `e^{−ω(Λ)}`, not `1`. A positive-density
   source at dimension `o(Λ)` would be a new smoothness–lattice duality
   theorem.
3. **A way to break the Coppersmith root bound** `N^{β²/d}` or `W^{2/(3d)}`
   for an unknown factor, i.e. a new Diophantine-approximation theorem. The
   2026 optimality result for Coron's construction shows the standard shift
   family cannot be improved by re-optimizing its parameters; a new route
   would be a different algorithm.

None of these is known. The lattice literature's honest frontier is the
`N^{1/5}` deterministic record, not `L[1/3,c<1.90]`.

---

## 8. Proved versus heuristic: the ledger

| Statement | Status | Source |
|---|---|---|
| LLL runs in polynomial time and returns `‖b₁‖ ≤ 2^{(m−1)/4} det^{1/m}` | **[proved]** | Lenstra–Lenstra–Lovász 1982 |
| BKZ-`β` output bound with `δ_β` and cost `2^{Θ(β)}` | output bound **[source]**; `δ_β` and cost **[heuristic]** | Schnorr–Euchner 1994; Chen 2013; BDGL 2016 |
| SVP is NP-hard under randomized reductions | **[proved]** | Ajtai 1998 |
| Coppersmith univariate bound `X ≤ N^{β²/d−ε}` in poly time | **[proved]** | Coppersmith 1996; Howgrave-Graham 1997 |
| Coron bivariate bound `XY < W^{2/(3d)}` in poly time | **[proved]** | Coron 2004 |
| Coron's bivariate bounds are optimal within his construction | **[proved, preprint]** | Ding et al., ePrint 2026/2984 |
| `xy=N` needs `XY<N^{2/3}`; balanced `N` fails by `N^{1/3}` | **[elementary]** | this note, §3.2 |
| Coppersmith + guessing gives `N^{1/4+o(1)}` | **[proved]** | this note, §3.3 |
| Deterministic `N^{1/5+o(1)}` factoring | **[proved]** | Harvey–Hittmeir 2022; Gao–Feng–Hu–Pan 2025 |
| Schnorr 1991 reduces factoring to a polynomial-dimension lattice problem | **[proved reduction]** | Schnorr 1991 |
| Schnorr 2021 factors 400/800-bit `N` in `4.2·10⁹`/`8.4·10^{10}` ops | **[refuted]** | Ducas, SchnorrGate; Khattar–Yosri; Aboumrad et al. |
| Fac-relation density forces `ρ(u)^{-1}` trials | **[heuristic]** (Dickman) | this note, §4.4 |
| The density–dimension minimum is `N^{Θ(1)}` | **[heuristic]** (model) | this note, §4.4, §9 |
| Special-`q` lattice sieve is exact and 2-dimensional | **[proved/elementary]** | Pollard 1993; Bernstein 1995 |
| 3D genuine field norm gives `12^{1/3} = 2.2894`, not `1.8171` | **[elementary given the norm]** | terminal-3d-form.md; terminal-3d-cost.md |
| LLL polynomial selection changes `c` by `o(1)` only | **[elementary + heuristic]** | this note, §6 |
| MNFS `1.9018836`, GNFS `1.9229994` | **[heuristic]** | Coppersmith 1993; NFS book 1993 |
| Best fully proved general method is `L[1/2,1]` | **[proved, randomized expected]** | Lenstra–Pomerance 1992 |

---

## 9. Reproduction

The following script recomputes the constants and the model table. It is
illustrative; the density model is heuristic.

```python
import math
from math import log, log2, exp

# --- constants ---------------------------------------------------------
c_gnfs = (64/9)**(1/3)                       # 1.9229994270765445
c_mnfs = ((92 + 26*math.sqrt(13))/27)**(1/3) # 1.9018836118648392
assert abs(c_gnfs - 1.9229994270765445) < 1e-15
assert abs(c_mnfs - 1.9018836118648392) < 1e-15

# --- Coppersmith gaps --------------------------------------------------
# univariate unknown divisor: X <= N^(beta^2/d); beta=1/2,d=1 -> N^(1/4)
# bivariate xy=N: XY < W^(2/(3d)), W=N, X=Y=N^(1/2) -> N < N^(2/3) false
print("known-bits window exponent:", 1/4)
print("bivariate gap exponent:", 1 - 2/3)   # XY=N fails N^(2/3) by N^(1/3)

# --- LLL / BKZ factors -------------------------------------------------
for m in (50, 100, 200, 500):
    print("m", m, "LLL factor 2^(m/4) =", 2**(m/4))
for beta in (50, 100, 200, 500):
    delta = (beta/(2*math.pi*math.e))**(1/(2*(beta-1)))
    print("beta", beta, "delta", round(delta, 5),
          "delta^beta", round(delta**beta, 3),
          "sieving log2 cost", round(0.292*beta, 1))

# --- Schnorr density ---------------------------------------------------
# exact primes by sieve (enough for the table)
def primes_upto(nmax):
    s = bytearray(b"\x01")*(nmax+1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(nmax**0.5)+1):
        if s[i]:
            s[i*i::i] = b"\x00"*(((nmax-i*i)//i)+1)
    return [i for i in range(2, nmax+1) if s[i]]

PRIMES = primes_upto(100000)

def density(bits, n):
    L = bits*log(2)
    p = PRIMES[n-1]
    u = L/log(p)
    loss = 0.0 if u <= 1 else u*log(u)
    return p, u, loss/log(2)

for bits, n in ((400, 47), (800, 95)):
    p, u, l2 = density(bits, n)
    print(f"bits={bits} n={n} p_n={p} u~{u:.1f} log2(1/rho)~{l2:.0f}")

# --- model optimum: one relation per reduction -------------------------
def model(bits):
    L = bits*log(2)
    best = None
    for n in range(5, min(20000, len(PRIMES))):
        p = PRIMES[n-1]
        u = L/log(p)
        loss = 0.0 if u <= 1 else u*log(u)
        cols = n                    # the factor base has n primes
        lc = log2(cols) + 0.292*n + loss/log(2)
        if best is None or lc < best[0]:
            best = (lc, n, p, u, loss/log(2))
    return best

for bits in (400, 1024, 2048, 4096, 8192):
    lc, n, p, u, lr = model(bits)
    print(f"bits={bits} model log2 T={lc:.0f} n*={n} p_n={p} "
          f"u~{u:.0f} log2(1/rho)~{lr:.0f}")

# --- NFS comparison ----------------------------------------------------
for bits in (400, 1024, 2048, 4096, 8192):
    L = bits*log(2)
    g = exp(c_gnfs*L**(1/3)*log(L)**(2/3))
    m = exp(c_mnfs*L**(1/3)*log(L)**(2/3))
    print(bits, "GNFS log2", round(log2(g), 1), "MNFS log2", round(log2(m), 1))
```

The model table in §4.4 is the output of `model(bits)`. It is not a lower
bound; it is a consistency check that the density cost dominates at every
cryptographic size. The rigorous statements are the root bound (Theorem 3.1)
and the exactness of the special-`q` sieve; the density calculation is
**[heuristic]**, with the same Dickman input as the NFS ledger.

---

## 10. References

Primary and near-primary sources checked on 2026-11-30:

1. A. K. Lenstra, H. W. Lenstra Jr., L. Lovász, *Factoring polynomials with
   rational coefficients*, Math. Ann. 261 (1982), 515–534.
   <https://doi.org/10.1007/BF01457454>
2. C. P. Schnorr, M. Euchner, *Lattice basis reduction: improved practical
   algorithms and solving subset sum problems*, Math. Program. 66 (1994),
   181–199. <https://doi.org/10.1007/BF01581144>
3. Y. Chen, *Réduction de réseau et sécurité concrète du chiffrement
   complètement homomorphe*, PhD thesis, ENS Paris, 2013 (root-Hermite
   constants).
4. A. Becker, L. Ducas, N. Gama, T. Laarhoven, *New directions in nearest
   neighbor searching with applications to lattice sieving*, SODA 2016
   (`2^{0.292d+o(d)}` time, `2^{0.208d+o(d)}` memory).
   <https://doi.org/10.1137/1.9781611974331.ch2>
5. M. Ajtai, *The shortest vector problem in L2 is NP-hard for randomized
   reductions*, STOC 1998. <https://doi.org/10.1145/276698.276705>
6. D. Coppersmith, *Finding a small root of a univariate modular equation*,
   EUROCRYPT '96, LNCS 1070, 155–165.
   <https://doi.org/10.1007/3-540-68339-9_14>
7. D. Coppersmith, *Finding a small root of a bivariate integer equation;
   factoring with high bits known*, EUROCRYPT '96, LNCS 1070, 178–189.
   <https://doi.org/10.1007/3-540-68339-9_16>
8. N. Howgrave-Graham, *Finding small roots of univariate modular equations
   revisited*, IMA Int. Conf. on Cryptography and Coding, 1997.
9. J.-S. Coron, *Finding small roots of bivariate integer polynomial
   equations revisited*, EUROCRYPT 2004, LNCS 3027, 492–505.
   <https://doi.org/10.1007/978-3-540-24676-3_29>
10. A. May, *Using LLL-reduction for solving RSA and factorization problems*,
    in *The LLL Algorithm*, Springer 2010, 315–348; and *Lattice-based integer
    factorisation: an introduction to Coppersmith's method*, in
    *Computational Cryptography*, Cambridge 2021.
    <https://doi.org/10.1017/9781108854207.007>
11. Z. Ding, Y. Zhang, Z. Dai, Z. Yan, Y. Chen, *Finding Optimal Small-Root
    Bounds for the Bivariate Coppersmith Method over the Integers*, ePrint
    2026/2984. <https://eprint.iacr.org/2026/2984>
12. C. P. Schnorr, *Factoring integers and computing discrete logarithms via
    diophantine approximation*, EUROCRYPT '91, LNCS 547, 171–181.
    <https://doi.org/10.1007/3-540-46416-6_24>
13. C. P. Schnorr, *Fast Factoring Integers by SVP Algorithms, corrected*,
    ePrint 2021/933. <https://eprint.iacr.org/2021/933>
14. L. Ducas, *SchnorrGate: Testing Schnorr's factorization claim in Sage*.
    <https://github.com/lducas/SchnorrGate>
15. T. Khattar, N. Yosri, *A comment on "Factoring integers with sublinear
    resources on a superconducting quantum processor"*, arXiv:2307.09651.
    <https://arxiv.org/abs/2307.09651>
16. W. Aboumrad, D. Widdows, A. Kaushik, *Quantum and Classical Combinatorial
    Optimizations Applied to Lattice-Based Factorization*, arXiv:2308.07804.
    <https://arxiv.org/abs/2308.07804>
17. S. V. Grebnev, M. A. Gavreev, E. O. Kiktenko, *Pitfalls of the sublinear
    QAOA-based factorization algorithm*, arXiv:2303.04656.
18. S. Vehale, D. Kushwah, R. K. Neiwal, A. Saxena, *Survey of Integer
    Factorization Using Lattice-Based Algorithms*, SN Computer Science 7:655
    (2026). <https://doi.org/10.1007/s42979-026-05231-x>
19. Y. Gao, Y. Feng, H. Hu, Y. Pan, *On Factoring and Power Divisor Problems
    via Rank-3 Lattices and the Second Vector*, ePrint 2025/1004; Math. Comp.
    <https://eprint.iacr.org/2025/1004>; arXiv:2512.19076.
20. D. Harvey, M. Hittmeir, *A deterministic algorithm for factoring integers
    in `N^{1/5+o(1)}` time*, Math. Comp. 91 (2022), 1367–1379.
21. J. M. Pollard, *The lattice sieve*, in *The Development of the Number
    Field Sieve*, LNM 1554, Springer 1993, 43–49.
    <https://doi.org/10.1007/BFb0091537>
22. D. J. Bernstein, *The multiple-lattice number field sieve*, 1995.
    <https://cr.yp.to/papers/mlnfs-19950518-retypeset20220326.pdf>
23. *Higher-dimensional sieving for the number field sieve algorithms*, 2019.
    <https://doi.org/10.2140/obs.2019.2.275>
24. *Lattice Sieving in Three Dimensions for Discrete Log in Medium
    Characteristic*, 2021. <https://doi.org/10.1515/jmc-2020-0008>
25. D. Coppersmith, *Modifications to the Number Field Sieve*, J. Cryptology
    6(3) (1993), 169–180. <https://doi.org/10.1007/BF00198464>
26. A. K. Lenstra, H. W. Lenstra Jr., M. S. Manasse, J. M. Pollard, *The Number
    Field Sieve*, LNM 1554, Springer 1993.
27. H. W. Lenstra Jr., C. Pomerance, *A Rigorous Time Bound for Factoring
    Integers*, J. Amer. Math. Soc. 5(3) (1992), 483–516.
    <https://doi.org/10.1090/S0894-0347-1992-1137100-0>
28. J. D. Lee, R. Venkatesan, *Rigorous analysis of a randomised number field
    sieve*, J. Number Theory 187 (2018), 92–159; arXiv:1805.08873.
29. D. J. Bernstein, T. Lange, *Batch NFS*, SAC 2014; ePrint 2014/921
    (area–time, not serial time).
30. This repository's terminal-form and lattice-sieve checks:
    [terminal-3d-form.md](terminal-3d-form.md),
    [terminal-3d-cost.md](terminal-3d-cost.md),
    [terminal-dimension-barrier.md](terminal-dimension-barrier.md).
31. This repository's MNFS ledger:
    [coppersmith-mnfs-constant.md](coppersmith-mnfs-constant.md).
32. This repository's claim audit and landscape:
    [sub-190-search.md](sub-190-search.md),
    [faster-factoring-landscape.md](faster-factoring-landscape.md),
    [recent-claims-verification.md](recent-claims-verification.md),
    [non-nfs-paradigm-screen.md](non-nfs-paradigm-screen.md).

---

## 11. One-paragraph summary

Lattices are indispensable *inside* the number field sieve: the special-`q`
sieve is an exact 2-dimensional lattice enumeration, and LLL-based polynomial
selection shaves an `o(1)` term from the coefficient height. Lattices are also
a genuine *theorem* for partial-information factoring: Coppersmith's method
finds a factor in polynomial time when the top half of its bits are known (a
window of size `N^{1/4}`), and the deterministic `N^{1/5+o(1)}` record uses a
rank-3 Coppersmith lattice.
But no lattice/SVP/CVP method reaches the NFS regime for general `N`. A direct
factor lattice is stopped by the root bound (`N^{1/4}` or `N^{2/3}` versus the
needed `N^{1/2}` or `N`); a relation lattice is stopped by the density of
smooth numbers, which forces either a dimension of order `π(B) = L[1/3,b]`
(where SVP costs `exp(exp(Θ(Λ)))`) or `N^{Θ(1)}` trials. Schnorr's 2021 claim
is the clearest illustration: at `n = 47` the fac-relation density is about
`2^{−295}` at 400 bits, and the experiment finds `0/1000`. The frontier
remains MNFS `1.9019` (heuristic) and GNFS `1.923`; the lattice contribution
to that frontier is a lower-order term, not a new constant.
