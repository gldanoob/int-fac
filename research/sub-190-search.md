# Sub-1.90 search: literature and 2020–2026 claims

Search date: 2026-11-30. This note is a literature search and model audit; it
proves no new factoring bound. Scope: classical algorithms for **general
integer factoring**, measured by the heuristic constant `c` in

```
L_N[1/3, c] = exp((c + o(1)) (ln N)^(1/3) (ln ln N)^(2/3)).
```

Sources checked: arXiv, IACR ePrint, Springer/Cambridge/AMS journals, OEIS,
Google DeepMind and Google Research releases, GitHub, and the repo-local
notes. I also looked for any claimed **sub-`L[1/3]`** method, i.e. a bound
`L_N[α, c]` with `α < 1/3`. A smaller numerical constant at `α = 1/2` is
**not** a sub-`L[1/3]` method: `L_N[1/2, 0.6]` is asymptotically much larger
than `L_N[1/3, 1.9]`. Likewise, an oracle problem, a special-form input, or a
batch/factory model is not a single-input general factoring algorithm. Those
distinctions are the main content of this note.

## Executive verdict

1. **No verified single-input, general-`N` classical algorithm below 1.90 was
   found.** The best published single-input general constant remains
   Coppersmith's multiple number field sieve (MNFS):
   `((92 + 26√13)/27)^(1/3) = 1.9018836118…`, heuristic and above 1.90 by
   `0.0018836…`.
2. **The only 2020–2026 general-integer claims with a *per-target* exponent
   below 1.90 are batch/factory claims.** No claim found makes the **total**
   cost of one input from scratch below 1.90. The strongest is the November
   2026 *Fan Factories* working paper:
   - batch mode, no precomputation, `L[µ]` integers with `µ ≈ 0.0213`:
     per-integer exponent **1.8839**, gain `0.0180` over MNFS;
   - factory mode, precomputation about one GNFS run (`L[1.923]`):
     per-further-integer exponent **1.7929**;
   - unlimited precomputation: Coppersmith's 1993 factory remains
     **1.6386** per integer after `L[2.0069]` precomputation.
   None of these is a single-input algorithm. The paper itself says a single
   integer gains nothing. The `1.8839` is a **per-integer** exponent: the
   total exponent for the whole `L[0.0213]` batch is `1.8839 + 0.0213 =
   1.9052`, still above `1.90`. The factory amortized total is
   `max(1.923 - µ, 1.7929)`, which drops below `1.90` only for a batch
   `L[µ]` with `µ > 0.023`. In other words, even the batch/factory claims
   below `1.90` are per-target statements, not total-cost statements, except
   in the area–time circuit model where Batch NFS has total time `1.022` for
   `L^0.5` keys but area `1.181`.
3. **No credible sub-`L[1/3]` general integer factoring method exists in the
   literature.** Sub-`L[1/3]` results such as Joux's `L[1/4]` and the
   quasi-polynomial small-characteristic algorithms are for **discrete
   logarithms in finite fields**, not for factoring integers. The
   function-field sieve and higher-genus Jacobian algorithms are likewise
   finite-field DLP methods.
4. **The fastest fully proved general method is still `L[1/2, 1]`**
   (Lenstra–Pomerance 1992, class groups, randomized expected time).
   Lee–Venkatesan (2018) rigorously analyze the NFS relation/congruence phase
   at `L[1/3, 1.923]` (and the multiple-polynomial variant at
   `L[1/3, 1.90188]`), but their final factor extraction is conditional on a
   mild character assumption. Google's 2026 Cogentic preprint claims a fully
   unconditional `L[1/3, 105]` Las Vegas algorithm; it is AI-generated,
   unpeer-reviewed, and its Lean development was not public at the time of
   writing.
5. **Several 2026 numbers below 1.90 are real theorems about the wrong model.**
   The affine-root oracle constant `1.5803`, the Rabin affine-padding constant
   `1.5263`, and the `6^(1/3) = 1.8171` affine constant are not general
   factoring constants. The `1.5263` special number field sieve (SNFS)
   constant is special-form only. Any presentation of these as general
   factoring is a model error.
6. **The internal 3D terminal-box `1.8171` is currently blocked in its
   natural form.** A repo-local check (`terminal-3d-form.md`) constructs the
   natural three-coordinate field norm and finds that the coefficient factor
   grows like `M^(r-1)`, not `M^1`; the genuine `r=3` form gives
   `(256/27)^(1/3) = 2.1165` (thin box) or `12^(1/3) = 2.2894` (guarded),
   worse than `1.923`. The `1.679895`/`1.817121` numbers come from a ternary
   homogeneous accounting object that is not a field norm, has no prime
   ideals and no square certification. It is not a published NFS relation
   source.

## Model taxonomy

| Model | What is counted | Examples | Can it be compared to single-input `L_N[1/3,c]`? |
|---|---|---|---|
| Single input, sequential RAM | work to factor one arbitrary `N` | GNFS, MNFS | yes |
| Single input, special form | work for `N = r^e ± s` with small `r,s` | SNFS, Pollard cubic integers | only as a special-form bound |
| Single input, oracle | work after oracle access to roots/signatures | JNT affine roots, Rabin padding | no; different problem |
| Batch, many targets | total or per-target work for `L[µ]` targets | batch NFS, Fan batch NFS | no; per-target exponent is a batch statement |
| Factory / non-uniform | precomputation once, then per-target work | Coppersmith factory, Fan factory | no; precomputation must be charged |
| Area–time / parallel | area × time per key | Batch NFS circuit | no; different cost metric |
| Finite-field DLP | work in `F_{q^n}` | FFS, high-genus index calculus | no; different group |
| Class-group computation | work to compute `Cl(K)` | Biasse–Fieker, Gélin | no; not a factoring algorithm |

## Candidate table

`c` is the constant in the model named. “Heuristic” means the standard NFS
smoothness/independence heuristics are assumed, not proved.

| Candidate | `c` | Model | Status | Verdict |
|---|---:|---|---|---|
| GNFS (Buhler–Lenstra–Pomerance 1993) | `1.9229994` | single, general | heuristic | baseline |
| **MNFS (Coppersmith 1993)** | **`1.9018836`** | **single, general** | **heuristic** | **best single-input** |
| Fan batch NFS (2026) | `1.8839` at `µ≈0.0213` | batch, general | heuristic, AI-assisted | below 1.90, but batch only |
| Fan factory (2026) | `1.7929` | factory, general | heuristic, AI-assisted | needs `L[1.923]` precomp |
| Coppersmith factory (1993) | `1.6386` | factory, general | heuristic, non-uniform | needs `L[2.0069]` precomp |
| Batch NFS (Bernstein–Lange 2014) | `1.704` AT/key; `1.022` total for `L^0.5` keys | parallel batch | heuristic | area–time, not sequential |
| SNFS | `1.5262857` | single, special form | heuristic | special form only |
| JNT affine-root oracle (2026 update) | `1.5803` | oracle | heuristic | not factoring |
| Rabin affine-padding oracle (2026) | `1.5262857` | oracle | heuristic | not factoring |
| Cubic sieve (special-form integer / DLP) | `L[1/3,c']`, `√(2/3)≤c'<1` (special-form integer account); `L_p[1/2,√(2/3)=0.8165]` (prime-field DLP account) | special form / DLP | heuristic | not general factoring |
| Function field sieve (FFS) | `1.5263` in its classical range; exTNFS `1.7472`, MexTNFS `1.7114`, SexTNFS `1.5263` | finite-field DLP | heuristic | not integers |
| High-genus Jacobian index calculus | `1.9229994` | finite-field DLP | heuristic | not integers |
| One-sided index NFS (2026) | `2.201` constructive / `1.923` existence for general squarefree; `1.526`/`1.211` special-form rows | NFS variant | AI-generated preprint | no general improvement |
| Lenstra–Pomerance class group | `L[1/2, 1]` | single, general | **proved** (randomized expected) | slower exponent |
| HECM (Lenstra–Pila–Pomerance) | `L_p[1/2, 2]` | factor `p` | **proved** | slower exponent |
| Lee–Venkatesan randomized NFS | `1.9229994` / `1.9018836` | congruence phase | rigorous; extraction conditional | not a full unconditional factoring theorem |
| Cogentic unconditional claim (2026) | `105` | single, general | claimed, AI-generated, unverified | not competitive |
| Schnorr SVP claim (2021) | claims tiny operation counts | single, general | preprint, experimentally refuted | reject |
| Higher-dimensional box (internal/2026) | `6^(1/3)=1.8171` accounting object; natural `r=3` field norm gives `2.1165`/`2.2894` | speculative terminal step | accounting object, not a field norm | currently blocked in natural form |

## The single-input frontier: MNFS is still 1.9019

Coppersmith's 1993 modification pairs the rational polynomial `x − m` with a
fan of algebraic polynomials having the same root `m` modulo `N`. A rational
smooth pair can then yield a relation in any field of the fan. Optimizing the
fan size and the smoothness cutoffs gives

```
c_MNFS = ((92 + 26√13)/27)^(1/3) = 1.9018836118648394…
```

The constant is widely reproduced: the 1993 NFS book already quotes
`1.9019`; OEIS A394664 records the decimal expansion; Barbulescu–Pierrot
re-derive the same constant for high-characteristic finite fields and note
that it is exactly Matyukhin's prime-field value. It is **heuristic** and
**general**, but it is **not below 1.90**: the gap is `0.0018836…`.

For context, the repo's r44 single-field line is `1.94314031`, above both
GNFS and MNFS; it is not a sub-`1.90` candidate and does not change the
literature frontier.

No 2020–2026 paper found in this search improves the single-input general
constant below `1.9018836`. The 2026 Fan Factories paper explicitly says that
with no shared precomputation, each integer is factored by MNFS and “a single
integer alone gains nothing.” At the MNFS optimum the sieve and linear
algebra both bind at `1.9019`, while the algebraic-test row is slack at
`1.7768`; this is why cheaper tests, more fields, and standard large-prime
variations do not move the constant. A parallel note in this repository,
[`sub-190-survey.md`](sub-190-survey.md), independently reaches the same
headline and records the same ledger.

The 2026 *complexity formulae* paper by Zhu–Lv–Liu claims a lower bound
`L(1/3, (32/9)^(1/3)) ≈ 1.5263` for NFS and all its variants “under the
current framework.” If that claim is accepted, it leaves plenty of room
between `1.5263` and `1.9019`, but it does not supply a construction. I note
that the excerpt of the proof available in the published appendix proves only
the `L[1/3]` **exponent** (`α_A ≥ 1/3`), not the `1.5263` constant; the
constant lower bound should therefore be treated as claimed rather than
independently verified. In either reading it is a framework theorem, not a
lower bound on all factoring algorithms.

## The batch/factory frontier: the only general-integer claims below 1.90

### Fan Factories (Google DeepMind working paper, 5 Nov 2026)

The paper gives every target integer its own fan of number fields, all fed by
a shared precomputed rational side, and optimizes the per-target exponent for
every precomputation budget. Its table (rounded to four decimals) contains:

| Setting | Previous best | Fan | Gain |
|---|---:|---:|---:|
| Factory, precomp `L[1.9019]` (= MNFS) | `1.9019` | `1.9019` | `0` |
| Factory, precomp `L[1.9100]` | `1.9019` | `1.8586` | `0.0433` |
| Factory, precomp `L[1.9230]` (= one GNFS) | `1.9019` | `1.7929` | `0.1090` |
| Factory, precomp `L[1.9300]` | `1.7877` | `1.7593` | `0.0284` |
| Factory, precomp `L[1.9400]` | `1.7178` | `1.7133` | `0.0045` |
| Batch, `L[0.0213]` integers, no precomp | `1.9019` (MNFS) | `1.8839` | `0.0180` |
| Batch, `L[0.1000]` integers, no precomp | `1.8265` (batch NFS) | `1.8179` | `0.0085` |

The batch theorem is the only statement I found that is simultaneously:

- a **general-integer** algorithm (no special form),
- a per-integer exponent **below 1.90**,
- and **not** an oracle or area–time claim.

But it is explicitly a **batch** statement: the batch size is `L[µ]`
integers, `0 < µ < 0.2785`, with the maximum gain at `µ ≈ 0.0213`. It does not
factor one input faster. The paper’s own summary: “For batches of integers
factored together without precomputation, the exponent per integer improves
by at most 0.018.” The factory mode, which gives `1.7929`, requires a
precomputation about as costly as one GNFS factorization; counting that
precomputation, one key costs more than MNFS, and the paper says the result
“does not threaten deployed cryptosystems” at 2048 bits and above.

Status: working paper, not peer-reviewed; the algebraic identities and exact
feasibility witnesses are machine-checked in Lean 4, but the NFS heuristics H1
(smoothness), H2 (unit-cost RAM), and H3 (square roots) are the standard
unproven assumptions. No fan factory has been implemented.

Two accounting cautions are easy to miss:

- The `1.8839` is a **per-integer** exponent. The total exponent for the
  whole `L[0.0213]` batch is `1.8839 + 0.0213 = 1.9052`, so the total is still
  above `1.90`; the sub-`1.90` statement is about the per-integer share.
- In factory mode, `M = L[µ]` targets cost `max(1.923, 1.7929 + µ)` in
  leading-order exponent terms if the one-GNFS-run precomputation is charged.
  This drops below `1.90` only when `µ > 0.023` (so that `1.923 - µ < 1.90`).
  For one target (`µ = 0`) the all-in cost is `1.923`, worse than MNFS.

### Coppersmith's factorization factory (1993)

Precompute the rational side once for a range of `N` of the same size, at cost
`L[2.0069]`; then factor each further integer at `L[1.6386]` using ECM for
algebraic smoothness. This is non-uniform/batch, not a single-input algorithm,
and the table of `L[1.6386]` survivors is enormous. It remains the optimal
factory with unlimited precomputation; the 2026 fan paper does not lower that
floor.

### Batch NFS (Bernstein–Lange 2014)

A batch-NFS circuit of area `L[1.181]` factors `L^0.5` separate `B`-bit RSA
keys in time `L[1.022]`, for an area–time product of `L[1.704]` per key. This
is a parallel/area–time metric, not a sequential per-input `L_N[1/3,c]`
bound. It is often misquoted as “factoring in `L[1.022]`”; the `1.022` is the
total time for the whole batch, and the per-key sequential cost is not that.

## MNFS variants and multiple-polynomial NFS

There are three different “multiple” ideas in the literature, and they are
often conflated:

1. **Multiple number field sieve (MNFS)** — Coppersmith 1993. Many algebraic
   fields sharing the rational side; constant `1.9019`. This is the only one
   that improves the single-input general constant.
2. **Multiple-polynomial NFS (MPNFS)** — Elkenbracht-Huizing 1996. More than
   two polynomials in the same sieve; experiments show a factor `1.59–1.81`
   speedup in classical sieving, with a theoretical `1.47–1.79`, but no change
   to the `L` exponent or leading constant. Line sieving did not improve.
3. **Multiple-lattice NFS** — Bernstein 1995 / Pollard's lattice sieve. This is
   the special-`q`/lattice-sieve variation; it is a practical relation-
   collection improvement, not a constant improvement.

The MNFS variants that do exist are for discrete logarithms:

- Matyukhin 2003: prime-field DLP, same `1.9019`.
- Barbulescu–Pierrot 2014: high-characteristic DLP `1.9019`; medium-
  characteristic DLP `(2^13/3^6)^(1/3) ≈ 2.24`.
- Pierrot 2015: MNFS with conjugation, medium characteristic `2.156`.
- Sarkar–Singh 2016: further trade-offs in non-prime fields.

None of these gives an integer-factoring constant below `1.9019`. The
medium-characteristic constants `2.156` and `2.24` are not comparable to
`L_N[1/3,c]` for integers; they are for `L_{p^n}` DLP in a different regime.

## Cubic and algebraic sieves

- **Pollard's “factoring with cubic integers”** is an experimental method for
  numbers of the form `x^3 + k` (he used `k = 2` and refactored `F_7`). It is
  an SNFS precursor, special-form only. It is not a general-`N` algorithm.
- **The cubic sieve** is a name used for two special-purpose methods, and
  neither is a general-`N` algorithm:
  - The **prime-field discrete-logarithm** cubic sieve
    (Coppersmith–Odlyzko–Schroeppel, due to Reyneri) requires a solution of
    `X^3 ≡ Y^2 Z (mod p)` with `X,Y,Z` of size `p^α`, `1/3 ≤ α < 1/2`.
    Its heuristic cost is `L_p[1/2, √(2α)]`, best case
    `L_p[1/2, √(2/3) = 0.8165…]`. The Diophantine congruence is not known to
    be solvable for general `p`; it is available for special primes (for
    example, primes close to a cube).
  - The **special-form integer** cubic sieve discussed in the 1993 NFS book
    is quoted there as `L_n[1/3, c']` with `√(2/3) ≤ c' < 1`, but “it applies
    only to numbers of a special form, including Cunningham numbers, and it
    has never proved to be of more than theoretical interest.”
  Any claim that “the cubic sieve” gives a general-integer `L[1/3, c<1.9]`
  algorithm is therefore unsupported.
- **“Algebraic sieve”** in the modern literature usually means NFS itself, or
  a special-`q`/lattice variant. No separate algebraic sieve with a smaller
  general constant was found.

## Higher-dimensional lattice sieves and terminal boxes

- Pollard's lattice sieve and special-`q` sieving are practical relation-
  collection methods. They change constants and memory, not the `L` exponent.
- The 2019 “Higher-dimensional sieving for the NFS algorithms” paper analyzes
  generic sieves in any dimension, demonstrates dimension-4 sieving, and finds
  dimension-6 hard. The 2020–2021 three-dimensional lattice-sieving papers
  improve practical DLP computations (e.g. a 133-bit subgroup in `F_{p^6}`)
  but do not change the asymptotic constant.
- For **integer** NFS, a standard ledger calculation for a `t`-dimensional
  polynomial family gives `(128(t-1)/(9t))^(1/3)`, i.e. `t=2` is optimal at
  `1.9230`; `t=3` gives about `2.1165`, `t=4` about `2.2013`, and
  `t→∞` gives `(128/9)^(1/3) ≈ 2.423`. So “higher-dimensional NFS” in the
  ordinary polynomial-family sense makes the integer constant **worse**, not
  better. This is a model calculation consistent with the standard
  Joux–Lercier–Smart–Vercauteren and Barbulescu–Pierrot analyses, not a new
  published constant.
- The internal “higher-dimensional terminal box” accounting in
  `faster-factoring-landscape.md` gives `1.922999` for `r=2` and
  `6^(1/3) = 1.817121` for `r≥3` under a norm-growth assumption (`ρ=1`) and a
  `g≥1` box guard. This is **not** a published algorithm. The unguarded `r=3`
  value `1.679895` uses a thin box where the point count fails. The
  load-bearing assumption is that the algebraic norm grows with the field
  degree, not the box dimension.
- The natural explicit test of that assumption is now in
  [`terminal-3d-form.md`](terminal-3d-form.md). For the genuine field norm of
  `α = a − bθ − cθ²`, the coefficient scale is `M^((r−1)(1+2H))`, not
  `M^(1+2H)`. The explicit `r=3` form therefore gives
  `(256/27)^(1/3) = 2.116535…` (thin box) or `12^(1/3) = 2.289428…`
  (guarded `g≥1`), both worse than `1.923`. A ternary homogeneous form with
  height `M^(1+2H)` does reproduce `1.679895`/`1.817121`, but it is an
  **accounting object**, not a field norm: it has no prime ideals, no child
  labels and no square certification. A rank-3 lattice that still factors
  through the binary pair `(a,b)` is a 2D box in disguise (at best `1.923`;
  with a 3D guard, `9^(1/3) = 2.080084…`).
- The same number `6^(1/3)` appears in the JNT affine-root oracle as the
  *oracle* constant; it is easy to misattribute. Treat `1.8171` as a blocked
  accounting route, not a literature result and not a current single-input
  candidate.

## Class-group and higher-genus relation sources

- **Lenstra–Pomerance 1992** is the best fully proved general method:
  randomized expected time `L[1/2, 1]`, using imaginary quadratic class
  groups and ambiguous forms. It is a genuine theorem, but its exponent is
  `1/2`, not `1/3`. (Dixon's random-squares method is also proved, at the
  worse `L[1/2, 2√2]`.)
- **Class group and regulator computation** in number fields has `L[1/3]`
  algorithms under GRH/heuristics (Biasse–Fieker; Gélin). That is a different
  problem: computing `Cl(K)` is not factoring `N`. Using class groups as an
  external relation source for NFS would still require a ring homomorphism to
  `Z/N` and a supply of smooth norms; no such sub-`L[1/3]` factoring route is
  known.
- **Higher-genus Jacobians**: Diem's index calculus solves DLP in degree-0
  class groups of high-genus plane curves in
  `L_{q^g}[1/3, (64/9)^(1/3) ≈ 1.923]`; Enge–Gaudry give
  `L[1/3+ε, o(1)]` for low-degree curves. These are finite-field DLP results,
  not integer factoring.
- **HECM** (Lenstra–Pila–Pomerance) uses genus-2 Jacobians in the same way
  ECM uses elliptic curves. It has a proved `L_p[1/2, 2]` factor-finding
  bound, and a rigorous hyperelliptic smoothness test at `L[2/3, c]` is used
  in some analyses. Both are `L[1/2]`-type or worse, not `L[1/3]`.
- A repo-local analysis, [`higher-genus-source.md`](higher-genus-source.md),
  makes the “attached to `N`” requirement precise. No genus attached to `N`
  gives a uniform (worst-case) proved or heuristic `L[1/3,c]` coefficient
  below `1.90`. Fixed-genus `g=2,3` index calculus is polynomial in the group
  size; higher-degree number fields give `L[1/2, √(2(1−1/d))]`; the
  growing-genus Enge–Gaudry–Thomé model gives `(64κ/9)^(1/3)` with
  `κ = deg_X·deg_Y/g > 1`, whose infimum is exactly the GNFS value `1.923`,
  above MNFS `1.9019`.
- Heuristic constants below `1.90` do exist for **unattached auxiliary
  Jacobians** (for example genus 2 over a field of size `exp(Θ(H))`, or the
  EGT route with `Q = N^δ`, `δ < 0.964`). But those price a discrete
  logarithm in the auxiliary group, not the factorization of `N`. Turning one
  into a factoring source requires the missing attachment / norm-windowed
  short-product / sumset-expansion theorems. None is known.
- Conclusion: no sub-`L[1/3]` or `<1.90` integer-factoring route from class
  groups or higher-genus relation sources.

## Function-field-sieve analogues

- The function field sieve is the analogue of NFS for discrete logarithms in
  `F_{q^n}`. In its classical range it has `L[1/3, (32/9)^(1/3) ≈ 1.5263]`;
  small-characteristic refinements reach `L[1/4]` (Joux) and quasi-polynomial
  time (BGJT). Finite-field NFS variants for composite extension degree are
  also below `1.90` — exTNFS `1.7472`, MexTNFS `1.7114`, SexTNFS `1.5263` —
  but they exploit a known characteristic and subfield structure. None of
  these factors integers.
- The structural reason the FFS descent does not transfer to `Z` is the
  absence of a Frobenius/degree-reduction endomorphism over `Z`; the
  function-field “degree” is non-archimedean, while integer size is
  archimedean. This is a heuristic/structural explanation, not a theorem, but
  it is the standard reason no “FFS over `Z`” exists.
- A repo-local transfer analysis, [`ffs-transfer.md`](ffs-transfer.md), makes
  the obstruction quantitative. In the NFS ledger the only knob FFS/SNFS
  changes is the algebraic coefficient-height exponent; writing it as
  `θ/δ` gives the interpolation
  `C(θ) = (32(1+θ)/9)^(1/3)`, with `C(0)=1.526286` (SNFS/FFS) and
  `C(1)=1.922999` (GNFS). To beat `1.90` one needs `θ < 0.92909`, a `7.1%`
  reduction below the generic base-`m` value `θ=1`. No construction is known
  that gives a fixed `θ<1` for general `N`; base-`m` gives `θ=1`, and
  lattice/Minkowski selection only improves the height from `N^(1/d)` to
  `N^(1/(d+1))`, a relative saving `1/(d+1)=o(1)`, hence `θ→1`.
- The NFS itself is the number-field analogue of FFS. Its general constant is
  `1.923`; no FFS analogue gives a general integer algorithm below `1.90`.

## Deterministic and unconditional claims

- **Lenstra–Pomerance 1992**: proved randomized expected `L[1/2, 1]`.
- **Lee–Venkatesan 2018**: explicitly randomized NFS. They prove expected
  `L[1/3, (64/9)^(1/3) ≈ 1.923]` for finding a congruence of squares, and
  extend the analysis to Coppersmith's multiple-polynomial/MNFS variant at
  `L[1/3, 1.90188]`. The final step — recovering a nontrivial factor from the
  congruence — is conditional on a mild character assumption (Conjecture 7.1
  in the paper) for semiprimes `≡ 3 mod 4`. So this is a rigorous analysis of
  the relation phase, not a fully unconditional `L[1/3, 1.90]` factoring
  theorem.
- **Google Cogentic (25 Nov 2026)**: claims an unconditional, zero-error Las
  Vegas algorithm factoring every `N ≥ 2` in worst-case expected
  `L[1/3, 105]` with workspace `L[1/3, 40]`, every factor certified by AKS.
  The paper is AI-generated (Gemini 4-based Cogentic), has no human author
  line, is not peer-reviewed, and the promised Lean 4 formalization was not
  public in the repository at the time of writing. The constant `105` is far
  larger than `1.923`, so even if correct it is a theoretical
  unconditional-exponent result, not a faster factoring algorithm. Its
  companion deterministic paper claims
  `exp(3 (ln N)^(3/4)) = 2^{O(b^{3/4})}` bit operations, which is **not**
  `L[1/3, c]`; it is larger than any `L[1/3, c]` bound.
- **Harvey–Hittmeir** and **Gao et al.** give deterministic `N^{1/5+o(1)}`
  algorithms (Gao et al. improve logarithmic factors). These are still
  exponential in the bit length, not `L[1/3]`.
- **Umans–Wang 2025** conjecture a number-theoretic statement that would
  reduce the deterministic exponent from `1/5` to `1/6`. That is still
  `N^{1/6}`, exponential, not sub-`L[1/3]`.
- No verified deterministic `L[1/3, O(1)]` factoring algorithm exists.

## AI-generated and preprint claims; claims to reject

### Credible but unverified

- **Fan Factories (DeepMind, 2026)**: AI-assisted working paper, algebra
  Lean-checked, standard NFS heuristics unproven, no implementation. The batch
  `1.8839` and factory `1.7929` numbers should be cited with those caveats.
- **Cogentic (Google, 2026)**: AI-generated, `L[1/3, 105]`, unverified. It
  does not improve the constant; it claims a proof of the exponent.
- **One-sided index NFS (Robinson, ePrint 2026/3085, revised 29 Nov 2026)**:
  an AI-generated preprint (the author's IACR note says “predominantly
  AI-generated”) that removes the rational side and uses the equation-order
  index `[O_K : Z[α]]`. Its reported table (summarized in
  [`sub-190-survey.md`](sub-190-survey.md)) is the relevant check: for general
  squarefree `n = pq`, the constructive fixed-`m` height gives `2.201` and
  even the existence floor only gives `1.923`; the `1.526` row is a special
  flat index-form family, and the `1.211` row is a special balanced `p^2 q`
  family where the generator already knows the coarse split. It is not a
  general-`N` improvement below `1.90`, and its sub-`1.526` rows are
  special-form. The preprint is not peer-reviewed; a proof-of-concept
  implementation is reported.
- **Kirchner 2018 “NFS factorization: new hopes”**: a conditional
  special-form construction that would give `(16/9)^(1/3) = 1.211…` if a
  suitable family of number fields existed. The paper explicitly says the
  technique is not proved (even heuristically) to work for a concrete family.
  It is a hope, not a general algorithm.

### Reject or flag

1. **“MNFS has constant 1.526.”** This is false. `1.5263` is the SNFS/FFS
   special-form or finite-field constant. MNFS is `1.9018836`. This error
   appears in an AI-generated “expert knowledge” file
   (`agent-factoring/expert.md`), which says “MNFS floor: c = (32/9)^(1/3) ≈
   1.526 (tight, uniquely determined).” The same file’s high-level statement
   that no classical sub-`L[1/3]` algorithm is known is consistent with the
   literature, but the constant is wrong.
2. **“Affine-root `1.5803` is a factoring algorithm.”** No. It is an
   oracle-assisted `e`-th-root computation with an affine oracle, under
   heuristics H1–H5, and the paper says it was not run at cryptographic size.
   The `1.5803` is the offline+online per-root exponent; it does not recover
   the factorization.
3. **“Rabin affine-padding `1.5263` is general factoring.”** No. It is a
   special oracle/padding model (`e=2`, redundancy-constrained Rabin oracle),
   not a general-`N` algorithm.
4. **“SNFS `1.5263` applies to general `N`.”** No. SNFS requires
   `N = r^e ± s` with small `r,s`.
5. **“Cubic sieve gives general `N` in `L[1/3, c<1.9]`.”** No. The
   prime-field version is a DLP method requiring a special cubic congruence;
   the special-form integer version applies only to Cunningham-like numbers.
   Neither is known for general composite `N`.
6. **“FFS `1.5263` or Joux `L[1/4]` factors integers.”** No. FFS is for
   finite-field DLP; Joux's `L[1/4]` and the BGJT quasi-polynomial algorithm
   are small-characteristic DLP.
7. **“Coppersmith factory `1.6386` is a single-input algorithm.”** No. It is
   non-uniform: `L[2.0069]` precomputation, then `L[1.6386]` per further
   integer.
8. **“Fan factory `1.7929` is a single-input algorithm.”** No. It needs
   precomputation about one GNFS run; one key gains nothing, and the paper
   says so.
9. **“Fan batch `1.8839` is a single-input algorithm.”** No. It is a batch of
   `L[0.0213]` integers; the per-integer exponent is a batch statement.
10. **“Batch NFS factors in `L[1.022]`.”** The `1.022` is the total time for
    `L^0.5` keys in an area–time circuit; the per-key area–time is `1.704`.
11. **Schnorr's 2021 SVP claim.** The preprint claims factoring `N≈2^400` by
    `n=47` and `N≈2^800` by `n=95` in `4.2·10^9` and `8.4·10^10` arithmetic
    operations, and says it “destroys RSA.” Ducas's `SchnorrGate` test found
    `0` factoring relations in `1000` trials at the claimed 400-bit
    parameters; the paper was withdrawn and reposted; the claimed operation
    counts are not reproducible. Treat as refuted/unsupported, not as a
    candidate.
12. **Carella's `O(N^{1/6+ε})` “arithmetic operations” preprint.** It is an
    unrefereed preprint, the bound is in arithmetic operations rather than bit
    operations, and it has not been accepted into the standard deterministic
    factoring literature. Not a verified `L[1/3]` or sub-`L[1/3]` result.
13. **“Cogentic `L[1/3,105]` is faster than GNFS.”** No. `105 ≫ 1.923`; it is
    a theoretical unconditional bound, not a speedup. The deterministic
    companion's `2^{O(b^{3/4})}` is not `L[1/3]`.
14. **“Higher-dimensional box `1.8171` is a general factoring algorithm.”**
    No: the natural explicit `r=3` field norm gives `2.1165`/`2.2894`, worse
    than `1.923`; the `1.8171` number comes from an accounting object with no
    prime ideals or square certification. The number `6^(1/3)` is also the
    JNT affine-oracle constant, not a general NFS constant.
15. **“Class-group/higher-genus `L[1/3]` gives integer factoring.”** No. Those
    are finite-field DLP or class-group computation results; no transfer to
    `Z/N` is known.
16. **“One-sided index NFS gives `1.211` or `1.526` for general `N`.”** No.
    Those rows require special-form families (flat index-form, or a balanced
    `p^2 q` with a known coarse split). The general squarefree rows are
    `2.201` (constructive) and `1.923` (existence floor), so the preprint
    does not improve the general constant. Kirchner's `1.211` is similarly a
    conditional special-form hope, not a general algorithm.

## Near-misses that are not sub-`L[1/3]`

- **Murru–Salvatori 2024**: continued-fraction/quadratic-form factoring in
  `O(exp((3/√8)√(ln N ln ln N))) = L[1/2, 3/√8 ≈ 1.0607]`. This is a
  `L[1/2]` method, not `L[1/3]`; the numerical constant is not comparable to
  `1.90`.
- **Gao et al. 2025**: deterministic `N^{1/5}` with logarithmic improvements;
  still exponential.
- **Stănică 2026**: deterministic `N^{1/5}` with a smaller secondary factor;
  still exponential.
- **Umans–Wang 2025**: conditional deterministic `N^{1/6}`; still exponential.
- **Batch NFS 2014**: `L[1.704]` area–time per key; still a batch/parallel
  metric, not a single-input sequential bound.

## Most credible route below 1.90, and the missing theorem

### If batch/factory is allowed

The most credible route is the **Fan Factories** line, because it is the only
2020–2026 general-integer construction **found in this search** that actually
crosses `1.90`:

- **Batch mode**: `1.8839` per integer for `L[0.0213]` integers, no
  precomputation. This is a genuine below-1.90 per-integer exponent, but only
  for a batch.
- **Factory mode**: `1.7929` per further integer after a precomputation of
  about one GNFS run. This is the strongest per-target constant at that
  precomputation budget; Coppersmith's `1.6386` needs a larger `L[2.0069]`
  budget. The precomputation must be charged, and one key gains nothing.

The missing theorem here is not a parameter optimization; it is a
**single-target version of the fan construction**. The paper's own phase
transition says that without shared precomputation the optimal fan is MNFS,
so a single-input improvement requires a new relation-supply theorem: for one
target, a fan of `V` fields with the same rational side must produce enough
usable relations to beat MNFS's optimized `V`, without a shared table. In
other words, one needs a proof that the batch-mode sharing can be simulated
inside a single target at no asymptotic cost, or a new source of correlated
smoothness across the fan. No such theorem exists in the literature. The
single-input alternatives, if that theorem is not available, are the two
ledger levers in the next subsection.

### If only a single input is allowed

The best published single-input frontier is still **MNFS at `1.9019`**, and
there is no published single-input below `1.90`. At the MNFS optimum the
sieve and linear algebra both bind at `1.9019`, while the algebraic-test row
is slack at `1.7768`. That leaves two concrete single-input levers, both open:

1. **Output-sensitive enumeration of rational-smooth pairs.** If the pairs
   `(a,b)` with `a − bm` smooth could be listed in time close to their number,
   the MNFS program could approach the factory's per-target `1.6386` without
   the factory's precomputation. This is the factory cost model made
   single-input. The obstacle is real: smooth values have density about
   `L[-0.25]` in the sieve box, and no known method enumerates them below the
   cost of scanning the box.
2. **Sparse linear algebra with exponent `ω < 2`.** At the MNFS optimum the
   linear algebra costs `L[2β]`; a sparse `GF(2)` solver with `ω < 2` would
   lower the constant. A model calculation gives roughly `1.86` for `ω` near
   `1.67`. No sub-quadratic sparse solver over `GF(2)` is known;
   Wiedemann/Lanczos is `C^{2+o(1)}`.

A third route is the internal **higher-dimensional terminal box**, but it is
currently **blocked in its natural form**. The accounting gives
`6^(1/3) = 1.817121` for box dimension `r≥3`, but the genuine `r=3` field
norm gives `2.1165`/`2.2894`, and the `1.8171` object is an accounting
object, not a field norm (see [`terminal-3d-form.md`](terminal-3d-form.md)).
To revive it one would need a new theorem:

> **Explicit higher-dimensional terminal form.** Construct, for every
> sufficiently large `N`, an explicit `r≥3` terminal form (a lattice/box
> relation source) whose algebraic norm grows with the field degree, not the
> box dimension, and whose point count in the relevant thin box is sufficient
> to supply the required relations. Prove the norm-growth lemma and the point
> count; then the `r≥3` accounting yields `6^(1/3)` in the single-input model.

This is more speculative than the two ledger levers, and the natural
construction fails the coefficient half of the needed assumption. It should
be treated as a blocked research target, not a result.

### The broader missing theorem

For a genuinely new single-input algorithm below `1.90` (or below
`L[1/3]`), the literature points to one of:

1. **A new relation source** with norm-product exponent below `2/3`, so that
   the NFS trade-off moves below `1.90`; or
2. **A third independent smoothness channel** over `Z`, which would move the
   exponent below `1/3`; or
3. **A proof that the batch/factory precomputation can be internalized** for
   one input without paying its `L[1.923]` or `L[2.007]` cost; or
4. **An output-sensitive rational-smooth-pair enumeration theorem** (lever 1
   above), which is the most concrete form of (3).

None of these is known. The empirical barrier is not a theorem: the only
structural lower bound for NFS variants is the claimed `1.5263`, which leaves
room below `1.90`; but no construction has been found. The most credible
near-term target is the fan/batch line for batch settings; for a single input
it is the output-sensitive enumeration / sparse-LA ledger. The
higher-dimensional terminal form is a third route, currently blocked in its
natural form by the coefficient-growth calculation in `terminal-3d-form.md`.

## References

Primary and near-primary sources checked on 2026-11-30:

1. D. Coppersmith, *Modifications to the Number Field Sieve*, J. Cryptology
   6(3):169–180, 1993. DOI:
   <https://doi.org/10.1007/BF00198464>. Abstract:
   <https://research.ibm.com/publications/modifications-to-the-number-field-sieve>.
2. A. K. Lenstra, H. W. Lenstra Jr., M. S. Manasse, J. M. Pollard, *The Number
   Field Sieve*, 1993, esp. §9 and the `1.9019` constant:
   <https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1993d/art.pdf>.
3. OEIS A394664, decimal expansion of
   `((92+26√13)/27)^(1/3)`:
   <https://oeis.org/A394664>.
4. R. Barbulescu, C. Pierrot, *The multiple number field sieve for medium- and
   high-characteristic finite fields*, LMS J. Comput. Math. 17(A):230–246,
   2014. DOI: <https://doi.org/10.1112/S1461157014000369>. PDF:
   <https://members.loria.fr/CPierrot/papers/MNFS.pdf>.
5. C. Pierrot, *The Multiple Number Field Sieve with Conjugation and
   Generalized Joux–Lercier Methods*, EUROCRYPT 2015:
   <https://ir.cwi.nl/pub/26837/MNFS-CM.pdf>.
6. D. V. Matyukhin, *On asymptotic complexity of computing discrete logarithms
   over GF(p)*, Discrete Math. Appl. 13(1):27–50, 2003:
   <https://www.degruyterbrill.com/document/doi/10.1515/156939203321669546/html>.
7. M. Elkenbracht-Huizing, *A Multiple Polynomial General Number Field
   Sieve*, 1996:
   <https://ir.cwi.nl/pub/2175/2175D.pdf>.
8. D. J. Bernstein, *The Multiple-Lattice Number Field Sieve*, 1995:
   <https://cr.yp.to/papers/mlnfs-19950518-retypeset20220326.pdf>.
9. K. Dvijotham et al., *Fan Factories: Multiple Number Fields in
   Factorization Factories and Batch NFS*, Google DeepMind working paper,
   5 Nov 2026:
   <https://storage.googleapis.com/deepmind-media/papers/Fan_Factories_Multiple_Number_Fields_in_Factorization_Factories_and_Batch_NFS.pdf>.
10. K. Dvijotham et al., *Modular Roots from a Restricted Oracle: Faster
    Affine Roots and a 1024-bit Computation*, Google DeepMind working paper,
    5 Nov 2026:
    <https://storage.googleapis.com/deepmind-media/papers/Faster_Affine_Root_and_a_1024bit%20Computation.pdf>.
11. A.-I. Buzățoiu, D. Maimuț, D. Naccache, *Affine-Padding Rabin-Oracle
    Factoring in `L_n(1/3, (32/9)^(1/3))`*, ePrint 2026/2256:
    <https://eprint.iacr.org/2026/2256>.
12. A. Joux, D. Naccache, E. Thomé, *When e-th Roots Become Easier Than
    Factoring*, ASIACRYPT 2007:
    <https://eprint.iacr.org/2007/424.pdf>.
13. D. J. Bernstein, T. Lange, *Batch NFS*, SAC 2014:
    <https://cr.yp.to/factorization/batchnfs-20141109.pdf>; ePrint 2014/921:
    <https://eprint.iacr.org/2014/921>.
14. T. Kleinjung, J. W. Bos, A. K. Lenstra, *Mersenne Factorization Factory*,
    2014: <https://eprint.iacr.org/2014/653.pdf>.
15. J. D. Lee, R. Venkatesan, *Rigorous analysis of a randomised number field
    sieve*, J. Number Theory 187:92–159, 2018:
    <https://arxiv.org/abs/1805.08873>; DOI:
    <https://doi.org/10.1016/j.jnt.2017.10.019>.
16. A. Le Gluher, P.-J. Spaenlehauer, E. Thomé, *Refined Analysis of the
    Asymptotic Complexity of the Number Field Sieve*, 2021:
    <https://arxiv.org/abs/2007.02730>; ePrint 2020/829:
    <https://eprint.iacr.org/2020/829>.
17. Y. Zhu, C. Lv, J. Liu, *On the complexity formulae of the number field
    sieve and its variants*, Des. Codes Cryptogr. 94:51, 2026:
    <https://link.springer.com/article/10.1007/s10623-025-01788-5>.
18. J. M. Pollard, *Factoring with cubic integers*, in *The Development of the
    Number Field Sieve*, 1993:
    <https://link.springer.com/chapter/10.1007/BFb0091536>.
19. A. Das, C. E. Veni Madhavan, *Performance comparison of linear sieve and
    cubic sieve algorithms for discrete logarithms over prime fields*:
    <https://cse.iitkgp.ac.in/~abhij/publications/ISAAC99.pdf>.
20. C. Diem, *An index calculus algorithm for non-singular plane curves of
    high genus*, 2006:
    <https://cacr.uwaterloo.ca/conferences/2006/ecc2006/diem.pdf>.
21. A. Enge, P. Gaudry, *An L(1/3+ε) Algorithm for the Discrete Logarithm
    Problem for Low Degree Curves*, 2007:
    <https://arxiv.org/pdf/cs/0703032>.
22. H. W. Lenstra Jr., C. Pomerance, *A Rigorous Time Bound for Factoring
    Integers*, J. Amer. Math. Soc. 5(3):483–516, 1992:
    <https://www.ams.org/jams/1992-05-03/S0894-0347-1992-1137100-0.pdf>.
23. J.-F. Biasse, C. Fieker, *An L(1/3) algorithm for ideal class group and
    regulator computation*:
    <http://biasse.myweb.usf.edu/papers/L13.pdf>.
24. A. Gélin, *Reducing the complexity for class group computations using
    small defining polynomials*, 2018:
    <https://arxiv.org/abs/1810.12010>.
25. O. Schirokauer, *The impact of the number field sieve on the discrete
    logarithm problem in finite fields*, 2008:
    <https://library.slmath.org/books/Book44/files/12oliver.pdf>.
26. C. P. Schnorr, *Fast Factoring Integers by SVP Algorithms, corrected*,
    ePrint 2021/933: <https://eprint.iacr.org/2021/933>.
27. L. Ducas, *SchnorrGate: Testing Schnorr's factorization claim in Sage*:
    <https://github.com/lducas/SchnorrGate>.
28. Google Research, *Cogentic research papers* (25 Nov 2026):
    <https://github.com/google-research/google-research/tree/master/cogentic_research_papers>.
    In particular *Unconditional Integer Factorization in Time
    `L_N[1/3,O(1)]`* and *Unconditional Deterministic Subexponential Integer
    Factoring*.
29. MLQ.ai, *Google's Cogentic agent posts six math papers, led by a claimed
    proven L[1/3] bound for factoring integers*, 25 Nov 2026:
    <https://mlq.ai/news/googles-cogentic-agent-posts-six-math-papers-led-by-a-claimed-proven-l13-bound-for-factoring-integers>.
30. *Improved deterministic integer factorization by quadratic-image
    sieving*, arXiv:2611.06580, 2026:
    <https://arxiv.org/abs/2611.06580>.
31. Y. Gao, Y. Feng, H. Hu, Y. Pan, *On Factoring and Power Divisor Problems
    via Rank-3 Lattices and the Second Vector*, ePrint 2025/1004:
    <https://eprint.iacr.org/2025/1004>.
32. C. Umans, S. Wang, *A number-theoretic conjecture implying faster
    algorithms for polynomial factorization and integer factorization*,
    arXiv:2511.10851, 2025:
    <https://arxiv.org/abs/2511.10851>.
33. N. Murru, G. Salvatori, *Integer Factorization via Continued Fractions and
    Quadratic Forms*, arXiv:2409.03486, 2024/2025:
    <https://arxiv.org/abs/2409.03486>.
34. A. Pascadi, *On the exponents of distribution of primes and smooth
    numbers*, arXiv:2505.00653, 2025:
    <https://arxiv.org/abs/2505.00653>; *Smooth numbers in arithmetic
    progressions to large moduli*, Compositio Math. 161:1923–1974, 2025:
    <https://doi.org/10.1112/S0010437X2500747X>.
35. AI-generated “expert knowledge” file with the erroneous “MNFS floor
    `1.526`” claim:
    <https://github.com/iliazintchenko/agent-factoring/blob/master/expert.md>.
36. *Higher-dimensional sieving for the number field sieve algorithms*,
    2019: <https://doi.org/10.2140/obs.2019.2.275>.
37. *Lattice Sieving in Three Dimensions for Discrete Log in Medium
    Characteristic*, 2021: <https://doi.org/10.1515/jmc-2020-0008>.
38. *A New Angle on Lattice Sieving for the Number Field Sieve*,
    arXiv:2001.10860: <https://arxiv.org/abs/2001.10860>.
39. O. Robinson, *An Index-Based Number Field Sieve for Integer
    Factorization*, ePrint 2026/3085, revised 29 Nov 2026:
    <https://eprint.iacr.org/2026/3085>. The IACR note designates the work
    as predominantly AI-generated.
40. P. Kirchner, *NFS factorization: new hopes*, Prikl. Diskr. Mat. Suppl.
    11 (2018), 25–30: <https://mathnet.ru/eng/pdma386>.
41. H. W. Lenstra Jr., J. Pila, C. Pomerance, *A hyperelliptic smoothness
    test I*: <https://cr.yp.to/bib/1993/lenstra-hecm.pdf>.
42. This repository's parallel survey, with the same headline and the
    ledger details:
    [`sub-190-survey.md`](sub-190-survey.md).
43. This repository's explicit 3D terminal-form check, showing that the
    natural field norm fails the `M^(1+2H)` coefficient assumption:
    [`terminal-3d-form.md`](terminal-3d-form.md).
44. This repository's FFS-transfer analysis, with the
    `(32(1+θ)/9)^(1/3)` interpolation and the `θ<0.92909` threshold:
    [`ffs-transfer.md`](ffs-transfer.md).
45. This repository's higher-genus attachment analysis, including the
    attached/unattached distinction and the EGT `(64κ/9)^(1/3)` constant:
    [`higher-genus-source.md`](higher-genus-source.md).

## Notes on constants

Recomputed for this note:

```
(64/9)^(1/3)                    = 1.922999427077…
((92+26√13)/27)^(1/3)          = 1.901883611865…
(32/9)^(1/3)                    = 1.526285656738…
(16/9)^(1/3)                    = 1.211414…
6^(1/3)                         = 1.817120592832…
(256/27)^(1/3)                  = 2.116535…
12^(1/3)                        = 2.289428…
9^(1/3)                         = 2.080084…
(2401/324)^(1/3)                = 1.949615863597…
1.901883611865 − 0.0180         = 1.883883611865…
1.883883611865 + 0.0213         = 1.905183611865…
```

The MNFS value is above `1.90` by `0.0018836…`; the Fan batch value is the
MNFS value minus the paper's maximum batch gain `0.0180`, rounded to
`1.8839`.
