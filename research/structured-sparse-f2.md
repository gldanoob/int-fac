# Structured sparse `F_2` linear algebra on the NFS/MNFS relation matrix

**Status.** This is a structural analysis of the dependency-finder step, not a
new factoring algorithm and not a proved lower bound. The NFS inputs are the
heuristics H0–H4 of `plain-mnfs-algorithm.md`; the solver question is
assumption (S) of `sparse-la-lever.md`. The ledger row is quoted, not
re-derived.

The question is narrower than "is there a sub-quadratic sparse `F_2` solver?"
It is: **does the specific NFS/MNFS relation matrix have exploitable structure
that a general sparse solver cannot see, and does that structure give
`ω_s < 1.98723` (or the `5/3` floor)?**

The answer of this note is no for every known technique, and the obstruction
is structural rather than a matter of constants:

- The only exact structure is a **bordered block-diagonal** matrix
  `M = [Q | A]`, with `A = diag(A_1,…,A_k)` the fan's algebraic blocks and
  `Q` the shared rational block.
- Eliminating the algebraic blocks is cheap in the exponent (`β+γ`, which is
  below `2β`), but it leaves a **dense rational Schur complement of dimension
  `L[β]`**. Materialising it costs `L[2β]` memory; solving it costs `L[3β]`
  by dense elimination or `L[ω_dβ]` by fast dense MM, both above `L[2β]`
  (and the current `ω_d>2` makes the latter worse than `2β`). The border is
  not optional: the algebraic equations alone do not give a square
  congruence.
- Every other route sees a random-like **expander**: the incidence graph has
  treewidth `Θ(n)` w.h.p., the column degrees are heavy-tailed
  (`d_p ≈ R/p`, so `p=2` alone forces `Θ(n²)` fill), and there is no small
  separator, band, low displacement rank, or tensor/convolution structure.
- Consequently the best known exponent on this ensemble is `ω_s = 2`
  (Wiedemann/block Wiedemann/Lanczos). Sparse Gaussian elimination and nested
  dissection are worse (`n³`, or `n^{ω_d}` with dense fast MM), and structured
  elimination has no exponent bound. No known method reaches even
  `ω_s = 2-ε`.

The `1.98723` threshold and the `5/3` floor remain conditional model outputs.
There is no known or proved sparse `F_2` solver with `ω_s < 2`, on NFS matrices
or on general sparse matrices.

---

## 0. Summary table

The exponents below are on the NFS matrix ensemble of §2, not worst-case
general sparse matrices. "Reaches `<1.98723`?" means: does the method, with its
proved or standard heuristic cost on this ensemble, give a ledger exponent
`ω_s < 1.98723`?

| Method | Time on the NFS matrix | Memory | `ω_s` | Reaches `<1.98723`? | Status |
|---|---|---:|---:|---|---|
| Wiedemann (1986) | `n·nnz = n^{2+o(1)}` | `n^{1+o(1)}` | `2` | no | proved randomized |
| Block Wiedemann (1994) | `n·nnz = n^{2+o(1)}` | `nb+nnz` | `2` | no | proved randomized |
| Block Lanczos (1995) | `n·nnz = n^{2+o(1)}` | `nb+nnz` | `2` | no | proved randomized |
| Thomé fast linear generator | krylov `n^{2+o(1)}`; lingen lowered | `n^{1+o(1)}` | `2` | no | proved; removes a lower-order term |
| Sparse Gaussian elimination | fill `Θ(n²)`; `n³` (or `n^{ω_d}`) | `Θ(n²)` | `3` (or `ω_d`) | no | fill-dependent |
| Nested dissection / separators | fill `Θ(n²)`; `n³` (or `n^{ω_d}`) | `Θ(n²)` | `3` (or `ω_d`) | no | separator `Θ(n)` |
| Structured Gaussian elimination | no exponent bound; constant-factor | `Θ(n²)` in the worst case | no bound; `≥2` | no | practical, heuristic |
| Toeplitz-like / low displacement rank | `n log² n` *if* rank `O(1)` | `n^{1+o(1)}` | `1` (when applicable) | not applicable | no such representation |
| Nearly-sparse / dense-column variant | `n^{2+o(1)}` | `n^{1+o(1)}` | `2` | no | proved for its model |
| Dense fast MM (`ω_d`) | `n^{ω_d}` + `n²` densify | `Θ(n²)` | `ω_d` (time); `2` (memory) | no | `ω_d>2`; memory pins `2β` |
| Fan/block elimination | algebraic blocks `n^{β+γ}`, border `n^{2β}` | `Θ(n²)` | `≥max(2,ω_d)` (border) | no | this note, §5 |
| **Hypothetical structured solver** | `n^{ω_s}` | `n^{1+o(1)}` | `<2` | would | **not known/proved** |

The rest of the note justifies the entries and states exactly what is missing.

---

## 1. The ledger row and the two thresholds

Write `H = (log N)^{1/3}(log log N)^{2/3}` and `D = (log N/log log N)^{1/3}`,
so `H = D log log N = L_N[o(1)]` relative to the `L[1/3]` scale, and a
coefficient `c` means `exp((c+o(1))H) = L_N[1/3,c]`. The MNFS parameters are
`d = δD`, sieve box `A = L[α]`, rational cutoff `B_1 = L[β]`, per-field
algebraic cutoff `B_2 = L[γ]`, number of fields `k = L[η]`, with
`η = β-γ` and `0 < γ ≤ β ≤ 2α`. The matrix column count and the dependency
row are

\[
n = \pi(B_1) + k\,\pi(B_2) = L[\beta],
\qquad
R_{\rm LA} = \omega_s\beta, \tag{1.1}
\]

where `ω_s` is the exponent of the dependency finder on an
`n = L[β]`-dimensional matrix. The full ledger is the min–max of the scan,
the algebraic test, and (1.1) under the supply constraint; this note uses the
values from `sparse-la-lever.md`:

\[
C_{\rm MNFS}(2) = 1.9018836\ldots,\qquad
C_{\rm MNFS}(1.9872302\ldots) = 1.9000000\ldots,
\qquad
C_{\rm MNFS}(5/3) = 1.8595360\ldots. \tag{1.2}
\]

The interval for beating `1.90` is

\[
1.4781238\ldots < \omega_s < 1.9872302\ldots, \tag{1.3}
\]

and the `5/3` value is the **floor of the curve**, not the threshold:

\[
C_{\rm MNFS}(5/3) = \left(\frac{2(5/3)^5}{9(2/3)^2}\right)^{1/3}
= \left(\frac{3125}{486}\right)^{1/3}
= 1.85953597\ldots. \tag{1.4}
\]

At `ω_s = 5/3` all three ledger rows (sieve, linear algebra, algebraic test)
tie; below `5/3` the test row binds and the constant rises again. Thus `5/3`
is not a barrier that a solver must beat; it is the point where the ledger's
other rows stop being slack.

Two consequences matter for the solver question.

1. **The target is any `ω_s < 1.98723`, not `5/3`.** A hypothetical solver
   with `ω_s = 1.98` already suffices for `<1.90`; `ω_s = 1.9` gives
   `1.8870`; `ω_s = 1.8` gives `1.8719`; `5/3` only buys the last `0.028`
   above the floor. The most useful result would be a tiny improvement over
   Wiedemann, not a `5/3` solver.
2. **The row is a *sparse* row.** A dense `n^{ω_d}` algorithm does not lower
   (1.1): the matrix has `n²` entries to materialise and the ledger charges
   memory. The rest of this note is about whether the *specific* sparsity and
   block structure of the NFS matrix can produce a sparse solver with
   `ω_s < 2`.

---

## 2. The matrix model

### 2.1 Dimensions, rows, and the factor-two surplus

The relation matrix is `M ∈ F_2^{R×n}`, with one row per relation and one
column per prime or prime ideal. At the exact optimum of
`plain-mnfs-algorithm.md` §9.4 the supply is short by a factor two:

\[
R = e^{(\beta+o(1))H},\qquad
n = 2e^{(\beta+o(1))H} = e^{(\beta+o(1))H}. \tag{2.1}
\]

Here the two blocks are the rational primes and the algebraic prime ideals,
and `β` is the column exponent of §1; at the optimum of the plain note its
`r` (rational cutoff) and `c` (column exponent) both equal this `β`. The
repair increases the sieve box by `(\log 2+\delta_0)/(2H)`, so that

\[
R = (1+\varepsilon)n,\qquad \varepsilon = e^{\delta_0}-1 > 0, \tag{2.2}
\]

with `ε` a fixed positive constant (or `ε = o(1)` with `ε n → ∞`). The
constant `ε` is the surplus that produces a kernel; it is `L[o(1)]` and does
not affect any exponent. All statements below are to leading exponential
order; factors such as `βH`, `log B_1`, and the constants `2` and `1+ε` are
`L[o(1)]`.

At the optimum `γ = a` (the per-field algebraic cutoff), so the two blocks
have the same exponent `β`:

\[
n_R = \pi(B_1) = L[\beta],\qquad
n_{A,j} = \pi(B_2) = L[\gamma],\qquad
k = L[\eta],\qquad
n_A = k\,n_{A,j} = L[\eta+\gamma] = L[\beta]. \tag{2.3}
\]

The number of rows per field is

\[
R_j = \frac{R}{k} = 2(1+\varepsilon)\,L[\gamma], \tag{2.4}
\]

because `R = (1+\varepsilon)(n_R+n_A)`, `n_R/k = L[\beta-\eta] = L[\gamma]`,
and `n_A/k = n_{A,j} = L[\gamma]`. Thus each algebraic block `A_j` has about
twice as many rows as columns, up to the `1+ε` surplus.

### 2.2 Row degrees

A relation is a pair `(a,b)` whose rational norm `a-bm` is `B_1`-smooth and
whose algebraic norm in one fan field is `B_2`-smooth. A smooth norm of size
`L[2/3,s]` has

\[
\frac{\log X}{\log B} = \frac{s}{\beta}D = L[o(1)] \tag{2.5}
\]

prime factors, because `D = L[o(1)]`. Hence the row weight is

\[
w = L[o(1)],\qquad
\operatorname{nnz}(M) = R\,w = n^{1+o(1)}. \tag{2.6}
\]

The same calculation applies separately to the rational and algebraic parts:
`w_R = L[o(1)]` rational entries and `w_A = L[o(1)]` algebraic entries per
row.

### 2.3 Column degrees and the heavy tail

For a rational prime `p ≤ B_1`, the condition `p | a-bm` is the congruence
`a ≡ bm (mod p)`. Under the standard equidistribution heuristic for sieve
values (H1 of the notes), the number of relations divisible by `p` is

\[
d_p \approx \frac{R}{p}, \tag{2.7}
\]

independently across `p` to leading order. This has three consequences.

1. **Heavy columns.** `d_2 ≈ R/2`, `d_3 ≈ R/3`, …, so the matrix has
   `L[β]` columns of degree `L[β]` (up to `log` factors).
2. **Power-law count.** The number of rational columns with `d_p ≥ t` is
   about `R/(t log R)`, so the degree distribution is Zipf-like with exponent
   one in the count. The maximum degree is `R/2 = L[β]`.
3. **Second moment.** The sum of squared column degrees is

   \[
   \sum_{p\le B_1} d_p^2 \approx R^2 \sum_{p\le B_1}\frac1{p^2}
   = \Theta(R^2) = L[2\beta], \tag{2.8}
   \]

   dominated by `p=2,3,5,\ldots`. This is the source of the quadratic
   fill-in discussed in §4.

The *average* degree is `nnz/n = n^{o(1)}`, so the matrix is sparse; the
distribution is just extremely unequal. Primes `p > R` have `d_p < 1`;
those columns are empty or singletons and are removed by the filtering step.
Filtering changes the counts by `L[o(1)]` factors (a log or constant factor in
the count), not by an exponent: the remaining 2-core still has `L[β]` columns
and `L[β]` rows (the algebraic block alone supplies `L[β]` columns).

The algebraic columns have the analogous divisor distribution inside each
block: `A_j` is a sparse `2(1+ε)L[γ] × L[γ]` matrix with row weight
`w_A = L[o(1)]`, so its column degrees are Poisson-like with mean
`w_A = L[o(1)]` (no heavy tail within a block). The heavy tail is a rational
phenomenon, driven by the small primes.

The sign, unit, and quadratic-character columns are `L[o(1)]` columns of
degree `R` (dense). They add only `R·L[o(1)] = n^{1+o(1)}` nonzeros, so they
do not change `nnz`, but they are the extreme case of the heavy-column
problem: eliminating one of them creates a clique on all `R` rows.

### 2.4 The block structure

Order the columns as rational columns first, then the `k` algebraic blocks.
The matrix is **bordered block-diagonal**:

\[
M=
\begin{pmatrix}
Q_1 & A_1 & 0 & \cdots & 0\\
Q_2 & 0 & A_2 & \cdots & 0\\
\vdots & \vdots & & \ddots & \vdots\\
Q_k & 0 & 0 & \cdots & A_k
\end{pmatrix}, \tag{2.9}
\]

where `Q_j` is the `R_j × n_R` rational block of field `j` (so `Q_j` has
`R_j` rows) and `A_j` is its `R_j × n_{A,j}` algebraic block. Each row touches the rational columns and
exactly one algebraic block. The rational columns are a **vertex separator**
of size `n_R = L[β]` between the algebraic blocks.

There is no band structure. Ordering primes by size, or relations by `(a,b)`,
does not localise the nonzeros: a relation's primes are spread over the whole
factor base, and two relations share a prime when
`a b' ≡ a' b (mod p)`, which is a global congruence, not a band condition.
The only exact structure is (2.9).

### 2.5 The ensemble H-M

For the analysis below, model the matrix as the incidence matrix of a random
bipartite graph with the following properties. This is the "H-M" model; it is
the matrix-side counterpart of H1–H3 of the NFS notes.

**(M1) Dimensions.** `n = e^{(β+o(1))H}` columns, `R = (1+ε)n` rows, with the
partition (2.3) into a rational block and `k` algebraic blocks.

**(M2) Rows.** Each row independently chooses a field `j` (according to the
fan), has `w_R = L[o(1)]` independent rational entries with the divisor
distribution, and `w_A = L[o(1)]` algebraic entries in block `j`. Rows in
different fields are independent; the rational coordinates are shared.

**(M3) Columns.** Rational column `p` has degree `d_p ≈ R/p`, independently
across `p`; algebraic columns in block `j` have the divisor distribution of
`A_j`. The sign/character columns have degree `R`.

**(M4) Rank.** `rank(M) = n - O(1)`. The **left** kernel of `M` (the space of
relation dependencies, `ker M^T`) has dimension `R-n+O(1) = εn+O(1)`. A
random dependency yields a nontrivial square congruence with constant
probability (H3).

**(M5) Expansion.** The incidence graph has edge expansion `Ω(1)` on balanced
sets, and treewidth `Θ(n)`.

Status of H-M:

| Part | Status |
|---|---|
| (M1) dimensions | follows from the ledger counting and the factor-two repair |
| (M2)–(M3) divisor/degree distributions | heuristic (equidistribution of sieve values; H1) |
| (M4) rank and fruitfulness | heuristic (H3); proved only for random matrix models |
| (M5) expansion and treewidth | proved for the idealized random graph models (random regular, `G(n,p)` above the connectivity threshold); heuristic for the actual NFS matrix |

The distinction matters: the *degree sequence* (2.7)–(2.8) is a consequence of
the sieve/equidistribution heuristics, and the *expanderness* (M5) is the only
part that is transferred from random graph theory rather than proved for the
arithmetic matrix. Sections 4 and 5 state which conclusions depend on which.

### 2.6 What "solving on NFS matrices" means

The NFS dependency is a vector `v ∈ F_2^R`, `v ≠ 0`, with

\[
M^T v = 0, \tag{2.10}
\]

i.e., a linear combination of the **rows** that vanishes on every column. A
solver must output such a `v`; the square-root extraction then uses the
selected relations. The cost model is the one of assumption (S) of
`sparse-la-lever.md`:

> time `n^{ω_s+o(1)}` bit operations, memory `n^{1+o(1)}` bits, success
> probability `1-1/n`, on the NFS matrix ensemble.

The matrix is given explicitly in sparse form, not through a matvec oracle.
Krylov algorithms use only matvecs, but a structured solver is allowed to
inspect the pattern and entries. This is important for lower bounds: the
black-box lower bounds of §3.4 do not automatically apply to pattern-aware
algorithms.

---

## 3. Krylov methods

### 3.1 Wiedemann

Wiedemann's algorithm computes the minimal polynomial of the square operator
`M^T M` (or `M M^T`) from `O(n)` terms of the scalar sequence
`u^T (M^T M)^i v`, and extracts a kernel vector. It uses `Θ(n)`
matrix–vector products, each of cost `nnz(M)`, and `O(n+nnz)` memory:

\[
T_W = O(n\cdot \operatorname{nnz}(M)) = n^{2+o(1)},\qquad
S_W = O(n+\operatorname{nnz}) = n^{1+o(1)}. \tag{3.1}
\]

Thus `ω_s = 2` on the NFS matrix, for every `β` and every ledger
re-optimisation. The algorithm is randomized (the projections `u,v` must be
generic) and works over any field; over `F_2` it is usually run in block form
to obtain enough independent kernel vectors.

For the rectangular matrix `M` of (2.10), apply Wiedemann to `M^T M` (an
`R×R` matrix of rank `n`) or use block Wiedemann directly on `M^T`. The
minimal polynomial of `M^T M` has degree at most `n+1`, and each product
`M^T M x` costs `2 nnz(M)`, so the exponent remains `2`.

### 3.2 Block Wiedemann and block Lanczos

For a square operator (for example `M^T M`), Coppersmith's block Wiedemann
uses blocks `U, V ∈ F_2^{n×b}` and computes the sequence of `b×b` matrices
`U^T (M^T M)^i V`. The number of matrix–vector products is

\[
(1+\varepsilon_{\rm BW})\,n + O(1) \tag{3.2}
\]

where `\varepsilon_{\rm BW}>0` is the block-Wiedemann overhead (unrelated to
the factor-two surplus `\varepsilon` of §2.1); Coppersmith 1994 and
Kaltofen–Saunders 1991. The total work is still
`n\cdot nnz = n^{2+o(1)}`. The block size `b` reduces the number of
*sequential* steps to about `n/b`, improves parallelism and word packing
(32 or 64 bits at a time over `F_2`), and improves the success probability;
it does **not** reduce the total number of scalar matvecs below `n(1+o(1))`.
Montgomery's block Lanczos has the same exponent.

The linear-generator (lingen) step is the only place where a sub-quadratic
algorithm exists: Thomé (2002) and the Giorgi–Jeannerod–Villard algorithms
reduce the `O(n²)` arithmetic of the generator to
`O(n^{ω-1}b)` or `O(M(n)\log n)`. This removes a lower-order term only: the
krylov stage `n\cdot nnz` is still `n^{2+o(1)}`, and the total exponent is
`2`. In the NFS regime `nnz = n^{1+o(1)}`, so both `n·nnz` and the naive
`n²` lingen term are `n^{2+o(1)}`; the improvement is in the `o(1)` and the
constant, not in `ω_s`.

### 3.3 Why the huge kernel does not help

The NFS matrix has left nullity `εn = Θ(n)` (M4). One might hope that a large
left kernel makes a dependency easy to find. It does not, for two reasons.

- **Krylov length.** Block Wiedemann with block size `b` can compute `b`
  left-kernel vectors in about `n/b` block steps; each block step costs `b`
  matvecs, so the total is `n` matvecs regardless of `b`. To get a basis of
  the whole left kernel one needs `b = Θ(n)`, and then the lingen step costs
  `n^{ω-1}·n = n^{ω}` or `n²`; but even for one vector the matvec stage is
  `n²`.
- **Random left kernel.** Under (M4) the left kernel is a random subspace of
  dimension `εn`. A random nonzero vector in it has Hamming weight `Θ(n)`
  (the Gilbert–Varshamov bound for a random code of positive rate). There is
  no sparse dependency to find by combinatorial search. The dependency is as
  dense as a generic left-kernel vector.

So the large left nullity is a *rank* statement, not an algorithmic shortcut.

### 3.4 Lower bounds in the matvec model

Within the black-box/matvec model, `ω_s = 2` is optimal up to constants:

- Computing the minimal polynomial of a generic matrix requires `Ω(n)`
  matvecs, because the Krylov space has dimension `n` w.h.p. and the minimal
  polynomial has degree `n-o(n)`.
- For one-sided algorithms (no transpose), recent lower bounds for real
  linear systems show that `n` matvecs are necessary to solve to accuracy
  `O(1/\sqrt n)` even for perfectly conditioned matrices (Dereziński–Epperly–
  Meyer, 2026). The `F_2` analogue is the standard Krylov-degree argument.
- Block Wiedemann's `(1+\varepsilon_{\rm BW})n` is the best known matvec count;
  no algorithm is known with `n^{1-\delta}` matvecs for a generic sparse
  matrix.

These are lower bounds for algorithms that access `M` only through matvecs.
They do **not** rule out a pattern-aware algorithm that reads the sparse
matrix and exploits its structure. That is the only remaining route, and
Sections 4–6 examine it.

---

## 4. Elimination methods and separators

### 4.1 Sparse Gaussian elimination

Sparse Gaussian elimination chooses pivots and updates the remaining matrix.
In graph terms, eliminating a vertex creates a clique among its current
neighbours; the cost is the sum of squares of the elimination degrees, and the
fill is the number of new edges. The minimum fill is NP-hard to compute
(Yannakakis 1981), but its asymptotics are governed by separators.

On the NFS matrix the fill is quadratic:

\[
\text{fill} = \Theta(n^2),\qquad
\text{work} = \Theta(n^3)\ \text{(or }n^{\omega_d}\text{ with dense MM)},
\qquad
\text{memory} = \Theta(n^2). \tag{4.1}
\]

There are two independent ways to see the `Θ(n²)` fill.

**(a) Heavy columns.** Eliminating the column `p=2` (degree `R/2`) creates a
clique on its `R/2` neighbouring rows, i.e. about `R²/8` fill edges. The
columns `p=3,5,…` contribute further cliques. Summing the second moment
(2.8),

\[
\sum_{p\le B_1}\binom{d_p}{2}
\approx \frac12\sum_{p\le B_1}\left(\frac{R}{p}\right)^2
= \Theta(R^2) = \Theta(n^2). \tag{4.2}
\]

This is a direct, arithmetic consequence of the small primes; it does not
need the expander model. The dense sign/character columns make it even
worse: one such column alone creates `Θ(R²)` fill.

**(b) Treewidth.** The incidence graph is a random-like expander. Under (M5)
its treewidth is `Θ(n)`. In any elimination order the filled graph is
chordal and contains a clique of size `Θ(n)`; since the original graph has
only `n^{1+o(1)}` edges, at least `Θ(n²)` of the clique's pairs are fill
edges. Hence the minimum fill is `Ω(n²)`, and the bound is tight up to
constants.

Both arguments give the same exponent. The practical "structured Gaussian
elimination" of §4.4 is a constant-factor optimisation of (4.1), not an
exponent improvement.

### 4.2 Nested dissection and graph separators

For a graph with a balanced vertex separator of size `s = n^{\alpha}`, nested
dissection gives fill `O(sn) = n^{1+\alpha}` and work

\[
W(n) = n^{\max(1,3\alpha)}
\quad\text{(or } n^{\max(1,\omega_d\alpha)}\text{ with fast MM)}, \tag{4.3}
\]

because the dense elimination of a separator front of size `n^{\alpha}` costs
`n^{3\alpha}` (or `n^{\omega_d\alpha}`). The NFS incidence graph has

\[
s = \Theta(n),\qquad \alpha=1, \tag{4.4}
\]

because it is an expander (M5): an expander has no balanced separator smaller
than a constant fraction of `n`. Substituting `s=Θ(n)` gives fill `Θ(n²)`
and work `Θ(n³)` (or `n^{ω_d}`), the same as (4.1).

The contrast with structured graphs is the point:

| Graph family | Separator `s` | Factorization work | `ω_s` |
|---|---:|---:|---:|
| path / tree | `O(1)` | `O(n)` | `1` |
| 2D grid / planar | `O(\sqrt n)` | `O(n^{3/2})` | `3/2` |
| 3D mesh | `O(n^{2/3})` | `O(n²)` | `2` |
| **NFS incidence graph** | `Θ(n)` | `Θ(n³)` (or `n^{ω_d}`) | `3` (or `ω_d`) |

A separator of size `n^{\alpha}` gives `ω_s = max(1,3\alpha)` (or
`max(1,\omega_d\alpha)`). To beat `1.987` one needs `\alpha < 0.6623`, i.e. a
separator smaller than `n^{0.6623}`; the `5/3` floor needs
`\alpha \le 5/9 = 0.5556`. The NFS graph has `\alpha=1`, so the separator
route is `n³` (or `n^{ω_d}`), worse than Wiedemann's `n²`. This also explains
why a 3D mesh, with separator `n^{2/3}`, is only borderline `ω_s=2` and does
not give a sub-quadratic solve. In this language, the `5/3` ledger floor is
the value a hypothetical separator of size `n^{5/9}` would give; there is no
reason for the NFS graph to have such a separator. The NFS graph does not have such separators:
the rational block is a separator of size `n_R = L[β]` (a constant fraction
of `n`), and the algebraic blocks are themselves random-like expanders with
linear treewidth.

The random-graph facts used here are standard: `G(n,p)` with `p = c/n`,
`c>1`, has linear treewidth w.h.p.; random `d`-regular graphs with `d≥3` have
linear treewidth w.h.p. (the same random-graph results also give linear
tree-depth); both follow from constant edge expansion and the
separator/treewidth equivalence. The NFS matrix is not exactly random regular,
but its row degrees are `w = n^{o(1)}` and its column degrees are bounded
below by the heavy tail; the same expansion argument applies under (M5).

In fact, the **rational block alone** already forces the bound. It is an
`R × n_R` sparse random-like matrix with row degree `w_R = L[o(1)]` and
`n_R = L[β]`; its average degree is `≈ w_R ≥ 3` for large `N`, so its
incidence graph has linear treewidth `Ω(n_R) = Ω(n)`. Since it is an induced
subgraph of `M`, `tw(M) = Ω(n)` even before the algebraic blocks are
considered. This is the cleanest form of the fill obstruction: the fan's
blocks cannot be the whole story, because the shared rational side is itself
an expander.

### 4.3 Why the power-law column degrees do not help

It is tempting to think that the heavy columns are an asset: a column of
degree `R/2` touches half the rows, so maybe it can be used to split the
problem. In elimination it does the opposite: eliminating it creates a
clique on half the rows, which is `Θ(n²)` fill. Keeping it (not eliminating
it) is also not free: it is a dense constraint that couples all rows, and the
remaining system has a dense row/column of length `R`.

The low-degree columns are not an asset either: they are removed by
filtering, and the 2-core that remains still has `L[β]` columns and `L[β]`
rows, with average degree `n^{o(1)}`. Peeling singletons changes the exponent
by at most `o(1)`, not by a constant.

### 4.4 Structured Gaussian elimination (SGE)

The practical NFS pipeline (LaMacchia–Odlyzko 1991; Cavallar 2000; Bouillaguet–
Delaplace 2016; the CADO-NFS merge step) first removes duplicate relations,
singletons, and low-weight columns, then performs a partial elimination that
keeps a set of "heavy" columns to the end:

\[
M \;\longrightarrow\; \begin{pmatrix} U & V \\ 0 & S \end{pmatrix}, \tag{4.5}
\]

where `U` is triangular and `S` is a smaller, denser Schur complement. The
iterative solver (block Lanczos/Wiedemann) is then run on `S`. This is a
constant-factor optimisation: it reduces the dimension by a constant fraction
and the density by a constant factor, but the core `S` is still
`L[β]`-dimensional and the solve is still `n^{2+o(1)}`. The worst-case size
of the heavy set is `h ≈ n`; no useful general upper bound on `h` is known
(the structured-elimination literature states this explicitly). It is not a
sub-quadratic algorithm.

The *dense-column* variant of Pierrot ("nearly sparse linear algebra")
handles `d` dense columns at cost `O(\lambda n^2) + \tilde O(\max(c,d)^{\omega-1}n)`
for block size `c`. In NFS the number of dense sign/character columns is
`L[o(1)]`, so `d = n^{o(1)}` and the exponent remains `2`. It does not help.

---

## 5. The fan/block structure: the one exact structure, and why it fails

This is the part specific to MNFS, and it closes the "block-aware solver"
hypothesis left open in `sparse-la-lever.md` §2.3. The fan gives `k`
algebraic blocks coupled by a shared rational block. Does eliminating the
blocks give a sub-quadratic solver? The answer is no: the blocks are cheap,
but the shared border is a dense `L[β]`-dimensional system and restores the
`2β` row.

### 5.1 The optimistic block-only count

Each algebraic block `A_j` is a sparse `R_j × n_{A,j}` matrix with
`R_j = 2(1+\varepsilon)n_{A,j}` and `nnz(A_j) = n_{A,j}^{1+o(1)}`. Finding a
kernel vector of `A_j^T` by Wiedemann costs

\[
R_j\cdot \operatorname{nnz}(A_j) = n_{A,j}^{2+o(1)} = L[2\gamma]. \tag{5.1}
\]

There are `k = L[\eta]` blocks, so the aggregate block stage is

\[
L[\eta+2\gamma] = L[\beta+\gamma] = L[(1+t)\beta],\qquad t=\gamma/\beta. \tag{5.2}
\]

At the `ω_s=2` optimum `t = 0.8685`, so `β+γ = 1.8685β < 2β`. This looks
like a genuine improvement: the LA row would drop from `2β` to `1.8685β`.
It is not real, for the reasons in §5.2–§5.4.

### 5.2 The rational border is dense and `L[β]`-dimensional

A vector `v` in the left kernel of `M` must satisfy both

\[
A^T v = 0 \quad\text{(all algebraic columns)},\qquad
Q^T v = 0 \quad\text{(all rational columns)}. \tag{5.3}
\]

The algebraic condition is block-diagonal: `v_j ∈ ker(A_j^T)`, a space of
dimension

\[
d_j = R_j-n_{A,j} = (1+2\varepsilon)n_{A,j} = L[\gamma], \tag{5.4}
\]

assuming the generic full-column-rank condition of (M4); a rank-deficient
block only enlarges `d_j` and makes the border larger, not smaller.

Choose a basis `V_j ∈ F_2^{R_j × d_j}` of `ker(A_j^T)` and write
`v_j = V_j w_j` with `w_j ∈ F_2^{d_j}`. The rational conditions become

\[
\sum_{j=1}^{k} Q_j^T V_j w_j = 0
\quad\Longleftrightarrow\quad
S w = 0, \tag{5.5}
\]

where

\[
S = \big[\,Q_1^T V_1 \;\big|\; Q_2^T V_2 \;\big|\;\cdots\;\big|\;Q_k^T V_k\,\big]
\in F_2^{n_R × D},\qquad
D = \sum_j d_j = (1+2\varepsilon)n_A = L[\beta]. \tag{5.6}
\]

This is the **rational Schur complement** (in the column space of the
algebraic kernel). It is a dense `n_R × D` matrix with both dimensions
`L[β]`, and `n_R = L[β]`, `D = (1+2ε)L[β]`; its kernel has dimension
`D - n_R = 2ε n_R = εn + O(1)` (using `n = 2n_R` and full row rank of `S`,
which is the matrix form of (M4)).

The density is not an artifact of the basis. For each `j`, the column space
of `Q_j^T V_j` is the image of `ker(A_j^T)` under `Q_j^T`, a random subspace
of `F_2^{n_R}` of dimension `d_j = L[\gamma]`. Since `n_{A,j}=n_R/k`, the rate is
`d_j/n_R \approx 1/k \to 0`; a random subspace of this low rate has minimum
distance `\Theta(n_R)` by the Gilbert–Varshamov bound
(`\delta = H_2^{-1}(1-1/k) \to 1/2`). Hence every nonzero vector in it has
weight `\Theta(n_R)`, and every basis is dense. The concatenation over `j` has
full rank `n_R` (the sum of the `k` random subspaces spans `F_2^{n_R}`;
this is the matrix form of (M4)) and is a random-like dense matrix.

Consequently:

- **Materialising `S` costs `n_R·D = L[2β]` bits of memory and time.**
- **Applying `S` implicitly does not help.** A matvec
  `S w = \sum_j Q_j^T(V_j w_j)` costs `\sum_j R_j d_j = L[\beta+\gamma]`
  (the dense `V_j w_j` product dominates), so Wiedemann on the implicit `S`
  costs `n_R` matvecs, i.e. `L[2β+\gamma]` — worse than materialising it.
- **Solving `S w = 0` costs at least `L[2β]`** in the ledger: dense Gaussian
  elimination is `L[3β]`; dense Wiedemann is also `L[3β]` ( `n_R` matvecs of
  an `n_R×n_R` dense matrix); fast dense MM is `L[ω_d β]`, and the current
  proved `ω_d > 2` makes it worse than `2β`. Even a hypothetical `ω_d < 2`
  would still need `L[2β]` memory to write `S`, which pins the ledger's
  memory row at `2β`.

Thus the block route costs

\[
\max\{L[\beta+\gamma],\,L[2\beta]\} = L[2\beta] \tag{5.7}
\]

at best, and `L[\max(2,\omega_d)\beta] \ge L[2\beta]` with current dense MM.
It is never below the plain Wiedemann row `2β`. In fact, with the current
`ω_d ≈ 2.37` it is `L[2.37β]`, *worse* than ignoring the block structure.

This is a statement about the standard block-elimination route, not a lower
bound against every possible block-aware algorithm. An algorithm that solved
the implicit border system without materialising `S`, in time below `L[2β]`,
would be a new sparse/dense kernel solver — precisely the missing object of
§8.3, not a consequence of the fan structure.

### 5.3 Generating the kernel basis is not free either

The estimate (5.2) charged one kernel vector per block. The border (5.5)
needs a full basis of `ker(A_j^T)`, of dimension `d_j = L[γ]`. Block
Wiedemann with block size `b = d_j` computes such a basis in one pass; the
matvec work is still `L[2γ]` per block, but the linear-generator step costs
`L[\omega\gamma]` with the fast generator (or `L[3\gamma]` with the quadratic
one).
Summed over `k` blocks, that is

\[
L[\eta+\omega\gamma] = L[\beta+(\omega-1)\gamma], \tag{5.8}
\]

which at `ω=2.37`, `γ=0.826`, `β=0.951` is `L[2.08]` — already above `2β`
before the border is touched. With a faster hypothetical generator the block
stage could fall to `L[β+\gamma]`, but §5.2's `L[2β]` border still dominates.
So the fan structure is not a route to `ω_s<2` under any known linear-generator
cost.

### 5.4 The border cannot be dropped or made sparse

The algebraic conditions alone are not enough for a square congruence. A
vector `v ∈ ker(A^T)` is a combination of relations that is even in every
*algebraic* prime ideal; the rational side `a-bm` need not be a square. The
rational columns are `n_R = L[β]` independent constraints (M4), and a generic
kernel vector of `A^T` fails them. Dropping the rational equations would
produce a product that is a square ideal but not a square element, and the
square-root extraction of `plain-mnfs-algorithm.md` §7 fails.

Nor can the border be made sparse by changing the basis: as argued in §5.2,
each block `Q_j^T V_j` has a random column space of dimension `d_j` whose
minimum distance is `Θ(n_R)`, so its columns are dense; concatenating the
blocks gives a matrix with `Θ(n_R D)=Θ(n_R²)` nonzero entries. There is no
sparse basis, no low-rank factorisation, and no block-diagonalisation: `S` is
a dense random-like matrix.

### 5.5 What if one nevertheless charges `β+γ`?

One sometimes sees the claim that the fan gives an LA row `β+γ`, hence a
constant below `1.90`. That claim is invalid as a solver: it omits the
rational border (5.5). It is also not automatically an improvement in the
ledger even if it were valid: the LA row is not an independent row. If one
replaces `2β` by `β+γ` and re-optimises the min–max of
`sparse-la-lever.md` (1.3), the supply and test rows re-optimise together
with `β` and `γ`, and a smaller LA row at the old parameters does not imply
a smaller constant at the new ones. The correct statement is the one in
§5.2: the block route's true row is `2β`, so there is no new constant to
quote.

### 5.6 Recursion, fan-of-fans, and GNFS

One might try to apply the same block decomposition inside each `A_j`. There
is no fan inside a single number field: `A_j` is an ordinary smoothness
matrix for one polynomial `f^{(j)}`. Its own solve is the base case, with
exponent `2γ`, not `γ+γ'` for some smaller `γ'`. A "fan of fans" would add
more algebraic blocks but would not remove the rational border; the border
size is fixed by `B_1`, and the ledger already optimises `B_1`. Recursion
does not change (5.7).

For **GNFS** the situation is the `k=1`, `η=0`, `γ=β` degeneration: there is
no fan, `M=[Q|A]` is a single bordered block, and the "border" is the whole
matrix. The same analysis gives Wiedemann `2β`; the MNFS-specific block
structure is the only feature that could have helped, and it does not. This
is consistent with the GNFS ledger of `sparse-la-lever.md`, where `ω_s<2`
does not improve the constant even hypothetically.

---

## 6. Other possible structure

### 6.1 Displacement rank and Toeplitz-like structure

A matrix has low displacement rank `r` (with respect to shifts `Z_1,Z_2`) if
`M - Z_1 M Z_2` has rank `r`. Toeplitz, Hankel, Vandermonde, and Cauchy
matrices have `r = O(1)`, and there are algorithms that solve them in
`\tilde O(n)` or `n\log^2 n` time, far below `n²`, using the displacement
generator instead of the entries.

The NFS matrix has no such representation. Its entries are

\[
M_{(a,b),p} = v_p(a-bm) \bmod 2, \tag{6.1}
\]

the parity of the valuation of a linear form at a prime. There is no
*structured* shift `Z` (Toeplitz, Hankel, Vandermonde, Cauchy, or a
low-bandwidth reordering) for which `M - Z M Z^T` is low-rank; a random-like
0/1 matrix has displacement rank `Θ(n)` for any fixed nontrivial shift w.h.p.
The "structure" is arithmetic (the congruence `a ≡ bm mod p`), not algebraic
displacement. No displacement generator of size `n^{1+o(1)}` is known, and
the random-like model predicts none.

### 6.2 Tensor, convolution, and the fan identity

The fan has the affine identity

\[
F_j(a,b) = F_N(a,b) + j\,(a-bm)b^{d-1} = U+jT, \tag{6.2}
\]

so for fixed `(a,b)` the fan norms are an arithmetic progression in `j`. For
a prime `p`, the congruence `p | U+jT` has at most one solution `j mod p`.
This gives a one-dimensional sieve over `j` and is the reason the fan's test
row is `2v-s_R+f` rather than `2v+f`.

It does not give a fast linear-algebra transform. The matrix entries are
`[\,p \mid U+jT\,]`, a *congruence* condition, not a convolution: summing a
vector `x_{j,p}` over the solutions `j` for each `(a,b)` is a modular
summation with a different modulus `p` for each column. There is no FFT over
`j` that computes the product faster than reading the `nnz` entries. A matvec
already costs `nnz = n^{1+o(1)}`; the bottleneck is the `n` matvecs, not the
matvec.

### 6.3 Point–line incidence and line parities

The rational block has a clean incidence interpretation. A row is a point
`(a,b)` in the box; a column is a prime `p`; the entry is one iff
`a ≡ bm (mod p)`. For each `p`, the ones form a line `L_p` through the origin
in `F_p²`. A dependency is a set `S` of points such that

\[
|S\cap L_p| \equiv 0 \pmod 2
\quad\text{for every } p\le B_1. \tag{6.3}
\]

The algebraic blocks have the analogous form with `F_j(a,b)=U+jT`: for each
prime ideal `(j,p)`, the condition is `F_j(a,b) ≡ 0 (mod p)`. This is a
degree-`d` curve in the `(a,b)` plane, not a line; only the rational block has
the line interpretation. Thus the rational part is a system of **line
parities** over the varying fields `F_p`, and the algebraic part is a system
of higher-degree curve parities. (For a fixed `(a,b)`, the fan identity makes
the `j`-dependence a single residue class `j ≡ -U/T (mod p)`, which is why the
one-dimensional sieve over `j` works, but that is a testing device, not a
linear-algebra transform.)

This is a useful characterization but not an algorithm. The lines `L_p`
depend on `p`, the moduli are all different, and the set `S` is an arbitrary
subset of the box (the dependency vector is dense, §3.3). Solving (6.3) is
the same `F_2` system as before; no sub-quadratic line-parity algorithm is
known. Additive-combinatorics or incidence-geometry shortcuts would have to
produce a square congruence directly, which is a factoring breakthrough, not
a linear-algebra optimisation.

### 6.4 Class groups, units, and arithmetic shortcuts

The characters and units in the square-root step already use the algebraic
number theory of the fields. They do not produce the dependency: the
dependency is the linear relation among the rows, and the characters only
make the resulting product a square element. There is no known arithmetic
identity that manufactures a dependency without solving the linear system.
If one existed, it would bypass the entire NFS linear-algebra stage, not
improve its exponent.

A useful way to say this: the arithmetic structure is in the **generation**
of the matrix (which primes divide `a-bm`), not in a linear-algebraic
representation of it. The sieve has already paid for the generation; what
remains is a `0/1` matrix whose row and column labels happen to be algebraic.
No operation on those labels — Legendre symbols, class-group characters,
Frobenius, or a different ordering — is known to reduce the kernel computation
below the generic sparse bounds. The labels are data, not a transform.

---

## 7. Recent sub-quadratic sparse linear algebra

The following is a survey of the nearby literature and why it does not give
an exact `F_2` kernel solver on NFS matrices.

| Result | What it solves | Why it does not apply |
|---|---|---|
| Laplacian/SDD solvers (Spielman–Teng; Cohen–Kelner–Kyng–Peebles–Peng–Rao–Spielman; Peng–Vempala) | `Ax=b` for graph Laplacians, near-linear time | numerical, approximate, over `R`; not exact `F_2`, not a kernel over a finite field |
| Kernel-matrix/KDE algorithms (Bakshi–Indyk–Kacham–Silwal–Zhou 2022) | spectral sparsification, low-rank approximation, regression | approximate numerical linear algebra on dense kernel matrices; not exact sparse `F_2` |
| Fast transforms on structured graphs (e.g. Grassmann-graph transforms, 2026) | matrix–vector products for a *structured* kernel | requires a known intersection/convolution structure; the NFS matrix has none |
| Black-box linear algebra (Wiedemann; Kaltofen–Saunders; Eberly; Chen–Eberly–Kaltofen–Saunders–Turner–Villard) | sparse/black-box systems over fields | `O(n)` matvecs; total `n·nnz`; no sub-quadratic matvec count |
| Block Wiedemann + fast lingen (Coppersmith; Thomé; Giorgi–Jeannerod–Villard) | sparse systems over fields | improves the `n²` generator term; krylov remains `n·nnz` |
| Nearly sparse / dense-column solvers (Pierrot) | sparse systems with few dense columns | handles `d = n^{o(1)}` dense columns; exponent stays `2` |
| Structured Gaussian elimination (LaMacchia–Odlyzko; Cavallar; Bouillaguet–Delaplace) | shrink sparse systems before Krylov | constant-factor; worst-case core is `≈n`; no exponent bound |
| OMv / BMM fine-grained lower bounds (Henzinger–Krinninger–Nanongkai–Saranurak 2015) | online dense matrix–vector products | online/dense model; not a lower bound for the explicit sparse kernel |
| Matvec lower bounds (Dereziński–Epperly–Meyer 2026) | one-sided `Ax=b` over `R` | matvec model only; pattern-aware algorithms are not covered |
| Quantum linear algebra (HHL and successors) | quantum state `A^{-1}b` | output is a quantum state; extracting a classical `n`-bit dependency costs `n`; not a classical factoring speedup |

The pattern is consistent: every *exact* method either uses `Θ(n)` matvecs
(Krylov) or elimination with fill governed by separators (quadratic on an
expander). The sub-quadratic results in the literature are either
approximate/numerical, or for matrices with a known transform/displacement
structure, or for a different (online/query) model.

---

## 8. Proved, heuristic, open

### 8.1 Proved

| Statement | Status |
|---|---|
| Wiedemann finds a kernel vector in `O(n·nnz)=n^{2+o(1)}` time and `O(n+nnz)` memory over any field | proved, randomized (Wiedemann 1986) |
| Block Wiedemann uses `(1+\varepsilon_{\rm BW})n+O(1)` matvecs; block Lanczos has the same exponent | proved, randomized (Coppersmith 1994; Montgomery 1995; Kaltofen–Saunders 1991) |
| The lingen step can be made sub-quadratic in `n` | proved (Thomé 2002; Giorgi–Jeannerod–Villard) |
| Sparse Gaussian elimination has no sub-quadratic worst-case bound; fill can be `Θ(n²)` | proved/standard (Rose–Tarjan; Yannakakis) |
| Nested dissection fill is `O(sn)` for separator `s`; `s=Θ(n)` gives `Θ(n²)` | proved (Lipton–Rose–Tarjan; Gilbert–Tarjan) |
| Random `d`-regular graphs (`d≥3`) and `G(n,p)` with `p=c/n`, `c>1`, have linear treewidth w.h.p. | proved (random graph theory) |
| An expander with treewidth `Θ(n)` has minimum fill `Ω(n²)` | proved (elimination-game argument of §4.1) |
| The NFS ledger algebra and constants (1.2)–(1.4) | elementary, given the ledger model |
| `Ω(n)` matvecs are necessary for the generic minimal-polynomial problem; the same adversary argument applies to a generic one-dimensional kernel | proved for the minimal polynomial; standard adversary argument for the kernel case |

### 8.2 Heuristic

- H-M (M2)–(M5): the divisor/degree distributions, the rank/fruitfulness
  (H3), and the expander/treewidth property of the actual arithmetic matrix.
  (M1) is counting.
- The NFS smoothness, independence, and batch-test assumptions H0–H4.
- The constants `1.9018836`, `1.8870`, `1.8595` are heuristic NFS model
  outputs, not proved factoring bounds.
- The statement that the NFS incidence graph has no separator smaller than
  `Θ(n)` is heuristic for the arithmetic matrix; it is proved for the
  idealized random model.

### 8.3 Open

**The exact missing object (positive).**

> **(S-NFS-weak).** There is a randomized algorithm `A` and a constant
> `ω_s < 1.9872302` such that, for every `N` and every MNFS matrix `M` from
> the ensemble H-M, `A` outputs a nonzero `v` with `M^T v = 0` with
> probability at least `1-1/n`, in time `n^{ω_s+o(1)}` bit operations and
> memory `n^{1+o(1)}` bits.
>
> **(S-NFS-strong).** The same, but for every `F_2` matrix with `n` columns
> and `nnz = n^{1+o(1)}` (the block structure (2.9) is not assumed). This is
> assumption (S) of `sparse-la-lever.md`, restricted to `ω_s < 1.9872302`.

No algorithm satisfying either version is known for any `ω_s < 2`, on NFS
matrices or on general sparse matrices. Even `ω_s = 2-ε` for a fixed `ε>0` is
open. A proof of either version with `ω_s < 1.98723` would put MNFS below
`1.90` in the ledger model; `ω_s = 5/3` would give the `1.8595` floor;
anything below `5/3` would make the algebraic test row bind and the constant
rise again (§1). The weak version is the natural target; the strong version
is what the source note states.

**The exact missing object (negative).**

> **(K-NFS).** No algorithm (pattern-aware, not only matvec) solves the
> sparse `F_2` kernel problem on H-M in time `n^{2-ε}` for any fixed `ε>0`.

(K-NFS) is a conjecture, not a theorem. The standard fine-grained hypotheses
do not directly imply it:
- OMv is an *online dense* matrix–vector conjecture; the NFS matrix is
  explicit and sparse, and the algorithm may read all entries in
  `n^{1+o(1)}` time.
- BMM/combinatorial BMM is about matrix multiplication, not kernel
  computation.
- SETH has no known reduction to sparse `F_2` kernel.

A conditional lower bound for (K-NFS) would be a major fine-grained-complexity
result. None is known.

**What a structured solver would need.** A positive result could come from
one of the following, none of which holds:

1. **A small separator.** A balanced separator of size `n^{\alpha}` with
   `\alpha < 2/3` (or `\alpha < 2/\omega_d \approx 0.844` with dense fast
   MM), so that the nested-dissection work `n^{\max(1,3\alpha)}` is below
   `n²`. H-M says the minimum separator is `Θ(n)` (`\alpha=1`); the rational
   border already has size `L[β] = Θ(n)`.
2. **A low-displacement-rank or tensor representation.** A generator of size
   `n^{1+o(1)}` for `M` (or for the Schur complement `S`) that supports fast
   matvecs and a fast minimal-polynomial computation. No such representation
   is known; the entries are valuations, not convolution kernels.
3. **A sub-quadratic dense kernel algorithm for the border.** Even if the
   algebraic blocks were eliminated for free, the border `S` is a dense
   `L[β]×L[β]` random-like matrix; solving it below `L[2β]` requires beating
   dense Gaussian elimination/Wiedemann, i.e. a dense MM-type breakthrough
   (`ω_d<2`) *plus* a way to avoid the `L[2β]` memory of writing `S`.
4. **An arithmetic identity.** A number-theoretic construction of a square
   congruence that bypasses the linear system. That is a factoring
   breakthrough, not a linear-algebra exponent.

Absent (1)–(4), the specific structure does not lower `ω_s` below `2`.

### 8.4 The constants if (S-NFS) held

For reference, the ledger values (from `sparse-la-lever.md`) are:

| `ω_s` | `C_MNFS` | Binding rows |
|---:|---:|---|
| `2` | `1.9018836` | sieve = LA |
| `1.98723` | `1.9000000` | sieve = LA (threshold) |
| `1.95` | `1.8944838` | sieve = LA |
| `1.9` | `1.8870170` | sieve = LA |
| `1.8` | `1.8718761` | sieve = LA |
| `1.78078` | `1.8689328` | sieve = LA = test |
| `5/3` | `1.8595360` | sieve = LA = test (floor) |
| `1.6` | `1.8636383` | sieve = LA = test |
| `1.5` | `1.8898816` | sieve = LA = test |
| `1.47812` | `1.9000000` | sieve = LA = test (lower threshold) |

These are conditional model outputs, not achieved constants. They are listed
only to show what a solver would buy; none of them is implied by the
structure of the NFS matrix alone.

---

## 9. Verdict

1. **The specific NFS/MNFS matrix does not give a known sub-quadratic `F_2`
   solver.** The only exact structure is the bordered block-diagonal form
   (2.9). Eliminating the algebraic blocks leaves a dense rational border of
   dimension `L[β]`; the border costs `L[2β]` in memory, and `L[3β]` by
   elimination or `L[ω_dβ]` by fast dense MM, both `≥L[2β]`. This is the same
   exponent as plain Wiedemann (or worse with the current `ω_d`), not a
   sub-quadratic row.
2. **Every other route sees a random-like expander.** Sparse elimination has
   `Θ(n²)` fill (heavy columns and linear treewidth); nested dissection has a
   `Θ(n)` separator; there is no band, no low displacement rank, and no
   tensor/convolution structure. Krylov methods need `Θ(n)` matvecs, each
   `n^{1+o(1)}`, so `ω_s=2`.
3. **The `1.98723` threshold and the `5/3` floor are not reachable with known
   techniques.** The threshold is only `0.64%` below `2`, so even a modest
   sub-quadratic improvement would suffice; but no such improvement is known,
   even for general sparse matrices. The `5/3` floor is a property of the
   ledger (where the algebraic test row ties), not a barrier that a solver
   must reach.
4. **The exact obstruction is the conjunction of two facts:** (i) the
   incidence graph has no small separator / no low displacement structure, so
   elimination is quadratic and matvec structure gives no speedup; and (ii)
   the fan's block structure reduces to a dense `L[β]`-dimensional Schur
   complement, so block-aware elimination is also quadratic. A proof of
   `ω_s<1.98723` would need to break one of these; a proof that no such
   solver exists would need a fine-grained lower bound for sparse `F_2`
   kernel, which is not available.

---

## 10. Reproduction

The ledger values and the degree moments can be checked with:

```python
import math

s13 = math.sqrt(13)
C = ((92 + 26*s13)/27)**(1/3)          # 1.9018836118...
t = (s13 - 1)/3                         # 0.8685170918...
r = C/2
a = t*C/2
f = r - a
delta = math.sqrt(2*(1 + t)/C)
sigma = 1/delta + delta*r
sR = 1/(3*delta*r)
sA = sigma/(3*a)
assert abs(C**3 - (92 + 26*s13)/27) < 1e-12
assert abs(2*r - C) < 1e-12
assert abs(a - sA) < 1e-12
assert abs(2*r - sR - sA + f - r) < 1e-12
print("C", C, "t", t, "beta/C", r/C, "gamma/C", a/C, "eta/C", f/C)
# beta/C = 1/2 at the omega_s=2 optimum; gamma/C = 0.43425...
# the block ratio gamma/beta = t = 0.8685...

def tstar(w):
    return (w - 4 + math.sqrt(w*w + 16*w + 16))/6

def C_MNFS(w):
    w0 = (3 + math.sqrt(17))/4
    if w >= w0:
        tt = tstar(w)
        return (2*w*w*(1 + tt)/(9*tt*tt*(1 - tt/w)**2))**(1/3)
    tt = (w + 1)/(2*w)
    return (2*w**5/(9*(w - 1)**2))**(1/3)

for w in [2.0, 1.98723018, 1.95, 1.9, 1.8, 5/3, 1.6, 1.5]:
    print(f"w={w:.8f}  C={C_MNFS(w):.7f}")
print("floor", (3125/486)**(1/3))       # 1.8595359724...
```

The degree moments (2.7)–(2.8) are properties of the model, not of a
particular matrix. For a numerical sanity check of the fill, build a random
bipartite graph with `R=(1+ε)n` rows, assign rational column `p` degree
`≈R/p`, and run a minimum-degree elimination; the fill will grow like `n²`
(the heavy columns, or the dense 2-core left after peeling, force it). The
`5/3` floor is checked by the `C_MNFS` function above.

---

## 11. References

- D. H. Wiedemann, “Solving sparse linear equations over finite fields”,
  *IEEE Trans. Inform. Theory* **32** (1986), 54–62.
- E. Kaltofen and B. D. Saunders, “On Wiedemann's method of solving sparse
  linear systems”, *AAECC-8*, LNCS **539** (1991), 29–38.
- D. Coppersmith, “Solving homogeneous linear equations over `GF(2)` via
  block Wiedemann algorithm”, *Math. Comp.* **62** (1994), 333–350.
- P. L. Montgomery, “A block Lanczos algorithm for finding dependencies over
  `GF(2)`”, *EUROCRYPT 1995*, LNCS **921**, 106–120.
- E. Thomé, “Subquadratic computation of vector generating polynomials and
  improvement of the block Wiedemann algorithm”, *J. Symbolic Comput.*
  **33** (2002), 757–775.
- P. Giorgi, C.-P. Jeannerod, and G. Villard, “On the complexity of computing
  with polynomial matrices”, *J. Complexity* **19** (2003), 703–723.
- B. A. LaMacchia and A. M. Odlyzko, “Solving large sparse linear systems over
  finite fields”, *CRYPTO 1990*, LNCS **537**, 109–133.
- S. Cavallar, “Strategies in filtering in the number field sieve”, *ANTS IV*,
  LNCS **1838** (2000), 209–231.
- C. Bouillaguet and C. Delaplace, “Sparse Gaussian elimination modulo `p`:
  an update”, *CASC 2016*.
- R. J. Lipton, D. J. Rose, and R. E. Tarjan, “Generalized nested dissection”,
  *SIAM J. Numer. Anal.* **16** (1979), 346–358.
- D. J. Rose and R. E. Tarjan, “Algorithmic aspects of vertex elimination on
  graphs”, *SIAM J. Comput.* **7** (1978), 297–314.
- J. R. Gilbert and R. E. Tarjan, “The analysis of a nested dissection
  algorithm”, *Numer. Math.* **50** (1986), 377–404.
- M. Yannakakis, “Computing the minimum fill-in is NP-complete”,
  *SIAM J. Algebraic Discrete Methods* **2** (1981), 77–79.
- C. S. Chandran and C. R. Subramanian, on the treewidth of random regular
  graphs (2003), and the random-graph treewidth literature; see also C. Lee,
  J. Lee, and S. Oum, “Rank-width of random graphs”, *J. Graph Theory*
  (2016).
- M. Henzinger, S. Krinninger, D. Nanongkai, and T. Saranurak, “Unifying and
  strengthening hardness for dynamic problems via the online matrix-vector
  multiplication conjecture”, *STOC 2015*.
- M. Dereziński, E. N. Epperly, and R. A. Meyer, “The matrix-vector complexity
  of `Ax=b`”, arXiv:2602.04842 (2026). (Cited for the matvec lower-bound
  landscape; the argument in this note does not rely on it.)
- C. Pierrot, “Nearly sparse linear algebra and application to discrete
  logarithm computations”, preprint.
- Internal notes: `research/sparse-la-lever.md` (ledger and `ω_s` curve),
  `research/plain-mnfs-algorithm.md` (program, matrix, H0–H4),
  `research/coppersmith-mnfs-constant.md`, `research/mnfs-k-optimization.md`,
  `research/cogentic-mnfs-sign-map.md`.
