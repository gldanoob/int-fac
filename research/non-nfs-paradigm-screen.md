# Non-NFS paradigms: a definitive screen

Status: 30 November 2026. Research note. It changes no existing file, ledger,
Lean file or Makefile, and claims no new factoring bound. The constants below
are labelled **[proved]**, **[heuristic]**, **[accounting]**, **[open]** or
**[category error]** as in `terminal-dimension-barrier.md`.

**Question.** Screen the non-NFS paradigms — algebraic K-theory,
automorphic/modular forms, tensor networks, sum-of-squares/SDP, SAT/ILP,
machine-learning-guided search, analog/optical/DNA models, non-abelian class
field theory, and the remaining credible candidates — for a **classical,
uniform, per-input, general-`N`** factoring algorithm with

\[
  L_N[1/3,c]=\exp\bigl((c+o(1))(\log N)^{1/3}(\log\log N)^{2/3}\bigr),
  \qquad c<1.90,
\]

or, more strongly, a **sub-`L[1/3]`** bound `L_N[\alpha,c]` with `\alpha<1/3`.

**Answer.** There is no survivor. Every screen below fails at least one of four
tests, and the failures are structural rather than a matter of an unoptimized
constant. The strongest published non-NFS claim in the repository's window —
the tensor-network/`#SAT` route — is not merely conditional; **its stated
bound is asymptotically above `L[1/3,c]`, not below it.** That is a category
error in the existing note, recorded in §4.3 below without editing it. The
only conditional survivors are four precisely stated missing theorems, listed
in §11.3; none is known.

---

## 0. Executive table

`c` is the constant in the model named. "Sub-1.90?" means a classical,
uniform, per-input, general-`N` bound below `1.90`. "Sub-`L[1/3]`?" means
exponent `<1/3`.

| Paradigm | Model / object | Cost scaling | Sub-1.90? | Sub-`L[1/3]`? | First obstruction |
|---|---|---|---:|---:|---|
| Algebraic K-theory | `K_*(Z/N)`, `K_*(O_K)`, idempotents, class groups | `K_0(Z/N)=Z^{ω(N)}`, `K_1=(Z/N)^×`; extracting a factor is factoring | no | no | CRT/product circularity (B-I) |
| Automorphic / modular forms | Hecke eigenvalues, Dirichlet characters, level-`N` forms | character values `poly(n)`; level-`N` forms `Ω(N)`; Hecke over `Z/N` is ECM-like `L[1/2]` | no | no | representation size (B-II) / CRT (B-I) |
| Tensor networks / `#SAT` | exact contraction or `#SAT` of the multiplication circuit | claimed `2^{O(n/\sqrt{\log n})}`; exact contraction `exp(Ω(treewidth))` | no | **no** | bound is above `L[1/3]` (B-II / §4.3) |
| Sum-of-squares / SDP | Lasserre hierarchy on the bit-multiplication system | `n^{O(d)}`, exact at `d=n`; lower bounds `d=Ω(n)` | no | no | degree `d` must be `O(D)`; no such certificate |
| SAT / ILP / CP | CDCL, branch-and-bound, cutting planes | `exp(Ω(n))=N^{Ω(1)}` worst case; ILP `2^{O(n\log n)}` | no | no | worst case above `L[1/3]`; NP-completeness irrelevant |
| ML-guided search | learned heuristics, neural SAT/ILP, direct prediction | no uniform bound; training/advice cost; `P/poly` at best | no | no | no cost model / nonuniformity (B-IV) |
| DNA computing | mass-action enumeration and filtering | time `poly(n)`, volume `N^{Ω(1)}` | no | no | resource/volume (B-IV) |
| Optical / analog / Ising | continuous dynamics, coherent Ising machines | no bound; gap- and precision-limited | no | no | no polynomial-gap theorem (B-IV) |
| Non-abelian CFT / Langlands | non-abelian Galois representations, anabelian reconstruction | no effective bound; level/conductor `Ω(N)` | no | no | wrong Galois group + non-effectivity |
| Gröbner / XL / F4–F5 | polynomial system `pq=N` | doubly exponential worst case; `exp(Ω(n))` for 0-dim system | no | no | integrality not algebraic (B-III) |
| Lattice / SVP / BKZ | LLL/BKZ, Coppersmith | `2^{O(β)}`; `L[1/2]`-type or needs known bits | no | no | already screened; Schnorr refuted |
| ECM / HECM / abelian varieties | smooth order in `(Z/p)^×` or `Jac` | `L_p[1/2,\sqrt2]`, `L_p[1/2,2]` | no | no | exponent `1/2` (B-III) |
| `p`-adic / Hensel | lift a root mod `p` | circular; needs a root or a factor | no | no | no root without a factor (B-I) |
| Pollard rho / dynamics | collision search | `L[1/2]` or `N^{1/4}` | no | no | exponent `1/2` (B-III) |
| Genetic / SA / swarm | stochastic black-box search | no worst-case; `N^{Ω(1)}` candidates | no | no | no cost model (B-IV) |
| Membrane computing | parallel biochemical rewriting | Turing-complete; exponential space/parallelism | no | no | resource accounting (B-IV) |
| Quantum-inspired dequantization | classical simulation of quantum linear algebra | black-box lower bound `Ω(\sqrt{\cdot})` | no | no | dequantizes the wrong problem (B-III) |
| Proof complexity / topology analogies | proof length, arithmetic topology | no algorithm | no | no | not a candidate (category error) |

The four barriers are stated in §1.3. The rest of the note justifies each row,
gives the exact missing theorem where a route is not dead, and flags the
category errors that make some of these look like candidates.

---

## 1. The target, the tests, and the four barriers

### 1.1 Normalization

Put

\[
  b=\log_2 N,\qquad n=\log N,\qquad
  D=\Bigl(\frac{n}{\log n}\Bigr)^{1/3},\qquad
  H=n^{1/3}(\log n)^{2/3}=D\log n .
\]

A cost is `L_N[\alpha,c]` if it is
`\exp((c+o(1))n^\alpha(\log n)^{1-\alpha})`. The reference points are

\[
  \mathrm{GNFS}= (64/9)^{1/3}=1.922999427\ldots,\qquad
  \mathrm{MNFS}= ((92+26\sqrt{13})/27)^{1/3}=1.901883612\ldots,
\]

and the best proved general bound is Lenstra–Pomerance `L[1/2,1]`.

Three normalization facts do most of the work in this note.

1. **Smaller `\alpha` is asymptotically smaller.** For fixed constants,
   `L[\alpha,c]\subset L[\beta,c']` when `\alpha<\beta`, for every fixed
   `c,c'`. Thus `L[1/2,0.6]` is *larger* than `L[1/3,1.9]`, and a table entry
   "0.6 < 1.9" in different `\alpha` is meaningless. This is the warning of
   `input-distribution-faster.md` §1 and `higher-genus-source.md` §3.
2. **`N^{o(1)}` is not automatically sub-`L[1/3]`.** The class `N^{o(1)}` =
   `\bigcap_{\varepsilon>0}N^\varepsilon` contains functions both below and
   above `L[1/3]`. For example
   `\exp(n/\sqrt{\log n})` is `N^{o(1)}` but is **above** every fixed
   `L[1/3,c]`, because
   \[
     \frac{n/\sqrt{\log n}}{c\,n^{1/3}(\log n)^{2/3}}
     =\frac{n^{2/3}}{c(\log n)^{7/6}}\longrightarrow\infty .
     \tag{1.1}
   \]
   The crossover is at `n\approx15.7` (about 23 bits). This is exactly the
   tensor-network claim (§4), and it is the most important single correction
   in this screen.
3. **"Sub-`L[1/3]`" is an exponent claim, not a constant claim.** A bound
   `L[1/3,1.2]` is sub-`1.90` but **not** sub-`L[1/3]`; a bound
   `L[1/4,5]` is sub-`L[1/3]` but has a huge constant. The two questions are
   separate throughout.

### 1.2 The four tests

Every candidate is screened against:

* **T1 (model).** Uniform classical bit/Turing model; no quantum hardware, no
  oracle, no advice depending on `N`, no nonuniform table. Per-input worst
  case, or per-input expected time over private coins. (Amortized, batch,
  area–time, and nonuniform models are allowed only if labelled and charged.)
* **T2 (accounting).** All precomputation, training, advice, memory and
  physical volume are charged to the input. A per-target number after a
  shared `L[2.007]` precomputation is not a per-input number.
* **T3 (attachment).** The output must be a nontrivial factor of `N`, or a
  square congruence modulo `N` that yields one. A discrete logarithm, a class
  group, a regulator, an auxiliary Jacobian relation, or an invariant of an
  unrelated object is not a factor without an explicit attachment map.
* **T4 (asymptotic).** A bound must be a function of `n=\log N` with a stated
  exponent and constant, valid for all sufficiently large `N`. A fit over
  `\le130` bits, a benchmark, or a "scaling law" is not a bound.

The known NFS landscape passes T1–T3 conditionally and gives `1.923`/`1.9019`
at T4. The screen asks whether any non-NFS paradigm does better. It does not.

### 1.3 The four barriers

These are not unconditional lower bounds for factoring — no such bound is
known. They are model-level obstructions that every candidate below hits.

> **B-I (product/CRT circularity).** Let `F` be an invariant that is additive
> or multiplicative under finite products of rings, e.g.
> `F(R_1\times R_2)\cong F(R_1)\oplus F(R_2)`. Then
> \[
>   F(\mathbb Z/N)\cong\bigoplus_{i=1}^{\omega(N)}F(\mathbb Z/p_i^{e_i}).
> \]
> The decomposition is the factorization. Extracting one summand, one
> primitive idempotent, or the order of one local component is equivalent to
> finding a factor. `F` can *encode* the factorization, but it cannot *compute*
> it for free. **[elementary; a circularity, not a lower bound]**

This covers K-theory (`K_0`, `K_1`), class groups, Dirichlet characters, and
any functorial invariant of `\mathbb Z/N`.

> **B-II (representation size).** If a method must explicitly construct an
> object of size `\exp(\Omega(n))` — a basis of modular forms of level `N`, the
> set of all divisors, a full tensor network of the multiplication circuit, a
> class group of a field of discriminant `N^{2-o(1)}`, the list of all
> candidate products — then it is already `\exp(\Omega(n))`, which is above
> `L[1/3,c]` for every fixed `c`. The method must work with a compressed or
> implicit representation; no such representation is known for these objects.
> **[elementary size count]**

> **B-III (arithmetic oracle / generic ring).** If the only access to `N` is
> through ring operations `+,-,\times,/` and equality, then the generic-ring
> model applies: Aggarwal–Maurer show that inverting RSA and factoring are
> equivalent in that model, so no efficient generic-ring algorithm is known.
> If the only access is an order oracle `x\mapsto a^x\bmod N`, the classical
> query lower bound is `\Omega(\sqrt{\mathrm{ord}_N(a)})` (birthday/Shoup).
> To beat these, an algorithm must exploit the **binary representation** of
> `N`, which is exactly what NFS, ECM and the sieve methods do. **[proved
> restricted-model statements; not lower bounds for factoring]**

> **B-IV (accounting).** Batch, factory, area–time, advice, DNA volume,
> optical spin count, and quantum qubits are different resources. A smaller
> number in a weaker accounting is not a faster per-input serial algorithm.
> Charge the precomputation, the volume, or the advice, and the advantage
> either disappears or becomes a different tradeoff. **[accounting]**

Every non-NFS paradigm below fails at least one of B-I–B-IV. The only family
that passes B-I–B-III is the bit-representation/sieve family — NFS itself.
That is the structural content of the screen.

---

## 2. Algebraic K-theory

### 2.1 Model

Compute an algebraic K-group of `\mathbb Z/N`, or of a number field `K`
attached to `N`, and use an idempotent, a class, a Steinberg symbol or a
local component to split `N`. The relevant objects are `K_0`, `K_1`, `K_2`
and the class group `Cl(K)`.

### 2.2 What the K-groups actually are

* `K_0(\mathbb Z/N)\cong\mathbb Z^{\omega(N)}`. **[proved, elementary]**
  `\mathbb Z/N\cong\prod_i\mathbb Z/p_i^{e_i}`, each factor is a local ring,
  and `K_0` of a local ring is `\mathbb Z`; `K_0` is additive over finite
  products. The primitive idempotents `e_i` satisfy `e_i^2=e_i`,
  `\sum e_i=1`, and `\gcd(e_i,N)` is a nontrivial factor. Conversely, a
  factorization gives the `e_i`. **Finding a primitive idempotent is
  equivalent to factoring.**
* `K_1(\mathbb Z/N)\cong(\mathbb Z/N)^\times`. **[proved, elementary]**
  For a product of local rings, `SK_1=0`, so `K_1` is the unit group. Its
  order is `\varphi(N)` and its exponent is the Carmichael function
  `\lambda(N)`. Knowing `\varphi(N)` for `N=pq` gives `p+q=N+1-\varphi(N)`,
  hence `p,q` as roots of `x^2-(p+q)x+N`; for general `N` it determines the
  factorization recursively. Conversely, factoring gives `\varphi(N)`.
  **Computing `|K_1|` is equivalent to factoring.**
* `K_2` and higher K-groups split across the CRT components as well; the local
  factors are determined by the prime powers. No algorithm is known that
  computes the decomposition without the idempotents. **[elementary for the
  product decomposition; open for a faster computation]**
* `K_*(\mathbb Z)` is fixed and N-independent. In low degrees,
  `K_0(\mathbb Z)=\mathbb Z`, `K_1(\mathbb Z)=\mathbb Z/2`,
  `K_2(\mathbb Z)=\mathbb Z/2`, `K_3(\mathbb Z)=\mathbb Z/48`; the higher
  groups are known (finitely generated) and N-independent. **[proved]**
  Nothing there depends on `N`, so the K-theory of the base ring cannot
  encode a factorization.
* For a number field `K`, `K_0(\mathcal O_K)=\mathbb Z\oplus Cl(K)` and
  `K_1(\mathcal O_K)=\mathcal O_K^\times`. Computing these is the
  class-group/unit problem. It is a different problem from factoring, and its
  cost is `L[1/2]`-type for the attached quadratic order (Lenstra–Pomerance),
  or `L[1/3]`-type under GRH for class-group computation (Biasse–Fieker).
  Even in the favorable `L[1/3]` case, the constant must be converted from
  `|\Delta|` to `N` units and, more importantly, the output is `Cl(K)`, not a
  factor of `N`; the attachment map is missing. **[heuristic/GRH; attachment
  missing]**

### 2.3 Cost scaling and verdict

The K-theoretic route has three cases:

1. **It restates the problem.** `K_0` needs an idempotent; `K_1` needs
   `\varphi(N)`. Both are equivalent to factoring. Cost: whatever factoring
   costs. No gain. **[B-I]**
2. **It is N-independent.** `K_*(\mathbb Z)` is fixed. No information about
   `N`. No gain.
3. **It is a class-group computation.** `L[1/2]` for the attached order, or
   `L[1/3]` under GRH for a field of discriminant `\sim N^2`, with the constant
   converted from `|\Delta|` to `N` units, and with no map from `Cl(K)` to a
   factor of `N`. The `(SPR)`/`(ATT)` gaps of `higher-genus-source.md` are
   exactly the missing steps. **[B-I, B-II, T3]**

**Verdict: no.** The first failing test is T3/B-I: the invariant encodes the
factorization, but extracting a factor is the original problem. The exact
missing theorem would be a K-theoretic invariant computable in time below the
factorization it encodes, with an explicit idempotent-to-factor map that does
not require solving `e^2=e` or computing `\varphi(N)`. None is known, and the
elementary equivalences above make one unlikely.

---

## 3. Automorphic and modular forms

### 3.1 Model

Use Hecke eigenvalues, Dirichlet characters, `L`-functions, modular curves,
modularity, or Galois representations to detect the splitting of the unknown
prime `p|N`. The hope is that an automorphic object of level `N` "knows" the
factors and can be computed faster than NFS.

### 3.2 The abelian layer: characters and quadratic residuosity

The automorphic data attached to `\mathbb Z/N` at the abelian level is the
character group of `(\mathbb Z/N)^\times`. A Dirichlet character `\chi` mod
`N` is a homomorphism on that group; its values are computable in
`poly(\log N)` *if the character is given*, but a nontrivial character is a
character of the CRT product, and describing its conductor or its values on
the local factors is equivalent to knowing the factorization. **[B-I]**

The canonical computable abelian character is the Jacobi symbol
`(a/N)=\prod_{p|N}(a/p)`. It is computable in `poly(\log N)` without
factoring, but it returns one bit and does not reveal `p`. Deciding quadratic
residuosity modulo `N` is a standard hardness assumption; for Blum integers
there are randomized equivalences between quadratic residuosity and factoring
in the literature. **[heuristic/standard]** So the abelian automorphic layer
bottoms out at a problem that is not known to be easier than factoring, and
the best known algorithms for it are the same NFS/class-group methods. No
`L[1/3,c<1.90]` algorithm arises.

### 3.3 The non-abelian layer: level-`N` forms

The dimension of the space of cusp forms is

\[
  \dim S_k(\Gamma_0(N))\;\sim\;\frac{k-1}{12}\,N\prod_{p|N}\Bigl(1+\frac1p\Bigr)
  \;=\;\Omega(N).
\]

**[proved, elementary dimension formula]** An explicit basis therefore has
`\Omega(N)=\exp(\Omega(n))` coefficients. Writing it down is already above
`L[1/3,c]` for every fixed `c`. **[B-II]** A form of fixed level (level 1, or
a fixed small level) does not see `N` at all; its coefficients are
`N`-independent. To attach the form to `N` one needs level divisible by `N`
or a representation modulo `N`, which returns to the `\Omega(N)` object.

Computing a Hecke eigenvalue `a_p` requires the prime `p`. Over `\mathbb Z/N`
with `p` unknown, the natural computation hits non-invertible denominators;
those are exactly the factor-revealing events of the elliptic-curve method.
The resulting algorithm is an ECM-type smooth-order search at
`L[1/2]`, not an `L[1/3]` method. **[heuristic/structural; B-III]**

Modularity and ECPP are primality/point-counting tools: they assume the prime
is known or the curve is over a known field. They do not factor a composite.
Schoof's algorithm computes `a_p` in `poly(\log p)` *given* `p`; it is not a
factoring algorithm.

### 3.4 Cost scaling and verdict

| Route | Cost | Why it fails |
|---|---|---|
| Dirichlet character / Jacobi symbol | `poly(n)` per value | one bit; conductor/CRT is the factorization (B-I) |
| Quadratic residuosity | no known `L[1/3,c<1.90]`; standard hardness | factoring-equivalent for Blum integers (B-I) |
| Level-`N` modular forms | `\Omega(N)=\exp(\Omega(n))` | representation size (B-II) |
| Hecke eigenvalues over `\mathbb Z/N` | ECM-like `L[1/2]` | wrong exponent (B-III) |
| Modularity / ECPP / Schoof | `poly(\log p)` given `p` | `p` is the unknown factor |

**Verdict: no.** The first failing test is B-II for explicit level-`N` forms,
B-I for the abelian characters, and B-III for the Hecke/ECM route. The exact
missing theorem would be a compressed automorphic representation of level `N`
whose Hecke data can be computed in `o(N)` time and whose eigenvalues at the
unknown `p` yield `p` without solving a factoring-equivalent character
problem. None is known.

---

## 4. Tensor networks, `#SAT`, and exact contraction

### 4.1 Model

Encode the multiplication circuit `p\cdot q=N` (or the divisor-counting
predicate) as a Boolean circuit or tensor network, then compute the number of
satisfying assignments or contract the network exactly. The output is a count
or a marginal, from which the bits of a factor are recovered.

### 4.2 The claimed engine

The 2026 `#SAT`/ETH-refutation line claims an exact counting algorithm for a
Boolean tensor network `G` with `s` edges and maximum degree `O(s^{9/10})` in
time

\[
  2^{O(s/\sqrt{\log s})}
\]

and polynomial space. Composing with a multiplication/divisor network of size
`s=\mathrm{poly}(n)` gives a factoring algorithm in
`2^{O(n/\sqrt{\log n})}`. This is the claim recorded in
`recent-claims-verification.md` §5.2–5.4 (Shunia; Tulsyan; the OpenAI
"ETH is false" engine). **[conditional: the engine is an unrefereed
preprint; the reductions are small corollaries]**

### 4.3 The asymptotic comparison: the claim is above `L[1/3]`, not below

This is the central correction. Compare the exponents:

\[
  \text{engine: } \frac{n}{\sqrt{\log n}},
  \qquad
  \text{NFS: } c\,n^{1/3}(\log n)^{2/3}.
\]

Their ratio is

\[
  \frac{n/\sqrt{\log n}}{c\,n^{1/3}(\log n)^{2/3}}
  =\frac{n^{2/3}}{c(\log n)^{7/6}}\;\longrightarrow\;\infty .
  \tag{4.1}
\]

So for every fixed `c`, the engine's bound is **asymptotically larger** than
`L[1/3,c]`, not smaller. The crossover is at `n\approx15.7`, about 23 bits.
At 1024 bits the exponent is roughly `220`–`280` natural-log units, depending
on the log base and the unspecified `O(1)` constant, versus `60` for GNFS; the
ratio grows like `n^{2/3}/(\log n)^{7/6}`. **[elementary]**

Equivalently: `\exp(O(n/\sqrt{\log n}))` lies between `L[1/2]` and `L[1]`,
not below `L[1/3]`. The parenthetical in `recent-claims-verification.md` §5.2
that this bound is "below every `L[1/3,\varepsilon]`" is therefore a
**category error**. The correct statement is:

> Even granting the unrefereed ETH-refutation engine, the resulting
> deterministic factoring bound is `\exp(O(n/\sqrt{\log n}))`, which is
> asymptotically **slower** than the heuristic GNFS `L[1/3,1.923]`. It is a
> deterministic subexponential bound in the weak sense `N^{o(1)}`, not a
> sub-`L[1/3]` bound and not a faster factoring algorithm.

This note does not edit `recent-claims-verification.md`; it records the
correction here.

### 4.4 What a genuine tensor-network survivor would need

To beat `L[1/3,c]`, a counting/contraction engine needs

\[
  2^{O(n^\alpha)}\quad\text{with }\alpha<1/3,
  \qquad\text{or}\qquad
  2^{O(n^{1/3}(\log n)^{2/3})}.
\]

The claimed engine has `\alpha=1` with a `1/\sqrt{\log n}` saving, which is
not enough. The exact missing theorem is:

> **(TN).** An exact `#SAT`/tensor-contraction algorithm for the
> multiplication/divisor network of an `n`-bit integer running in
> `2^{O(n^{1/3}\mathrm{polylog}(n))}` time and polynomial space, with a proof
> that the network encoding preserves the factor count.

No such theorem exists. Exact contraction in general is `#P`-hard; the cost is
exponential in the cutwidth/treewidth, and the multiplication network has
global carries, so its cutwidth is `\Omega(n)` (and typically larger), giving
`2^{\Omega(n)}` for exact contraction. **[proved hardness; accounting for the
cutwidth]**

### 4.5 The numerical tensor-network claim

The 2026 *Physical Review A* paper "Integer Factorization via Tensor Network
Schnorr's Sieving" reports factoring RSA numbers up to 100 bits and numerical
scaling to 130 bits with up to 256 qubits. This is a **numerical fit**, not an
asymptotic theorem: the bond dimension, optimization cost, and precision are
not proved polynomial, and 130 bits is far below the asymptotic regime. It is
correctly flagged in `recent-claims-verification.md` §6.4. It is not a
sub-`1.90` candidate. **[non-asymptotic]**

### 4.6 Verdict

**No survivor.** The only claimed sub-`L[1/3]` route in the repository's window
is conditional *and*, as stated, above `L[1/3]`. The numerical tensor-network
line is non-asymptotic. The exact missing theorem is (TN); no construction is
known.

---

## 5. Sum-of-squares and semidefinite programming

### 5.1 Model

Encode factoring as a polynomial optimization or feasibility problem in the
bits `p_i,q_j\in\{0,1\}`:

\[
  \Bigl(\sum_i p_i2^i\Bigr)\Bigl(\sum_j q_j2^j\Bigr)=N,
  \qquad p,q\ge2,
\]

and solve it with the Lasserre/SOS hierarchy of degree `d`, or with an SDP
relaxation of the resulting integer program. The hierarchy gives a sequence of
convex relaxations; at degree `d` the SDP has `n^{O(d)}` variables and
constraints, where `n=\Theta(\log N)` is the number of bits.

### 5.2 Cost scaling

* Degree-`d` SOS: size `n^{O(d)}`, runtime `n^{O(d)}` (times the polynomial
  cost of the SDP solver, with a large bit-complexity exponent).
  **[accounting]**
* Lasserre's hierarchy for a 0/1 program in `n` variables is guaranteed exact
  at degree `n` in the worst case, and there are 0/1 problems where it needs
  `\Omega(n)`. At `d=\Theta(n)` the cost is `n^{O(n)}=\exp(O(n\log n))`, which
  is far above `L[1/3,c]`. **[proved convergence bound; the cost is
  accounting]**
* To be below `L[1/3,c]`, the degree must satisfy
  \[
    d\log\log N\;\le\;c\,n^{1/3}(\log n)^{2/3}
    \quad\Longleftrightarrow\quad
    d\;\le\;c\,D=c\Bigl(\frac{n}{\log n}\Bigr)^{1/3}.
  \]
  At 1024 bits `D\approx4.76`, so `d` must be `O(5)`, i.e. bounded degree.
  **[elementary]**
* A fixed degree `d=O(1)` would give `poly(n)` time and factor general `N` in
  polynomial time (if the relaxation were exact and the rounding worked).
  No proof exists that any fixed degree suffices. The natural multiplication
  constraint is bilinear (degree 2), but the integrality/solution set is not
  captured at degree 2; the relaxation has an integrality gap. **[open]**
* The closest well-studied combinatorial encodings — knapsack and subset sum —
  have SOS/Lasserre lower bounds of degree `\Omega(n)` (Grigoriev-type
  knapsack lower bounds; Schoenebeck's Lasserre lower bounds for `k`-CSPs),
  where `n` is the number of variables/items of the encoded instance and is
  `\Theta(\log N)` for the bit system. No lower bound specific to the factoring
  system is known, but the available degree lower bounds are linear in the bit
  length, which is already above the `O(D)` window. **[heuristic/literature;
  not a lower bound for factoring]**

### 5.3 Why the convex relaxation does not settle it

SOS/SDP is a **convex** relaxation of a **non-convex** integrality problem.
Exactness at low degree would be a strong algebraic statement about the
multiplication system; it is not known. The hierarchy can certify
infeasibility only when the low-degree sum-of-squares proof system can derive
it; for the factoring instances, the "no factor" side is a `coNP` statement,
and no low-degree SOS refutation is known. The rounding step from a
pseudoexpectation to an actual factor is also missing: an SDP solution is a
moment matrix, not a factorization. **[open/structural]**

### 5.4 Verdict

**No concrete sub-`1.90` algorithm.** At best a conditional quasi-polynomial
method with exponent `\Omega(n\log n)`, above `L[1/3]`. The exact missing
theorem is:

> **(SOS).** A degree-`O(D)` SOS/Lasserre refutation or extraction for the
> bit-multiplication system of every composite `N`, with a rounding map from
> the pseudoexpectation to a nontrivial factor, and a bit-complexity bound
> `\exp(O(D\log\log N))`.

No such theorem exists. Fixed-degree SOS would put factoring in `P`; that is
not known and would be a major result.

---

## 6. SAT, ILP, and constraint programming

### 6.1 Model

Encode the multiplication circuit as CNF, or as an integer linear program, and
run a complete solver: DPLL/CDCL for SAT, branch-and-bound with cutting planes
for ILP, or a CP/SMT solver.

### 6.2 Cost scaling

Let `m=\Theta(n)` be the number of Boolean variables (bits of `p` and `q` plus
carries). Then:

* DPLL/CDCL worst case: `\exp(\Omega(m))=\exp(\Omega(n))=N^{\Omega(1)}`.
  The best 3-SAT algorithms are `O(1.3^m)`; general `k`-SAT is no better
  asymptotically in the worst case. **[proved worst-case bounds; constants
  are not the point]**
* ILP with `m` variables: `m^{O(m)}` or `2^{O(m\log m)}` in the worst case
  (Lenstra/Kannan-type bounds); fixed-dimension Lenstra is polynomial in the
  input size, but the dimension here is `\Theta(n)` and grows with `N`.
  **[proved]**
* Cutting planes and branch-and-bound have no subexponential worst-case
  guarantee; their performance is instance-dependent. **[non-asymptotic]**

All of these are `\exp(\Omega(n))`, which is `L[1,\Omega(1)]`, above
`L[1/3,c]` for every fixed `c`.

### 6.3 The NP-completeness category error

"SAT is NP-complete and factoring is in NP, so a SAT solver can factor" is
true as a reduction but irrelevant as a complexity bound. The solver's
worst-case runtime is exponential in the number of variables; the reduction
does not make the solver faster. Moreover, factoring is **not known to be
NP-complete**: its decision version is in `NP\cap coNP` (a factor is an `NP`
witness; a full prime factorization with primality certificates is a `coNP`
witness). If the decision version were NP-hard, then `NP\subseteq coNP`, a
collapse not known to hold. So neither the NP-completeness of SAT nor the
NP-membership of factoring says anything about a sub-`L[1/3]` algorithm.
**[proved/standard; category error]**

### 6.4 Verdict

**No.** The first failing test is T4: the worst case is `\exp(\Omega(n))`,
above `L[1/3]`. A SAT/ILP survivor would need a proof that the *specific*
factoring family is solved by CDCL/cutting planes in `2^{O(n^{1/3}\mathrm{polylog}(n))}`;
no such proof exists, and the empirical records are small-instance and
non-asymptotic. **[open; no construction]**

---

## 7. Machine-learning-guided search

### 7.1 Model

Several distinct claims are usually conflated:

1. **Direct prediction.** A neural network or LLM takes `N` and outputs a
   factor (or bits of a factor).
2. **Guided search.** A learned heuristic guides NFS relation selection,
   polynomial selection, lattice reduction, or SAT/ILP branching.
3. **Learned algorithm discovery.** A model proposes a new identity or
   relation source, which is then proved and analyzed.

### 7.2 Cost scaling

* **Direct prediction.** Inference is `poly(n)` for a fixed model, but the
  model is a fixed circuit. If it works for all `N` of a given length, it is a
  `P/poly` circuit family; constructibility is open, and a *constructible*
  family would put factoring in `P`. If the training set is charged, the cost
  is at least the training cost, which is not below `L[1/3]` in any known
  construction. If the model depends on `N` (instance advice), it can encode
  the answer; that is the cheating model excluded by T1. **[accounting /
  nonuniform]**
* **Guided search.** A learned heuristic can change constants (better
  polynomial selection, better sieving parameters, better branching). It does
  not change the `L` exponent or the leading constant of the underlying
  algorithm. At best it is a constant-factor improvement on NFS, not a
  sub-`1.90` method. **[non-asymptotic]**
* **Learned algorithm discovery.** This is the only route with a possible
  asymptotic gain, but the output is a new *algorithm* that must be proved and
  analyzed like any other. It is a proof-search result, not an ML inference
  result. **[category distinction]**

The standard skeptical test is held-out worst-case scaling: a model trained on
`N\le X` has no guarantee at `N>X`; a "scaling law" fitted on small instances
is not a theorem. Reports that an LLM "factors" 100-bit numbers are usually
pattern-matching, memorized examples, or assisted by a classical factoring
subroutine; they are not evidence of a new asymptotic method.
**[non-asymptotic]**

### 7.3 Verdict

**No.** The first failing test is T1/T4: there is no uniform cost model with a
proved bound. The exact missing theorem is a learned or AI-discovered
algorithm with a proof of correctness for all `N` and a runtime below
`L[1/3,1.90]`; none exists. The AI-generated Cogentic papers are a different
thing — they are proof-search outputs claiming `L[1/3,105]`, not ML-guided
factoring, and their constant is far above `1.90`.

---

## 8. Analog, optical, DNA, and physical models

### 8.1 DNA computing

**Model.** Encode candidate factors or candidate products as DNA strands;
use hybridization, amplification, and gel electrophoresis to filter the
solutions. Adleman (1994) factored 15; Lipton's construction solves SAT
instances; Braich et al. (2002) solved a 20-variable 3-SAT instance.

**Cost.** The number of strands is the number of candidates, `\Omega(N^{1/2})`
for trial division or `2^{\Theta(n)}` for a bit-level search. The number of
biochemical steps is `poly(n)`, but the **volume** (or mass) is exponential.
The correct resource is time × volume (or area–time), which is at least the
number of candidates, hence `\exp(\Omega(n))`, above `L[1/3]`. If volume is
not charged, the model is a parallel RAM with unbounded processors, and the
same objection applies to any parallel model. **[accounting; B-IV]**

### 8.2 Optical and coherent Ising machines

**Model.** Encode the factoring constraints as an Ising Hamiltonian and let an
optical/coherent Ising machine (or a spatial light modulator, or an optical
neural network) relax to the ground state.

**Cost.** The number of spins is `O(n)` or `O(n^2)`, but the runtime is set by
the spectral gap and the precision of the couplings. There is no theorem that
the gap is polynomial in `n` for the factoring family; the encodings are
spin-glass-like and empirically show shrinking gaps. The coupling coefficients
involve `N` and require `\Omega(n)` bits of precision; the dynamic range grows
with `N`. The demonstrations are small-instance and non-asymptotic.
**[non-asymptotic; B-IV]**

### 8.3 Analog / continuous-time / ODE models

**Model.** Define a smooth potential whose global minimum encodes the
factorization, and follow gradient flow or a physical relaxation.

**Cost.** The potential has exponentially many local minima; there is no
proof that the basin of attraction of the global minimum has non-negligible
measure, and the required precision to distinguish divisors separated by 1 is
`\Omega(n)` bits. A robust polynomial-time analog algorithm would be a
Blum–Shub–Smale-type result; none is known. If the model allows exact real
arithmetic to extract integer roots, it is not the classical bit model (T1).
**[open/structural; B-IV]**

### 8.4 Thermodynamic and reversible models

Landauer erasure and reversible computing change the energy/time-space
tradeoff, not the `L[1/3]` exponent. Reversible simulation adds polynomial
overhead; it does not factor faster. **[proved/accounting; B-IV]**

### 8.5 Hypercomputation

Closed timelike curves, Malament–Hogarth spacetimes, and infinite-time Turing
machines can decide any arithmetical statement in a limit, including
factoring. They are not physical classical models and are excluded by T1.
Citing them as a factoring algorithm is a category error. **[category error]**

### 8.6 Verdict

**No.** The common failure is B-IV: the parallelism or physical resource is
not charged, and when it is charged the cost is `\exp(\Omega(n))`, above
`L[1/3]`. The numerical demonstrations are non-asymptotic.

---

## 9. Non-abelian class field theory, Langlands, and anabelian geometry

### 9.1 The wrong Galois group

Factoring `N` is an **abelian** Galois problem. The relevant extension is
`\mathbb Q(\zeta_N)/\mathbb Q`, whose Galois group is
`(\mathbb Z/N)^\times`, abelian. The Kronecker–Weber theorem says every
abelian extension of `\mathbb Q` is cyclotomic; abelian class field theory is
exactly the reciprocity law that identifies the Galois group with the ray
class group. NFS exploits the arithmetic of `\mathbb Z/N` and its number
fields; Shor solves the abelian hidden-subgroup problem. **Non-abelian class
field theory is a priori the wrong tool for factoring**: it concerns
non-abelian Galois groups and higher-dimensional automorphic representations,
which are not the structure of `\mathbb Q(\zeta_N)/\mathbb Q`.
**[structural]**

### 9.2 Non-abelian reciprocity and Langlands

To use a non-abelian reciprocity law, one needs a non-abelian extension
`L/\mathbb Q` whose ramification is tied to `N`, and one needs to compute
Frobenius conjugacy classes at primes. Constructing `L` (for example the
Galois closure of a polynomial whose discriminant is divisible by `N`) is at
least as hard as factoring: the prime divisors of the discriminant include
the factors of `N`. Computing Frobenius requires a prime `p` and the
extension; for the unknown `p|N` this is circular. The Langlands
correspondence is an existence theorem at the needed generality; explicit
computations have level/conductor `\Omega(N)`, hence `\exp(\Omega(n))` by
B-II. **[structural; B-I, B-II]**

### 9.3 Anabelian geometry and the section conjecture

Grothendieck's anabelian program reconstructs a number field from its absolute
Galois group; Neukirch–Uchida proved the field-reconstruction theorem. The
reconstruction is not effective, and the absolute Galois group of `\mathbb Q`
is fixed and independent of `N`. The section conjecture concerns rational
points on curves, not integer factorization. There is no algorithm here, and
no `N`-dependent object to compute. **[structural]**

### 9.4 Non-abelian hidden subgroup

Factoring is the abelian HSP over `\mathbb Z`. Non-abelian HSP (dihedral,
symmetric-group) is a different problem; quantum algorithms for general
non-abelian HSP are not known (dihedral HSP is open), and classical algorithms
are not known to be efficient. Even a solution of non-abelian HSP would not
factor integers faster than the abelian HSP already does. **[structural]**

### 9.5 Verdict

**No.** The first obstruction is a category error: factoring is abelian, so
non-abelian CFT is the wrong theory. Even setting that aside, the explicit
objects have level/conductor `\Omega(N)` (B-II) and the reconstruction is
non-effective. No cost model, no constant.

---

## 10. The remaining candidates

These are screened briefly; several are already covered in
`sub-190-search.md`, `quantum-alternative-models.md` or
`higher-genus-source.md`.

### 10.1 Gröbner bases, XL, F4/F5

The system `pq=N` over `\mathbb C` defines a hyperbola (dimension 1), not a
finite set; adding the integrality constraints `p,q\in\mathbb Z` is not an
algebraic condition. Over `\mathbb F_2`, the bit-multiplication system is
quadratic with `\Theta(n)` variables, but its Gröbner basis can have degree
`2^{\Omega(n)}`, and the generic complexity of Gröbner/XL is exponential (or
doubly exponential in the worst case). No sub-`L[1/3]` bound. **[proved
worst-case; structural]**

### 10.2 Lattice reduction, SVP, BKZ, Coppersmith

LLL is polynomial but gives exponential approximation; BKZ with block size
`\beta` costs `2^{O(\beta)}` and the approximation factor degrades
exponentially in `n/\beta`. Coppersmith's method needs a small root modulo a
divisor of `N` (or known bits of a factor); for general `N` the root bound is
`N^{1/d}`, and the lattice dimension grows. Schnorr's 2021 SVP factoring claim
was experimentally refuted (`SchnorrGate`). No general sub-`L[1/3]` route.
**[heuristic/proved negative tests; already screened]**

### 10.3 ECM, HECM, abelian varieties

ECM finds a factor `p` in `L_p[1/2,\sqrt2]`; for `p\approx\sqrt N` this is
`L_N[1/2,1]`. HECM (genus 2) is `L_p[1/2,2]`. Higher-genus attached Jacobians
are polynomial in `N` (fixed genus) or have a diverging `L[1/3]` coefficient
(growing genus); the auxiliary sub-`1.90` EGT constants are discrete-log
constants, not factoring constants. See `higher-genus-source.md`.
**[proved/heuristic; T3/T4]**

### 10.4 `p`-adic methods and Hensel lifting

Hensel lifting needs a root modulo `p` (or modulo a factor). If a root modulo
`N` is available, the lifting fails at non-invertible derivatives and reveals
a factor; that is the same factor-revealing event as ECM, not a faster
algorithm. Without a root or a factor, there is nothing to lift. **[B-I]**

### 10.5 Pollard rho, `p-1`, arithmetic dynamics

Rho finds a collision modulo `p` in `O(\sqrt p)` iterations; for
`p\approx\sqrt N`, `O(N^{1/4})=\exp(0.25\log N)`, above `L[1/3]`. Pollard
`p-1` is fast only when `p-1` is smooth; the optimal bound is `L[1/2]`.
Arithmetic-dynamics variants have the same collision/smoothness structure.
**[heuristic; T4]**

### 10.6 Cyclotomic, Gaussian-period and Stickelberger methods

The repository's cyclotomic lines reduce to the NFS ledger, to special-form
cases, or to CM/class-group computations at `L[1/2]`-type cost. They do not
give a non-NFS uniform sub-`1.90` method; the sub-`1.90` rows are special-form
or conditional. See `input-distribution-faster.md` §6 and
`sub-190-search.md`. **[heuristic; T4]**

### 10.7 Genetic algorithms, simulated annealing, swarm search

These are stochastic black-box searches over a space of `\Omega(N^{1/2})`
candidates. There is no worst-case guarantee; the expected time is at least
the inverse density of solutions, which is exponential. The factoring fitness
landscape (divisibility/remainder) has exponentially many local optima and is
not smooth enough for gradient-like search. **[non-asymptotic; B-IV]**

### 10.8 Membrane computing

P systems are Turing-complete; polynomial-time solutions to NP-complete
problems exist in some variants, but they use exponential space, an
exponential number of membranes, or non-uniform precomputed structures. The
resource accounting is the same as DNA/optical; no factoring-specific
sub-`L[1/3]` algorithm. **[structural; B-IV]**

### 10.9 Quantum-inspired dequantization

Tang's line dequantizes quantum **linear algebra** (recommender systems,
low-rank approximation), not Shor's period finding. The abelian HSP has a
black-box lower bound (`\Omega(\sqrt{\mathrm{ord}})` queries), so a black-box
dequantization of Shor is impossible; any dequantization must exploit the bit
representation, which is the NFS route. No classical polynomial-time order
finding is known. **[proved restricted-model; structural]**

### 10.10 Proof complexity, bounded arithmetic, topology analogies

Proof-complexity lower bounds are about the length of proofs in a proof
system, not about factoring algorithms; they give neither an algorithm nor a
constant. Arithmetic topology (primes as knots, `\operatorname{Spec}\mathbb Z`
as a 3-manifold) and category-theoretic reconstructions are analogies; they
have no computational content or complexity bound. Treating them as factoring
candidates is a category error. **[category error]**

---

## 11. Cross-paradigm verdict and the exact gaps

### 11.1 No survivor

No paradigm in this screen gives a classical, uniform, per-input, general-`N`
algorithm with `L[1/3,c<1.90]`, and none gives a sub-`L[1/3]` bound. The
reason is not a single theorem but the four barriers:

| Barrier | Paradigms it kills |
|---|---|
| B-I product/CRT | K-theory, characters, class groups, `p`-adic/Hensel, non-abelian CFT |
| B-II representation size | level-`N` modular forms, tensor networks, SOS of degree `\Omega(n)`, DNA enumeration |
| B-III arithmetic oracle | generic-ring/black-box methods, ECM/HECM, rho, dequantization |
| B-IV accounting | batch/factory, area–time, advice, ML, DNA/optical/analog, membrane |

The only family that passes B-I–B-III is the bit-representation/sieve family,
i.e. NFS and its variants. The screen therefore confirms the landscape note's
frontier rather than displacing it.

### 11.2 Category errors found (and why they matter)

| Claim | Error | Correct statement |
|---|---|---|
| "Quantum polynomial ⇒ classical constant `0`" | model change | Shor is `poly(n)` in the quantum model; it gives no classical constant (see `quantum-alternative-models.md`) |
| "`2^{O(n/\sqrt{\log n})}` is below `L[1/3,\varepsilon]`" | asymptotic comparison | it is **above** every fixed `L[1/3,c]`; crossover at `n\approx15.7` (§4.3) |
| "SAT/ILP is NP-complete, so a solver is a factoring algorithm" | complexity reduction vs runtime | factoring is not known NP-complete; the solver's worst case is `\exp(\Omega(n))` |
| "Tensor-network fit at 130 bits is polynomial scaling" | non-asymptotic | a fit is not a theorem; bond dimension/precision are unproved |
| "Non-abelian CFT is needed for factoring" | wrong Galois group | factoring is the abelian cyclotomic problem |
| "An ML model factors 100-bit numbers" | nonuniform/heuristic | no uniform cost model; held-out scaling is not established |
| "DNA/optical massive parallelism is exponential speedup" | resource not charged | time × volume (or area–time) is `\exp(\Omega(n))` |
| "Class group `L[1/3]` is a factoring `L[1/3]`" | attachment missing | `Cl(K)` is not a factor of `N`; `(SPR)`/`(ATT)` are open |
| "Batch/factory `1.6386`/`1.7929`/`1.8839` is per-input" | amortized | precomputation must be charged; one input is `1.923`/`1.9019` |
| "`K_0(Z/N)` gives a factor for free" | CRT circularity | finding the idempotent is equivalent to factoring |

### 11.3 The four conditional survivors

These are the only routes that would survive if their missing theorem were
proved. They are stated precisely so that future work can target them.

1. **Tensor-network/`#SAT` engine (TN).** A `2^{O(n^{1/3}\mathrm{polylog}(n))}`
   exact contraction/counting algorithm for the multiplication network, with a
   proof that the encoding preserves the factor count. The claimed
   `2^{O(n/\sqrt{\log n})}` engine is **not** enough (§4.3). **[open]**

2. **Low-degree SOS (SOS).** A degree-`O(D)` Lasserre refutation/extraction
   for the bit-multiplication system, with a rounding map to a factor and a
   bit-complexity `\exp(O(H))=L[1/3,O(1)]`. Fixed-degree SOS would put factoring
   in `P`; no such theorem is known. **[open]**

3. **ML-discovered algorithm with a proof.** A learned or AI-discovered new
   relation source or identity, proved correct for all `N` and analyzed to
   `L[1/3,c<1.90]`. A model that merely predicts factors is `P/poly` advice,
   not an algorithm. **[open]**

4. **Attachment for auxiliary class groups.** A proof of `(SPR-g)` (norm-windowed
   short products/sumset expansion) **and** `(ATT)` (a map from the auxiliary
   relation lattice to a square congruence modulo `N`) for an auxiliary
   Jacobian with `Q=N^\delta`, `\delta<0.964`. This would turn the EGT
   sub-`1.90` constants into factoring constants. Both are open
   (`higher-genus-source.md` §6). **[open]**

None of the four is known. The first is the only one that is actively claimed
in the 2026 literature, and the claim as stated fails the asymptotic test.

### 11.4 What would not be a survivor

* A new constant at `\alpha=1/2` or `\alpha=2/3`; not comparable.
* A special-form, oracle, batch, factory, area–time, or advice result; wrong
  model or accounting.
* A numerical fit, a benchmark, or an LLM demonstration; non-asymptotic.
* A K-theoretic/class-group invariant without an attachment map; `B-I`/`T3`.
* A quantum algorithm; wrong model.

---

## 12. Status ledger

| Claim | Status | Where |
|---|---|---|
| `K_0(Z/N)=Z^{ω(N)}`; idempotent ↔ factor | [proved] | §2.2 |
| `K_1(Z/N)=(Z/N)^×`; `|K_1|=φ(N)` ↔ factoring | [proved] | §2.2 |
| `K_*(Z)` fixed/low-degree known | [proved] | §2.2 |
| `dim S_k(Γ_0(N))=Ω(N)` | [proved] | §3.3 |
| Abelian character/QR route is factoring-equivalent or hard | [heuristic/standard] | §3.2 |
| Level-`N` automorphic computation is `Ω(N)` | [proved size; accounting] | §3.3, B-II |
| `2^{O(n/\sqrt{\log n})}` is above `L[1/3,c]` | [proved, elementary] | §4.3, (4.1) |
| Tensor-network `#SAT` engine | [conditional, unrefereed] | §4.2 |
| Tensor-network 130-bit scaling | [non-asymptotic] | §4.5 |
| SOS degree-`d` cost `n^{O(d)}`; exact at `d=n`; lower bounds `Ω(n)` | [proved/accounting] | §5.2 |
| SOS degree must be `O(D)` for `L[1/3]` | [proved, elementary] | §5.2 |
| Knapsack/subset-sum SOS lower bounds `Ω(n)` | [literature] | §5.2 |
| SAT/ILP worst case `exp(Ω(n))` | [proved] | §6.2 |
| Factoring decision in `NP ∩ coNP`; not known NP-complete | [proved/standard] | §6.3 |
| ML has no uniform cost model; `P/poly` at best | [accounting/nonuniform] | §7.2 |
| DNA volume `N^{Ω(1)}`; time × volume above `L[1/3]` | [accounting] | §8.1 |
| Optical/analog gap/precision not polynomial | [open/non-asymptotic] | §8.2–8.3 |
| Factoring is the abelian cyclotomic HSP | [proved/structural] | §9.1 |
| Non-abelian CFT/Langlands not effective at level `N` | [structural] | §9.2 |
| Anabelian reconstruction non-effective; `G_Q` fixed | [proved/structural] | §9.3 |
| Gröbner/XL worst case exponential | [proved worst-case] | §10.1 |
| Schnorr SVP claim refuted | [experimental refutation] | §10.2 |
| ECM `L[1/2]`, HECM `L[1/2,2]` | [proved/heuristic] | §10.3 |
| `p`-adic/Hensel needs a root or factor | [elementary] | §10.4 |
| Rho `N^{1/4}`, `p-1` `L[1/2]` | [heuristic] | §10.5 |
| Batch/factory/AT/advice are not per-input | [accounting] | B-IV |
| No non-NFS survivor | **verdict** | §11 |

---

## 13. Reproduction

The numerical checks below touch no repository file. They verify the
constants, the crossover in (4.1), and the SOS degree window.

```python
import math

c_gnfs = (64/9)**(1/3)
c_mnfs = ((92 + 26*math.sqrt(13))/27)**(1/3)
print("GNFS", c_gnfs, "MNFS", c_mnfs)

# (4.1): n/sqrt(log n) vs c n^(1/3)(log n)^(2/3)
f = lambda n: n**(2/3) - c_gnfs*(math.log(n))**(7/6)
lo, hi = 2.0, 100.0
while f(hi) < 0:
    hi *= 2
for _ in range(200):
    mid = (lo + hi)/2
    if f(mid) < 0:
        lo = mid
    else:
        hi = mid
print("crossover n =", (lo+hi)/2, " bits =", (lo+hi)/2/math.log(2))

for bits in [256, 512, 1024, 2048, 4096]:
    n = bits*math.log(2)
    H = n**(1/3)*(math.log(n))**(2/3)
    nfs = c_gnfs*H
    tn = n/math.sqrt(math.log(n))       # natural-log exponent of exp(n/sqrt(log n))
    print(f"bits={bits:5d} H={H:7.3f} NFS={nfs:8.3f} TN={tn:10.3f} ratio={tn/nfs:6.2f}")

# SOS degree window: d <= c D
for bits in [1024, 2048]:
    n = bits*math.log(2)
    D = (n/math.log(n))**(1/3)
    print(f"bits={bits}: D={D:.3f}; SOS degree must be O(D)={D:.2f}")
```

Output (rounded): crossover `n≈15.69` (≈22.6 bits); at 1024 bits
`H≈31.28`, NFS exponent `≈60.14`, TN exponent `≈277.02` under the
natural-log normalization (ratio `≈4.61`); at 2048 bits the ratio is `≈6.50`;
`D(1024)≈4.76`, `D(2048)≈5.81`. The ratio grows like
`n^{2/3}/(\log n)^{7/6}`, confirming (4.1); the absolute TN exponent is
normalization-dependent up to the unspecified `O(1)` constant, but the
asymptotic comparison is not.

---

## 14. References

Primary and secondary sources used for the screen. The NFS constants and the
factorization landscape are taken from the repository notes listed at the end.

1. S. Aggarwal and U. Maurer, *Breaking RSA generically is equivalent to
   factoring*, EUROCRYPT 2009 / ePrint 2008/260.
2. V. Shoup, *Lower bounds for discrete logarithms and related problems*,
   EUROCRYPT 1997.
3. J. B. Lasserre, *Global optimization with polynomials and the problem of
   moments*, SIAM J. Optim. **11** (2001), 796–817.
4. M. Laurent, *Sum of squares, moment matrices and optimization over
   polynomials*, in *Emerging Applications of Algebraic Geometry*, Springer,
   2009.
5. D. Grigoriev, *Complexity of Positivstellensatz proofs for the knapsack*,
   Comput. Complexity **10** (2001), 139–154.
6. G. Schoenebeck, *Linear level Lasserre lower bounds for certain
   `k`-CSPs*, FOCS 2008.
7. L. M. Adleman, *Molecular computation of solutions to combinatorial
   problems*, Science **266** (1994), 1021–1024.
8. R. J. Lipton, *DNA solution of hard computational problems*, Science
   **268** (1995), 542–545.
9. R. S. Braich, N. Chelyapov, C. Johnson, P. W. K. Rothemund and L. Adleman,
   *Solution of a 20-variable 3-SAT problem on a DNA computer*, Science
   **296** (2002), 499–502.
10. D. R. Simon, *On the power of quantum computation*, SIAM J. Comput.
    **26** (1997), 1474–1483 (query/model background).
11. P. W. Shor, *Polynomial-time algorithms for prime factorization and
    discrete logarithms on a quantum computer*, SIAM J. Comput. **26**
    (1997), 1484–1509.
12. M. Grigni, L. Schulman, M. Vazirani and U. Vazirani, *Quantum mechanical
    algorithms for the nonabelian hidden subgroup problem*, STOC 2001
    (non-abelian HSP background).
13. J. Neukirch and K. Uchida, the Neukirch–Uchida reconstruction theorem for
    absolute Galois groups of number fields; see also Grothendieck's
    *Esquisse d'un programme* and the section-conjecture literature.
14. D. Quillen, *Higher algebraic K-theory I*, in *Algebraic K-theory I*,
    Lecture Notes in Math. **341**, Springer, 1973.
15. C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*,
    AMS, 2013 (values of `K_*(Z)` and product decompositions).
16. J.-F. Biasse and C. Fieker, *An L(1/3) algorithm for ideal class group
    and regulator computation*.
17. H. W. Lenstra Jr. and C. Pomerance, *A rigorous time bound for factoring
    integers*, J. Amer. Math. Soc. **5** (1992), 483–516.
18. D. Coppersmith, *Modifications to the number field sieve*, J. Cryptology
    **6** (1993), 169–180.
19. J. D. Lee and R. Venkatesan, *Rigorous analysis of a randomised number
    field sieve*, J. Number Theory **187** (2018), 92–159.
20. D. J. Bernstein and T. Lange, *Batch NFS*, SAC 2014.
21. C. P. Schnorr, *Fast factoring integers by SVP algorithms, corrected*,
    ePrint 2021/933; L. Ducas, *SchnorrGate* (experimental refutation).
22. *Integer Factorization via Tensor Network Schnorr's Sieving*,
    Phys. Rev. A (2026), arXiv:2410.16355 (numerical study).
23. J. M. Shunia, *An improved subexponential bound for deterministic integer
    factorization*, Hexagon 2610.00711 (2026); and the OpenAI/Anthropic
    `#SAT`/ETH-refutation line, as recorded in
    `recent-claims-verification.md` §5.
24. Google Research / Cogentic, *Unconditional integer factorization in time
    `L_N[1/3,O(1)]`*, 2026 (AI-generated, unverified; constant `105`).
25. A. Enge, P. Gaudry and E. Thomé, *An L(1/3) discrete logarithm algorithm
    for low degree curves*, J. Cryptology **24** (2011), 24–41.
26. P. Gaudry, E. Thomé, N. Thériault and C. Diem, *A double large prime
    variation for small genus hyperelliptic index calculus*, Math. Comp.
    **76** (2007), 475–495.

Repository notes:

- [`faster-factoring-landscape.md`](faster-factoring-landscape.md) — the
  `1.923`/`1.9019` frontier and the NFS ledger.
- [`terminal-dimension-barrier.md`](terminal-dimension-barrier.md) — the
  `(64/9)^{1/3}` terminal barrier and the status labels.
- [`higher-genus-source.md`](higher-genus-source.md) — attached vs auxiliary
  class groups, `(SPR-g)` and `(ATT)`.
- [`quantum-alternative-models.md`](quantum-alternative-models.md) — quantum,
  advice, parallel and area–time models.
- [`sub-190-search.md`](sub-190-search.md) — the 2020–2026 claims and the
  batch/factory accounting.
- [`input-distribution-faster.md`](input-distribution-faster.md) — restricted
  input distributions and the `L[1/2]` vs `L[1/3]` distinction.
- [`recent-claims-verification.md`](recent-claims-verification.md) — the
  `#SAT`/ETH-refutation claims; §4.3 of this note corrects its §5.2
  parenthetical.
- [`sub-190-survey.md`](sub-190-survey.md) — the parallel survey with the same
  headline.
- [`3d-algorithm-synthesis.md`](3d-algorithm-synthesis.md) — the internal
  higher-dimensional box and its norm obstruction.
