# Quantum and alternative models: do they lower the classical constant?

Status: 30 November 2026.

This note surveys computational models outside the classical serial RAM
model and asks one question of each: **does it lower the classical
`L_N[1/3,c]` constant, or does it buy a different resource?**

The reference points are those in
[faster-factoring-landscape.md](faster-factoring-landscape.md):

- `1.923` is the **single-field GNFS** terminal-step constant,
  `(64/9)^{1/3}`. It is a classical, serial, per-input, heuristic
  constant.
- `1.9019` is the best published per-input general-`N` classical
  constant (MNFS).
- `1.6386` per target is the factory's **amortized** constant, after
  `L[2.0069]` of shared precomputation; `1.704` is batch NFS's
  **area-time** constant. Neither is a per-input serial time.

Three distinctions do most of the work below, and conflating them is the
usual source of "quantum breaks RSA in polynomial time, so the constant
is zero" claims:

1. **Model.** Quantum gate model / adiabatic / annealing / classical
   parallel / nonuniform. A cost bound only means something inside its
   model.
2. **Accounting.** Per-input serial time, amortized over many inputs,
   area-time, or nonuniform advice. A smaller number in a weaker
   accounting is not a faster algorithm.
3. **Resource.** Time, space, qubits, depth, physical qubit-hours. A
   model can win on one and lose on another.

Notation: `b = log_2 N`, `L_N[alpha,c] = exp((c+o(1))(ln N)^alpha
(ln ln N)^{1-alpha})`, and `L[c] = L_N[1/3,c]`. A method "beats `1.923`"
only if it is a classical per-input serial algorithm with `c < 1.923`;
to be a new classical record it must also beat `1.9019`.

## 0. Summary

| Model | Cost of factoring | Classical `L[1/3,c]` win? | What it actually buys |
|---|---|---|---|
| Shor, gate model | `poly(b)` gates, `O(b)` logical qubits | **No** (quantum) | model change to `BQP` |
| Shor, fault-tolerant RSA-2048 | `~2×10^7` physical qubits, 8 h (2021); `<10^6` physical, `<1` week (2025) | **No** | physical qubit-hours |
| Quantum walk / Grover | `O(sqrt(M))` unordered search | **No** | at best a square root on one search term |
| Annealing, native Ising encoding | no asymptotic bound; runtime `~1/Delta_min^2` | **No** | ~18-bit hardware demos |
| Adiabatic QC (universal) | `BQP` with polynomial overhead | **No** (quantum) | asymptotically the same as Shor |
| Reversible classical | polynomial time/space overhead | **No** | space-time product |
| Parallel / `NC` | polylog depth, subexponential size known; no `NC` algorithm | **No** | depth-versus-work tradeoff |
| Batch NFS | area-time `L[1.704]`, area `L[1.181]` | **No** (area-time) | AT product, not time |
| Advice / nonuniform | `L[1/3,O(1)]` plus `b+k+O(log b)` bits of advice | **No** | removes randomness, not the exponent |
| Factory (shared precomputation) | `L[1.639]` per target after `L[2.007]` | **Yes, amortized** | shared precomputation |
| Generic ring model | no polynomial algorithm | **No** | no-go for purely ring-algebraic attacks |
| Algebraic oracle (algebrization) | barrier only | **No** | no-go for a class of proof techniques |
| Abelian HSP / order oracle | quantum `poly(log N)` queries; classical `Omega(sqrt(ord))` | **No** (quantum) | oracle separation |

The two headlines:

- **No non-classical model gives a classical per-input `L[1/3,c]`
  improvement.** Shor is polynomial in the quantum model. It does not
  produce a classical algorithm, and therefore does not produce a
  classical constant below `1.923` (or below `1.9019`).
- **The only models here that do give a classical asymptotic improvement
  are accounting models, not new physics**: shared precomputation
  (`1.6386` per target) and area-time (batch NFS, `1.704` AT). Both are
  amortized/shared-cost statements and both are already in the classical
  literature surveyed in [sub-190-survey.md](sub-190-survey.md).

## 1. Shor's algorithm and resource estimates

### 1.1 Model and complexity

Shor's algorithm is a bounded-error quantum polynomial-time (`BQP`)
algorithm. It reduces factoring to order finding: choose `a` at random,
use quantum phase estimation on the unitary `|y> -> |a y mod N>` to
recover `r = ord_N(a)`, then take
`gcd(a^{r/2} - 1, N)`. The quantum part is a period-finding subroutine;
all arithmetic post-processing is classical polynomial time. See
[Shor 1994/1997](https://arxiv.org/abs/quant-ph/9508027).

- **Gate count:** `O(b^2 log b log log b)` quantum gates with fast
  modular multiplication, on `O(b)` logical qubits (Shor, §5).
- **Model:** quantum circuit with bounded error. Success probability is
  made `1 - 2^{-poly(b)}` by repetition.
- **Classical post-processing:** polynomial in `b`.

So in the quantum model the cost is `poly(b)`. Since the input size is
`b = log_2 N`, this is `poly(log N) = L_N[0,O(1)]`: polylogarithmic in
`N`, and asymptotically smaller than every `L_N[1/3,c]`. The point is
that the bound lives in the quantum model; the `L`-scale placement alone
says nothing about classical algorithms.

### 1.2 Resource estimates

Logical gate counts are not the engineering question. The estimates that
matter are fault-tolerant, surface-code costs:

| Reference | Logical algorithm | Physical qubits | Wall time | Target |
|---|---|---:|---:|---|
| [Beauregard 2003](https://arxiv.org/abs/quant-ph/0205095) | `2n+3` qubits, `O(n^3 log n)` gates, depth `O(n^3)` | — | — | abstract |
| [Häner–Roetteler–Svore 2017](https://arxiv.org/abs/1611.07995) | `2n+2` qubits, Toffoli-based multiplication | — | — | abstract |
| [Gidney–Ekerå 2021](https://arxiv.org/abs/1905.09749) | windowed arithmetic, coset representation | `~2×10^7` | `~8` hours | RSA-2048 |
| [Gidney 2025](https://arxiv.org/abs/2505.15917) | cheaper arithmetic and surface-code constructions | `<10^6` | `<1` week | RSA-2048 |

Two readings of this table are both wrong. The first is "20 million
qubits means factoring is easy": the estimate assumes a fault-tolerant
machine with a physical error rate below the surface-code threshold and
a code distance chosen for the full computation; it is a statement about
engineering, not about asymptotic complexity. The second is "the 2025
paper halved the constant": these are constant-factor and
physical-overhead improvements to the *same* polynomial quantum
algorithm. Neither changes the classical `L[1/3,c]` landscape by one
digit.

### 1.3 What Shor does **not** imply for the classical constant

**Shor is not a classical constant.** The classical constant `c` in
`L_N[1/3,c]` is defined for classical algorithms. Shor supplies none, so
the phrase "Shor gives `c = 0 < 1.923`" is a category error, not a
theorem. The correct comparison is across models: a polynomial *quantum*
algorithm versus a subexponential *classical* one. Fix the classical
model — no quantum hardware, no nonuniform advice, one input from
scratch — and Shor changes nothing: the best constant remains `1.9019`.

The only classical consequence of Shor is a *simulation* bound. Since
`BQP ⊆ PP` ([Adleman–DeMarrais–Huang 1997](https://doi.org/10.1137/S0097539795293639))
and `PP ⊆ PSPACE`, a classical machine can simulate the quantum
computation in polynomial space, or in exponential time by writing out
the state vector. That is a space/time tradeoff, not a
subexponential-time factoring algorithm. No classical algorithm with
`c < 1.923` follows from Shor, and none is expected to: dequantizing
Shor would put factoring in `BPP`.

## 2. Quantum walks and annealing

### 2.1 Quantum walks: a square root, not a new exponent

Quantum walks give a quadratic speedup for *search* and for some
graph-structured problems. Grover's algorithm finds a marked item among
`M` in `O(sqrt(M))` queries
([Grover 1996/1997](https://doi.org/10.1103/PhysRevLett.79.325));
quantum-walk search and element distinctness give related polynomial
speedups, e.g. `O(N^{2/3})` for element distinctness
([Ambainis 2003](https://doi.org/10.1142/S0219749903000383);
[Childs–Goldstone 2004](https://doi.org/10.1103/PhysRevA.70.022314)).

For factoring, the relevant comparison is:

- Unstructured search over candidate divisors `<= sqrt(N)` is
  `O(N^{1/4})` with Grover. That is still exponential in `b`, and far
  worse than GNFS.
- Relation collection in NFS is not a pure search problem: it is a
  smoothness-counting problem over a sieve box. A square-root speedup on
  a search component would at best halve the exponent of that component,
  not change the `L[1/3]` shape, and it is dominated by simply running
  Shor.

No peer-reviewed quantum-walk factoring algorithm is known with an
asymptotic advantage over Shor. If a quantum computer is available, Shor
already solves the problem in polynomial time; a walk algorithm can only
be interesting as a lower-resource implementation, which is a
qubit/depth tradeoff, not a classical constant.

### 2.2 Annealing and the adiabatic model

Two different things are often called "quantum annealing":

1. **The adiabatic model (AQC).** A system is prepared in the ground
   state of an easy Hamiltonian and slowly deformed into the ground state
   of a problem Hamiltonian. The runtime is governed by the minimum
   spectral gap `Delta_min`: roughly `O(1/Delta_min^2)` for a linear
   schedule, up to polynomial factors. AQC is **universal**:
   [Aharonov–van Dam–Kempe–Landau–Lloyd–Regev 2007](https://arxiv.org/abs/quant-ph/0405098)
   show it simulates any `BQP` circuit with polynomial overhead.
   Consequently there *exists* an adiabatic factoring algorithm with
   Shor-equivalent asymptotic resources. That is an existence statement
   about a carefully constructed Hamiltonian, not about the natural
   factoring Hamiltonian.
2. **Hardware annealing (D-Wave and similar).** An open, finite-temperature
   device that minimizes an Ising Hamiltonian. It is not the ideal AQC
   model, and universality does not transfer to it.

The factoring demos use the second setting. The standard encoding writes
`N = p q` in binary, expands the multiplication into carry and
connective variables, and minimizes the squared constraint system; this
is a degree-4 pseudo-Boolean problem, quadratized into an Ising model.
[Dridi–Alghassi 2017](https://doi.org/10.1038/srep43048) used Gröbner
bases to reduce the Hamiltonian and factored all bi-primes up to about
`2×10^5` (roughly 18 bits) on a D-Wave 2X; [Jiang et al. 2018](https://doi.org/10.1038/s41598-018-36058-z)
report similar small-instance experiments. These are honest hardware
demonstrations. They are not asymptotic evidence: the instances are tiny,
the encoding is chosen per size, and the runtime is set by an
uncontrolled gap.

The load-bearing question for a *speedup* is whether `1/Delta_min` is
polynomial in `b` for the factoring family. Nothing proves it, and the
generic behavior of these spin-glass-like encodings is a shrinking gap
(often a first-order transition), so the empirical scaling is consistent
with exponential annealing time. A polynomial-gap theorem would be a
major result; it is not known.

A related caution applies to small "factored 15" claims: compression and
prior knowledge can make an instance trivial without exercising the
algorithm. See
[Smolin–Smith–Vargo 2013](https://doi.org/10.1038/nature12290) and the
5-qubit Kitaev-style demonstration of
[Monz et al. 2016](https://doi.org/10.1126/science.aad9480).

## 3. Reversible and parallel models

### 3.1 Reversibility

Classical computation can be made reversible with polynomial overhead:
[Bennett 1973](https://doi.org/10.1147/rd.176.0525) and the time-space
tradeoffs of [Bennett 1989](https://doi.org/10.1137/0218053). The clean
structural statement is that reversible space equals deterministic
space: [Lange–McKenzie–Tapp 2000](https://doi.org/10.1006/jcss.1999.1672).

Consequences for factoring:

- Reversibility is a *space* constraint, not a time-exponent win. It
  changes constants and the time-space product, not the `L[1/3,c]`
  exponent.
- It is nevertheless relevant to this repo's space accounting: the
  sieving and linear-algebra phases have separate space exponents
  ([cogentic-extractor-space.md](cogentic-extractor-space.md),
  [cogentic-space-exponents.md](cogentic-space-exponents.md)). A
  reversible implementation of those phases is a different point on the
  same time-space frontier.
- Quantum circuits are reversible by construction. The reversibility of
  the circuit is part of why the gate counts in §1.2 are what they are;
  it is not an independent source of speedup.

**Verdict:** no classical `L[1/3,c]` improvement; a space/time tradeoff.

### 3.2 Parallelism

Factoring is not known to be in `NC`, and no polylog-depth
polynomial-size circuit family is known. The best structural upper bound
is [Sorenson 1994](https://doi.org/10.1006/inco.1994.1021): polylog-depth
*probabilistic* Boolean circuits of subexponential size completely factor
`n`-bit integers (and compute discrete logarithms). So factoring has
extremely shallow circuits at the cost of subexponential *work* — which
is worse total work than NFS, not better.

For NFS itself, relation collection parallelizes almost perfectly, but
the sparse linear algebra over `GF(2)` is the parallel bottleneck:
Wiedemann/Lanczos is `C^{2+o(1)}` total work and does not become
polylog-depth. Parallelism therefore moves the cost into area and depth
without changing the total-work constant.

The classical accounting model that makes this precise is **area-time**.
[Bernstein–Lange, Batch NFS](https://eprint.iacr.org/2014/921) factors a
batch of `L[0.5]` same-size integers with

```
circuit area   L[1.181]
total time     L[1.022]
area-time/key  L[1.704]
```

`1.704` is an AT product, not a serial RAM time, and it is not comparable
with MNFS `1.9019` or factory `1.6386`.

**Verdict:** no classical `L[1/3,c]` improvement; a depth/area tradeoff.

## 4. Advice and nonuniform models

### 4.1 What advice can and cannot do

A nonuniform model allows a separate advice string for each input length
`b`. Two different things must be separated:

- **Length advice** (`P/poly`). The advice depends on `b` but not on
  `N`. It cannot simply encode the answer: one string must work for all
  `2^b` inputs of that length. Whether factoring is in `P/poly` is not
  known, and no polynomial-size circuit family is known.
- **Instance advice.** If the advice may depend on `N`, it can be a
  factor, and factoring becomes trivial. This is the "cheating" model and
  is not what `P/poly` means.

Factoring's search version is in `FNP` (a factorization is a
polynomial-length witness, checked by multiplication and primality
testing). Its decision version — "does `N` have a factor in `[a,b]`?" —
is in `NP ∩ coNP`: a factor is an `NP` witness, and a full factorization
with primality certificates is a `coNP` witness. Since `P/poly`
contains undecidable languages, membership in `P/poly` is not by itself
an algorithm. A polynomial-size circuit family for factoring would be a
major structural statement, but it would not give a uniform
`L[1/3,c]` improvement, and a *constructible* family would already be a
polynomial-time algorithm.

### 4.2 The repo's finite-advice result

The randomized line has a concrete nonuniform statement. From
[cogentic-extractor-advice.md](cogentic-extractor-advice.md):

> **One advice string of `b + k + O(log b)` bits** generates polynomially
> many trials that completely factor every `N < 2^b` in `L_{2^b}[1/3,O(1)]`
> bit operations per input. The decoder is uniform; the advice choice is
> nonuniform.

The companion [cogentic-finite-coins.md](cogentic-finite-coins.md) gives
the list-of-seeds version: for each length, `b+1` independent seeds
suffice simultaneously for all composites of that length, by a union
bound, under the paper's smoothness/GRH hypotheses. There is also a
matching lower bound for generic dense tests: advice width `b + k - s`
for a budget of `2^s` trials.

What this buys is **derandomization**, not a smaller exponent. The
advice replaces the random seed; it does not shorten the `L[1/3,O(1)]`
work, and locating the advice uniformly and within the same time bound
is explicitly left open. In the language of §0: advice changes the
*uniformity* row, not the *time* row.

### 4.3 Quantum advice

If the advice itself may be quantum, the relevant class is `BQP/qpoly`.
[Aaronson 2005](https://doi.org/10.4086/toc.2005.v001a001) shows
`BQP/qpoly ⊆ PP/poly`, so polynomial-size quantum advice does not
collapse factoring into an efficient classical class either. This is a
containment, not a factoring algorithm; it reinforces the pattern that
advice trades uniformity for nothing in the time exponent.

### 4.4 Verdict

No classical `L[1/3,c]` improvement from advice as such. The one
advice-like model that *does* improve classical per-input cost is shared
precomputation, which is really the factory model of §6.1: the table is
advice that has been paid for once and is reused across many inputs.

## 5. Algebraic oracle models

### 5.1 Generic ring model

The generic ring model lets an algorithm use only the ring operations
`+`, `-`, `*`, `/` and equality on `Z_N`, with no access to the binary
representation. [Aggarwal–Maurer 2009](https://eprint.iacr.org/2008/260)
prove that, in this model, inverting RSA and factoring are equivalent: a
generic ring algorithm that breaks RSA can be converted into a factoring
algorithm, and conversely. Under the standard assumption that factoring
is hard, no efficient generic ring algorithm breaks RSA.

This is a **no-go**, and a useful one: it says a purely algebraic
shortcut — one that treats `Z_N` as an abstract ring — does not exist.
It does not bound algorithms that exploit the bit representation, which
is exactly what NFS, ECM and the sieve methods do. Shor also does not
live in this model: its speedup comes from the additive structure used
by the quantum Fourier transform, not from ring algebra alone.

### 5.2 Algebraic oracles and algebrization

An **algebraic oracle** in the sense of
[Aaronson–Wigderson 2008/2009](https://doi.org/10.1145/1490270.1490272)
answers queries not only to a Boolean function `A` but to its low-degree
(multilinear) extension over any field extension. The resulting
*algebrization* barrier shows that a large class of proof techniques —
relativizing plus arithmetizing — cannot resolve `P` versus `NP`, and
more generally cannot prove the circuit lower bounds that would be
needed to separate the relevant classes.

For factoring, the correct reading is narrow:

- Algebrization is a barrier on **proof techniques**, not a statement
  that factoring is hard or easy. It gives no algorithm and no constant.
- The modular-exponentiation map `x -> a^x mod N` is not a low-degree
  polynomial over a field, so an algebraic oracle does not model Shor's
  access to it. The barrier therefore does not rule out quantum
  speedups of the Shor type.
- Conversely, it does not rule out a classical algorithm either. It says
  that certain *lower-bound* strategies cannot work, which is why the
  absence of a classical `L[1/3]` lower bound is not for want of trying.

### 5.3 The abelian hidden subgroup / order oracle

Factoring reduces to order finding, which is an instance of the abelian
hidden subgroup problem (HSP) over `Z`. In the oracle model where the
algorithm may query `f(x) = a^x mod N`:

- **Quantum:** `poly(log N)` queries (Shor; Kitaev's phase estimation,
  [Kitaev 1995](https://arxiv.org/abs/quant-ph/9511026)).
- **Classical:** `Omega(sqrt(ord_N(a)))` queries, by the birthday bound;
  in the generic group model this is
  [Shoup's `Omega(sqrt(p))` bound](https://www.shoup.net/papers/dlbounds1.pdf).

So the oracle separation is exponential: `2^{b/2}` classical queries
versus `poly(b)` quantum. That is a genuine separation *of the oracle
problem*, and it explains why black-box classical methods cannot beat
`sqrt` on the order. It is not a classical factoring algorithm: to get
an algorithm you must replace the oracle by actual arithmetic, and that
is where NFS lives. The oracle separation says the arithmetic structure
must be exploited; it does not say how.

### 5.4 Verdict

All three are **no-go or explanatory** models. None gives a classical
`L[1/3,c]` improvement. Their value is negative: they tell you which
directions (purely ring-algebraic attacks, purely black-box order
search, algebrizing lower-bound proofs) cannot produce one.

## 6. Which model could plausibly give a classical asymptotic improvement?

### 6.1 The one that already does: shared precomputation

The factory model is classical and already delivers a genuine asymptotic
improvement *in its accounting*. Coppersmith's factorization factory
precomputes the rational side once for a bit size:

```
precomputation   L[2.0069]
per target       L[1.6386]
```

**Exact assumption:** many integers of the same bit size share the
one-time precomputation; the precomputation is charged once, not to each
target. A single input from scratch pays `max(2.0069, 1.6386) = 2.0069`
and is *worse* than MNFS. The `1.6386` is not a per-input bound.

Batch NFS is the same phenomenon in area-time: `1.704` per key is an AT
product for a batch of `L[0.5]` integers, not a serial time. Both are
surveyed in [sub-190-survey.md](sub-190-survey.md), §3.2–3.3.

This is the honest answer to "is there any alternative model that gives
a classical asymptotic improvement?" — **yes, but only by changing what
is being amortized.** It is not a new computational model and it does not
beat `1.9019` per input.

### 6.2 Constructible advice: circular

If a polynomial-size advice family for factoring were *constructible* in
polynomial time, factoring would be in `P`. If it were constructible in
`L[1/3,c']` time, the construction cost would fold into the runtime, so
it is an improvement only if `c'` is already below the search cost. So
"advice gives a classical improvement" is true only in the trivial sense
that the advice is a precomputed algorithm. There is no free lunch: the
difficulty moves into constructing the advice.

### 6.3 Dequantization of Shor: the only quantum-to-classical route

The only way the quantum model could yield a *classical* asymptotic
improvement is **dequantization**: a classical algorithm that reproduces
Shor's period finding. The exact assumption is:

> There is a classical algorithm that, given `N` and `a` in binary, finds
> `ord_N(a)` in `poly(log N)` time.

Equivalently, the decision version of factoring is in `BPP`. This is a
well-defined target, but there is no positive evidence for it. The oracle
lower bound of §5.3 shows that the **black-box** version is impossible, so
any dequantization must exploit the binary arithmetic of `Z_N` in a way
that black-box methods — and, so far, NFS — do not. The
quantum-inspired classical algorithms of the Tang line dequantize quantum
*linear algebra*, not Shor; no analogous dequantization of the abelian HSP
is known.

### 6.4 A polynomial gap for annealing: the other conditional route

A polynomial-time annealing algorithm would follow from:

> For the factoring Ising family, `1/Delta_min = poly(b)` along the
> adiabatic schedule.

Nothing proves this, and the generic behavior of these encodings is a
shrinking gap. Even if it held, it would be a *quantum* polynomial-time
algorithm, not a classical one; it would not lower the classical
constant.

### 6.5 Assumption table

| Claim | Exact assumption | Status |
|---|---|---|
| Factory `1.6386`/target | many same-size inputs; `L[2.0069]` precomputation charged once | heuristic, published |
| Batch NFS `1.704` AT | batch of `L[0.5]` same-size inputs; area-time, not time | heuristic, published |
| Advice `b+k+O(log b)` bits | advice depends on `b`, not on `N`; nonuniform choice, uniform decoder | conditional on the paper's hypotheses |
| Factoring in `P/poly` | poly-size circuit family exists; no constructibility | open; not an algorithm |
| Dequantized Shor | classical `poly(log N)` order finding from `N,a` in binary | open; black-box lower bound against |
| Poly-gap annealing | `1/Delta_min = poly(b)` for the factoring Ising family | open; empirically unfavorable |

## 7. Consequences for the repo's program

1. **The classical ledger is untouched.** None of the models in §1–5
   changes the binding rows of the r44/MNFS ledger. The levers remain
   those in [sub-190-survey.md](sub-190-survey.md) §9.4: cheaper
   rational-smooth enumeration, or sparse linear algebra with exponent
   below `2`.
2. **Do not compare across accountings.** `1.6386` (amortized per
   target), `1.704` (area-time), `1.9019` (per-input serial), and
   `poly(b)` (quantum) are four different numbers in four different
   models. A table that puts them in one column is wrong.
3. **Quantum is a model change, not a constant.** If the goal is a
   classical `L[1/3,c]`, Shor is irrelevant to that goal: it changes the
   model, not the classical constant.
4. **Advice is already formalized here.** The finite-advice theorem
   ([cogentic-extractor-advice.md](cogentic-extractor-advice.md)) is the
   right place to look for nonuniform statements; it explicitly leaves
   uniform construction open, which is the honest boundary.

## 8. Status and caveats

- Shor's polynomial bound and the `2n+3` / `2n+2` circuit sizes are
  standard. The fault-tolerant numbers are engineering estimates for a
  specific architecture, not theorems about all quantum computers.
- `1.923`, `1.9019`, `1.6386`/`2.0069` and `1.704` are the classical
  constants from [faster-factoring-landscape.md](faster-factoring-landscape.md)
  and [sub-190-survey.md](sub-190-survey.md); they are heuristic except
  where noted, and the `1.704` is area-time.
- The annealing demos are small-instance experiments. No peer-reviewed
  work establishes a polynomial gap, and the encodings are not the
  universal AQC construction.
- The generic-ring and algebrization results are restricted-model
  statements. They are no-go theorems for classes of attacks or proof
  techniques, not lower bounds for factoring.
- The finite-advice statements are conditional on the Cogentic paper's
  hypotheses and the repo's smoothness/GRH inputs; they are not
  independent theorems about factoring.
- "Faster" in this note means a smaller heuristic `c` in `L_N[1/3,c]` for
  a classical per-input algorithm, unless a different accounting is
  named explicitly.
