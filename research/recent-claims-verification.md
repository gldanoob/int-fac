# Recent claims of faster classical factoring (2024–2026): verification

Status: 30 November 2026. This note checks recent preprints, AI-generated
manuscripts, blog posts and code that claim a classical, general-integer
factoring algorithm with an `L_N[1/3,c]` constant below `1.90`, or with
complexity below `L_N[1/3]`. It is a companion to
[faster-factoring-landscape.md](faster-factoring-landscape.md) and
[sub-190-survey.md](sub-190-survey.md); the landscape and ledger are not
repeated here. A parallel search note, [sub-190-search.md](sub-190-search.md),
reaches the same headline for the 2020–2026 NFS/factory literature; this note
adds claim-level verification of the 2026 AI-generated and sub-`L[1/3]` claims.

Notation is the usual

```
L_N[alpha, c] = exp((c + o(1)) (ln N)^alpha (ln ln N)^(1-alpha)),   L[c] := L_N[1/3, c].
```

"Per-input" means the whole cost, including any precomputation, is charged to
one integer. "Amortized" means many same-size integers share a table or a
precomputation. "AT" means area–time, not serial RAM time. "Special form"
means `N` has a known small-height polynomial representation, e.g.
`N = a^e +/- b`. Quotations from PDFs are reproduced in ASCII/LaTeX;
mathematical symbols are transliterated, not character-for-character.

## 0. Bottom line

Across arXiv, the IACR ePrint Archive, Hexagon, GitHub, lab blogs, X, and the
public factoring discussion board, we found **no per-input, general-`N`,
classical claim of `L_N[1/3,c]` with `c < 1.90` that is both non-conditional and
independently verified**.

The claims in the 2024–2026 window fall into four groups:

1. **Amortized or batch `L[1/3]` constants below `1.90`.** These are real in
   their stated model but are not per-input bounds. The main new one is the
   Fan Factories working paper: `1.7929` per target after a one-GNFS-run
   precomputation, and `1.8839` per integer in a no-precomputation batch of
   `L[0.0213]` integers (total batch cost `1.9052`). Coppersmith's factory
   (`1.6386` after `2.0069`) and Batch NFS (`1.704` area–time per key) are the
   older baselines.
2. **Special-form, oracle, conditional or accounting-object constants below
   `1.90`.** The 2026 one-sided index NFS reports `1.526` and `1.211` rows, but
   only for special families; its general squarefree rows are `2.201`
   (constructive) and `1.923` (existence floor). SNFS `1.526` is the standard
   special-form baseline. The 2026 affine-root oracle `1.5803` and
   Rabin-padding oracle `1.5263` are not general factoring, and the internal
   `6^{1/3} = 1.8171` terminal-box value is an accounting object whose natural
   field-norm realization is `2.1165`/`2.2894`.
3. **Per-input general-`N` claims below `L[1/3]`.** The October–November 2026
   deterministic `N^{o(1)}` / `2^{O(n/sqrt(log n))}` claims are far stronger
   than a constant improvement. They are conditional on the unrefereed 2026
   "ETH is false" preprints, have no human expert review of the mathematical
   engine, and have astronomical constants. Their Lean artifacts are real and
   reproducible, but they verify formal statements built on that engine, not
   the engine's unrefereed mathematics.
4. **Claims that do not change the `L[1/3]` constant at all.** Cogentic's
   `L[1/3,105]` is an exponent improvement with a much worse constant; its
   deterministic companion is `L[3/4]`-type, not `L[1/3]`. The `factoring-connection`
   repository claims `L[1/2,c<1]`, `L[2/5]` and conditional `L[3/8]`, all with
   exponent at least `1/3` (or worse). Stănică's `N^{1/5}` improvement is a
   polynomial-exponent record, not an `L[1/3]` constant. The tensor-network
   Schnorr paper is numerical evidence, not an asymptotic theorem.

The only claims that could plausibly change the **per-input** picture in the
near term are a genuine improvement to the MNFS sieve/linear-algebra rows or a
complete proof of the counting engine behind the sub-`L[1/3]` claims. Neither is
present in the verified literature.

## 1. Verification checklist

A claim is counted as a per-input constant improvement only if all of the
following hold.

| Test | What to check |
|---|---|
| Model | Uniform classical RAM or Turing machine, bit operations; deterministic or explicitly randomized with a stated expectation. |
| Cost | The whole cost is charged to one input. Precomputation, tables, and shared work are included. |
| Scope | Arbitrary general `N`; not a special form, not a known factorization, not an oracle, not a promise on the factors. |
| Constant | The `c` in `L_N[1/3,c]` is below `1.9018836...`, not merely below `1.923`. |
| Proof | The analytic heuristics are either proved or explicitly stated as heuristics. A Lean-checked algebraic identity is not a proof of the heuristic. |
| Comparison | An AT number is not compared with a RAM number; a per-target marginal cost is not compared with a from-scratch cost. |

A sub-`L[1/3]` claim must additionally explain why it does not contradict the
Zhu–Lv–Liu framework lower bound
(`L(1/3,(32/9)^(1/3))` and exponent `>= 1/3` inside the standard NFS/tower
framework). Leaving the framework, e.g. by a #SAT counting engine, is allowed
in principle, but then the new engine is the load-bearing theorem.

## 2. Summary table

| Claim (source) | Stated scale | Per-input general `N`? | Model | Proof status | Verdict |
|---|---|---:|---|---|---|
| MNFS, Coppersmith 1993 | `L[1.9019]` | yes | heuristic RAM | standard NFS heuristics | best standard per-input heuristic benchmark; not below `1.90` |
| Fan factory, DeepMind 2026 | `1.7929` per target; `1.923` precompute | no | heuristic RAM | working paper; H1–H3; Lean identities | real amortized; single input `1.923` |
| Fan batch NFS, 2026 | `1.8839` per integer, batch `L[0.0213]` | no | heuristic RAM | same | batch; total `1.9052` |
| Coppersmith factory, 1993 | `1.6386` per target after `2.0069` | no | heuristic RAM | heuristic | amortized floor |
| Batch NFS, 2014 | `1.704` AT per key | no | AT circuit | heuristic | not RAM time |
| Index NFS, Robinson 2026 | `2.201`/`1.923` general; `1.526`/`1.211` special | partly | heuristic | AI-generated preprint | no general sub-`1.90` |
| Affine-root oracle, 2026 | `1.5803` | no | oracle | working paper | not factoring |
| Rabin-padding oracle, 2026 | `1.5263` | no | oracle | ePrint preprint | not factoring |
| Internal 3D terminal box, 2026 | `1.8171` accounting; `2.1165`/`2.2894` natural form | no | speculative | repo-local check | blocked, not a published algorithm |
| Cogentic randomized, 2026 | `L[1/3,105]` | yes | Las Vegas TM | unverified; Lean not at pinned commit | exponent `1/3`, constant worse |
| Cogentic deterministic, 2026 | `exp(3(ln N)^{3/4})` | yes | deterministic TM | unverified | not `L[1/3]` |
| Rudich–Rousseau, 2026 | `N^{o(1)}` | yes | deterministic TM2 | Lean; engine unrefereed | sub-`L[1/3]`, conditional |
| Shunia, 2026 | `2^{O(n/sqrt(log n))}` | yes | deterministic TM | paper; OpenAI theorem | sub-`L[1/3]`, conditional |
| Tulsyan, 2026 | `2^{O(n/sqrt(log n))}` | yes | deterministic TM | Lean; Anthropic theorem | sub-`L[1/3]`, explicitly conditional |
| `factoring-connection`, 2026 | `L[1/2,0.919]`, `L[2/5]`, cond. `L[3/8]` | yes | randomized | internal AI audit | not sub-`L[1/3]` |
| Stănică, 2026 | `N^{1/5} exp(-...)` | yes | deterministic | preprint | not `L[1/3]` |
| Tensor-network Schnorr, 2024/26 | numerical polynomial fit | no theorem | numerical | peer-reviewed PRA | empirical only |

The per-input frontier remains MNFS at
`((92+26 sqrt(13))/27)^{1/3} = 1.9018836118...`, only `0.0018836...` above
`1.90`. No non-conditional 2024–2026 claim in the table moves that frontier.

## 3. The only sub-`1.90` `L[1/3]` constants: amortized and batch

### 3.1 Fan factory: `1.7929` per target after a `1.923` precomputation

**Source.** Dvijotham, Heninger, Jones, Kohli, Kozlovskii, Kushagra,
Pabbaraju, Stanforth, Thakurta, Thomé, Tomasev, Wagner, *Fan Factories:
Multiple Number Fields in Factorization Factories and Batch NFS*, Google
DeepMind working paper, 5 November 2026,
[PDF](https://storage.googleapis.com/deepmind-media/papers/Fan_Factories_Multiple_Number_Fields_in_Factorization_Factories_and_Batch_NFS.pdf).

**Exact claim.**

> **Theorem 3.3 (Fan factory).** Assume H1–H3, and let `L[c]` be the
> precomputation budget. (a) *Improvement.* If `c_MNFS < c < c_tr`, then
> `F(c) < min{c_MNFS, F_1(c)}`: the fan factory factors each target faster than
> every previously known method with the same budget, and its optimal fan has
> `L[tau]` polynomials with `tau > 0`. With a budget of one GNFS run,
> `F(c_GNFS) ≈ 1.7929`.

The abstract states the same result more informally:

> With a budget of one factorization, each further integer costs
> `L_N[1/3, 1.793]`.

**Model and constant.** Heuristic unit-cost RAM; `L[c]` time. The
precomputation is `L[1.923]` (one GNFS run); each further target is `1.7929`.
The single-input cost is therefore

```
max(1.923, 1.7929) = 1.923,
```

not `1.7929`. For `M = L[mu]` targets the total is
`L[max(1.923, 1.7929 + mu)]` and the average per target is
`max(1.923 - mu, 1.7929)`. The average drops below `1.90` only for
`mu > 0.023`, after a full GNFS-cost precomputation.

**Proof status.** The paper assumes the standard NFS heuristics H1–H3:
smoothness probabilities, the RAM cost model, and square-root/fruitfulness.
The algebraic identities and exact feasibility witnesses behind the closed
forms are Lean-checked, but the analytic heuristics are not proved and the
paper is not peer-reviewed. The calculus/stationarity arguments are proved in
the text and checked numerically, not in Lean. No implementation is reported.

**Verdict.** This is a genuine **amortized per-target** improvement, and the
largest credible new `L[1/3]` constant in the window. It is not a per-input
general-`N` bound and must not be compared directly with MNFS `1.9019` for one
integer. The paper says so explicitly: "One integer. With nothing to share, the
fan factory is MNFS... Nothing changes for a single integer."

### 3.2 Fan batch NFS: `1.8839` per integer in a batch

**Exact claim.**

> **Theorem 3.4 (Fan batch NFS).** Assume H1–H3, and let `L[mu]` targets be
> factored together without precomputation. ... If `0 < mu < 0.2785`, it is
> strictly smaller than both `c_MNFS` and the exponent `c_B^{(1)}(mu)` of batch
> NFS with one polynomial per target; if `mu >= 0.2785`, one polynomial per
> target is optimal.

The abstract adds: "For batches of integers factored together without
precomputation, the exponent per integer improves by at most `0.018`."

**Model and constant.** Heuristic RAM, batch of `L[mu]` integers. The best
per-integer value is `1.8839` at `mu ≈ 0.0213`, a gain of `0.0180` over MNFS.
The **total** batch exponent is `1.8839 + 0.0213 = 1.9052`, which is above
MNFS `1.9019`. The per-integer figure is an amortization over the batch, not a
single-input bound.

**Proof status.** Same as the fan factory: H1–H3, working paper, Lean checks
only the algebraic closed forms and feasibility witnesses.

**Verdict.** `1.8839 < 1.90` is real as a per-integer exponent for a batch of
`L[0.0213]` integers, but the total work is `1.9052` and the claim is not
per-input. Citing `1.8839` as "general factoring below `1.90`" is an
amortization error.

### 3.3 Coppersmith factory and Batch NFS: the older amortized/AT baselines

**Coppersmith's factorization factory.** The Fan Factories paper summarizes it
exactly:

> Coppersmith's factorization factory precomputes the rational side of the
> sieve once, at cost `L_N[1/3, 2.007]`, and then factors each integer in time
> `L_N[1/3, 1.639]`.

The per-target `1.6386` is real after a `2.0069` precomputation. From scratch
the cost is `max(2.0069, 1.6386) = 2.0069`, worse than GNFS. It is the
unlimited-precomputation floor, not a per-input bound. Source:
Coppersmith, "Modifications to the number field sieve", *J. Cryptology* 6
(1993), 169–180, [DOI](https://doi.org/10.1007/BF00198464).

**Batch NFS.** Bernstein–Lange, *Batch NFS*, SAC 2014,
[ePrint 2014/921](https://eprint.iacr.org/2014/921):

> ... a "batch NFS" circuit of area `L^{1.181...+o(1)}` factors
> `L^{0.5+o(1)}` separate `B`-bit RSA keys in time `L^{1.022...+o(1)}`. ...
> The circuit's area-time product (price-performance ratio) is just
> `L^{1.704...+o(1)}` per key.

`1.704` is an AT product per key, not a serial RAM time. The circuit area is
`L[1.181]`; a serial implementation that pays for the area is not described by
`1.704` alone. This is the classic AT-vs-RAM trap.

**Lee–Venkatesan is not a full `1.9019` factoring theorem.** Lee and Venkatesan
give a rigorous randomized analysis of the NFS relation/congruence phase at the
GNFS constant `1.923`, with an MNFS extension at `1.90188`, but complete factor
extraction is conditional (their Conjecture 7.1, for semiprimes `p,q = 3 mod 4`).
It is a rigorous relation-phase result, not an unconditional factoring
algorithm, and it does not by itself give a per-input `L[1/3,1.9019]` bound.

## 4. Special-form and conditional constants below `1.90`

### 4.1 The 2026 one-sided index NFS

**Source.** Oisin Robinson, *An Index-Based Number Field Sieve for Integer
Factorization*, IACR ePrint 2026/3085, 27 November 2026 (revised 29 November),
[https://eprint.iacr.org/2026/3085](https://eprint.iacr.org/2026/3085).

**Exact abstract claim.**

> We present a one-sided Number Field Sieve (NFS) for factoring composite
> integers `n` by exploiting the equation-order index `[O_K : Z[alpha]]`
> inside a single algebraic number field `K = Q(alpha)`, eliminating the
> rational side and the two-sided resultant gluing of the classical NFS. ...
> Whenever `gamma` lies in `Z_p[alpha]` for some prime factors of `n` and
> outside it for others, we can split `n` without computing `O_K`.

The ePrint note designates the work "Predominantly AI-generated work" and says
the key insight was suggested by Google Gemini 4 Neon.

**Constants.** The abstract does not state the complexity table. The paper's
own table, as recorded in [sub-190-survey.md](sub-190-survey.md) §4.4, is:

| Target class | Polynomial height | Constant | Status |
|---|---|---:|---|
| General squarefree `n = pq`, fixed-`m` LLL | `n^{3/(d+1)}` | `(32/3)^{1/3} = 2.201` | slower than GNFS |
| General squarefree `n = pq`, existence floor | `n^{2/(d+1)}` | `(64/9)^{1/3} = 1.923` | matches GNFS |
| General `n = p^2 q`, fixed-`m` LLL | `n^{2/(d+1)}` | `1.923` | matches GNFS |
| General `n = p^2 q`, nonlinear selection (open) | `n^{1/(d+1)}` | `(32/9)^{1/3} = 1.526` | conditional |
| Special flat index-form `n = pq` | `n^{1/(d-1)}` | `1.526` | constructive, special form |
| Special balanced `n = p^2 q = abs(Delta(f))` | `n^{1/(2d-2)}` | `(16/9)^{1/3} = 1.211` | special, coarse split known |

**Verdict.** For general squarefree `n` the paper's own constructive row is
`2.201`, and even an oracle at the existence floor only matches `1.923`. The
`1.526` and `1.211` rows are special-form rows. The `1.211` row also assumes
the generator already knows the coarse split of `n = p^2 q`. A `1.211` constant
would be below the Zhu–Lv–Liu framework floor `1.526`, so within that framework
it cannot be presented as a general NFS constant; the paper avoids the
contradiction only by restricting to the special family. This is exactly the "special-form method
presented as general" failure mode to watch for.

### 4.2 SNFS and Kirchner's conditional `1.211`

SNFS is the standard special-form baseline: for `N = f(m)` with small-height
`f`, the constant is `(32/9)^{1/3} = 1.5262856...`, heuristic. It does not
cover general `N`.

Kirchner's 2018 "NFS factorization: new hopes" describes techniques that, if a
suitable family of number fields exists, would factor a **special** integer in
time `L[1/3,(16/9)^{1/3}] = 1.211...`; the paper explicitly says none of the
techniques is proved to work for a concrete family. It is a conditional
special-form hope, not a general algorithm. Source:
[Math-Net](https://mathnet.ru/eng/pdma386).

Two further special-form traps. Pollard's "factoring with cubic integers" and
the special-form integer cubic sieve apply to numbers such as `x^3 + k` or
Cunningham numbers; the 1993 NFS book quotes `L_n[1/3,c']` with
`sqrt(2/3) <= c' < 1` there, but the method is special-form only. The
function-field sieve and its variants (`FFS`/`SNFS` `1.5263`, `exTNFS`
`1.7472`, `MexTNFS` `1.7114`) are finite-field discrete-logarithm algorithms
in `F_{q^n}`; the known characteristic and subfield structure do not transfer
to `Z`. See [sub-190-search.md](sub-190-search.md) §§"Cubic and algebraic
sieves" and "Function-field-sieve analogues".

### 4.3 Why these do not contradict the framework lower bound

Zhu, Lv and Liu claim that inside the standard NFS/tower framework the
complexity cannot go below `L(1/3,(32/9)^{1/3}) = 1.526...` and the exponent
cannot be below `1/3`. Their theorem is a framework theorem, not a lower bound
for all factoring algorithms. A verification caution: the parallel search note
observes that the publicly available appendix proves the exponent `>= 1/3`, not
necessarily the `1.526` constant, so the constant floor should be treated as
claimed rather than independently verified. In either reading it is a
framework theorem. The index NFS is a different one-sided architecture, and its
sub-`1.526` rows are special-form, so it does not contradict the bound. A
**general** `1.211` claim in an NFS-like framework would contradict it and
should be treated as invalid until the framework assumption is explicitly
escaped.

### 4.4 Oracle-assisted affine-root and Rabin-padding claims

Two 2026 claims produce constants below `1.90` in models that are not general
integer factoring. They are easy to misquote because the papers are about
"faster roots" and "factoring with an oracle".

| Claim | Constant | Model | Why it is not a general factoring bound |
|---|---:|---|---|
| JNT/Dvijotham et al., affine-root oracle (2026) | `1.5803` | oracle-assisted `e`-th-root computation | The oracle supplies affine roots; the per-root exponent does not recover the factorization. The paper reports heuristics H1–H5 and no cryptographic-size run. |
| Buzățoiu–Maimuț–Naccache, affine-padding Rabin oracle (2026) | `1.5263` | redundancy-constrained Rabin oracle, `e = 2` | A special oracle/padding model, not a general-`N` algorithm. |

Sources: the DeepMind working paper *Modular Roots from a Restricted Oracle:
Faster Affine Roots and a 1024-bit Computation* (5 November 2026),
[PDF](https://storage.googleapis.com/deepmind-media/papers/Faster_Affine_Root_and_a_1024bit%20Computation.pdf);
Buzățoiu, Maimuț and Naccache, *Affine-Padding Rabin-Oracle Factoring in
`L_n(1/3,(32/9)^{1/3})`*, [ePrint 2026/2256](https://eprint.iacr.org/2026/2256).
The [sub-190-search.md](sub-190-search.md) note records the model checks in
more detail. The constants are not comparable to MNFS `1.9019`.

### 4.5 The internal `6^{1/3} = 1.8171` higher-dimensional box is blocked

The repo's landscape note records a higher-dimensional terminal-box accounting
value:

```
r = 2: 1.922999
r >= 3: 6^{1/3} = 1.817121   (under rho = 1 and the g >= 1 box guard)
unguarded r = 3: 1.679895     (thin box; point count fails)
```

This is **not** a published algorithm, and the natural explicit `r = 3` field
norm does not reproduce it. The repo's [terminal-3d-form.md](terminal-3d-form.md)
check finds that for the genuine field norm of `alpha = a - b theta - c theta^2`
the coefficient scale is `M^{(r-1)(1+2H)}`, not `M^{1+2H}`. The explicit `r=3`
form therefore gives `(256/27)^{1/3} = 2.1165...` (thin box) or
`12^{1/3} = 2.2894...` (guarded), both worse than `1.923`. The `1.8171` object
is a ternary homogeneous accounting object, not a field norm: it has no prime
ideals, no child labels and no square certification. Treat it as a blocked
research target, not as a current constant claim. Source:
[sub-190-search.md](sub-190-search.md) §"Higher-dimensional lattice sieves and
terminal boxes" and [terminal-3d-form.md](terminal-3d-form.md).

## 5. The per-input general-`N` sub-`L[1/3]` claims

This is the most important new development in the window. Three artifacts
claim deterministic general factoring far below `L[1/3]`. They are not
"constant improvements"; if correct, they change the exponent. The parallel
search note's "no credible sub-`L[1/3]` method" verdict concerns the
NFS/factory/class-group literature; the ETH-derived claims below are a
separate, conditional category.

### 5.1 Rudich–Rousseau: `N^{o(1)}` in Lean

**Source.** Isaac Rudich and Louis-Martin Rousseau, *Deterministic Factoring in
Time `N^{o(1)}`*, Hexagon preprint 2610.00600v1, 29 October 2026,
[https://hexagonmath.org/2610.00600v1](https://hexagonmath.org/2610.00600v1);
Lean repository
[https://github.com/IsaacRudich/SubexponentialDeterministicFactoring](https://github.com/IsaacRudich/SubexponentialDeterministicFactoring).

**Exact claim (Theorem 1.1 of the paper).**

> Let `N in N` have an `n`-bit binary encoding. There is one deterministic
> Turing machine, with a finite alphabet, that takes in `N` and outputs
> `minFac(N)`, such that for every `k >= 1` there is a constant `C_k` for which
> it halts within `C_k 2^{n/k}` steps on every input of length `n`. Its running
> time is therefore `2^{o(n)} = N^{o(1)}`.

The formal statement in `Challenge.lean` is 13 lines and imports Mathlib only:

```lean
theorem subexponentialRate :
    ∃ M : FactoringMachine, ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ,
      FactorsWithin M (fun n => C * 2 ^ (n / k))
```

The repository reports no `sorry`, `admit`, `native_decide`, `unsafe` or new
axioms, and says `#print axioms` gives only `propext`, `Classical.choice`,
`Quot.sound`.

**Model and constant.** Mathlib's `TM2` Turing machine, finite alphabets,
binary input/output, deterministic, worst-case steps. In `L_N` terms the bound
is `exp(O(ln N / sqrt(ln ln N)))`, i.e. `L_N[1,o(1)]`. It is
`o(L_N[1/3,epsilon])` for every fixed `epsilon > 0`; in the `L[1/3]` table its
effective constant tends to `0`.

**Proof status.** The Lean proof is real and kernel-checked relative to
Mathlib. The paper is explicit that the result came from applying the October
2026 ETH-refutation counting engine:

> We asked AI to apply the result of the ETH paper to factoring ... All the
> ideas were AI-generated: the reduction, the choice of method, the proof plans
> and all of the Lean code were produced by AI agents (Claude, Anthropic).

It also says "This note was written less than 24 hours after the ETH
refutations were posted. No human-readable explanation of these results exists
yet." The proof re-proves the part of the counting engine it needs and imports
nothing from the upstream developments, but the mathematical engine is the
same unrefereed one. The constants `C_k` are not computed and are described as
astronomical. Only `minFac` is formalized; the paper's full-factorization
theorem (Theorem 1.2) is explicitly "not in Lean".

**Verdict.** A genuine Lean-checked `N^{o(1)}` statement, conditional on the
correctness of the 2026 ETH refutations and on the fidelity of the formal
statement to the intended algorithm. It is far below `L[1/3]`, not an
`L[1/3]` constant claim. It does not establish a practical algorithm.

### 5.2 Shunia: `2^{O(n/sqrt(log n))}` on paper

**Source.** Joseph M. Shunia, *An Improved Subexponential Bound for
Deterministic Integer Factorization*, Hexagon preprint 2610.00711v1,
2 November 2026,
[https://hexagonmath.org/2610.00711v1](https://hexagonmath.org/2610.00711v1).

**Exact claim (Theorem 1.1).**

> There is a uniform deterministic algorithm which computes the least prime
> factor and the complete prime factorization of every `n`-bit integer `N >= 2`
> in time
> `2^{O(n/sqrt(log n))}`
> and space `n^{O(1)}`.

The abstract says this "establishes the bound conjectured by Rudich and
Rousseau" and "combines OpenAI's quantitative Boolean tensor-contraction
theorem with the linear-size multiplication encoding of Akshima et al."

**Model and constant.** Uniform deterministic algorithm, bit operations,
polynomial space; `2^{O(n/sqrt(log n))} = exp(O(ln N / sqrt(ln ln N)))`, again
`L_N[1,o(1)]` and below every `L[1/3,epsilon]`. The paper does not give a
numerical `L[1/3]` constant; there is none to compare.

**Proof status.** A four-page paper, AI-assisted per its acknowledgment
("OpenAI's ChatGPT assisted the author..."), not peer-reviewed. The load-bearing
input is stated as Theorem 2.1, quoted from OpenAI's *The Exponential Time
Hypothesis is False*:

> Let `G` be a Boolean tensor network with `s >= 2` edges and maximum degree
> `O(s^{9/10})`. ... Then `Count(G)` can be computed deterministically in time
> `2^{O(s/sqrt(log s))}` and polynomial space.

The factoring reduction is a composition: count divisors with prescribed
binary prefixes, recover the least prime factor bit by bit, then iterate. The
paper presents the result as unconditional in form, but its proof invokes an
unrefereed preprint theorem as a black box. No Lean formalization is linked
from the manuscript page.

**Verdict.** The strongest paper-level sub-`L[1/3]` claim, but conditional on
OpenAI's unrefereed contraction theorem. The "complete prime factorization"
part is paper-only; it is not covered by the Lean artifacts of §5.1/§5.3.

### 5.3 Tulsyan: an "independent" Lean proof, explicitly conditional

**Source.** Vaibhav Tulsyan, *An independent machine-checked proof of
deterministic factoring in time `2^{O(n/sqrt(log n))}`, via the new #SAT
algorithms*, November 2026; source in the `factoring-note/` directory of
[https://github.com/xennygrimmato/math](https://github.com/xennygrimmato/math).
The repository's result table states:

> **F. Deterministic factoring in time `2^{O(n/sqrt(log n))}` (independent
> second proof):** one finite-alphabet Mathlib Turing machine outputs
> `Nat.minFac N` within `floor(C * 2^{C * n / sqrt(log_2(n+2))})` steps for
> every `N` (`n` = bit length), **assuming Anthropic's #3-SAT theorem**; hence
> Rudich–Rousseau's `SqrtLogLogConjecture` in their verbatim definitions.

**Proof status.** Formally verified in Lean (`EthFollowup.Factoring.minFac_TM_rate`,
`EthFollowup.Factoring.sqrtLogLog`, `RR.Factoring.subexponentialRate`), standard
axioms only, fresh `leanchecker` replay reported. The repository's own caveat
is explicit:

> The Lean proofs were written by AI agents and reviewed by an AI coordinator;
> they are machine-checked, but no human has yet verified that the formal
> statements match the printed theorems. The results are corollaries of the
> claimed ETH refutations and stand or fall with them.

The "independence" is independence of implementation: Tulsyan uses a different
multiplication network (2D Schönhage–Strassen over `Z/(2^J+1)`) but the same
Anthropic counting engine. It is not an independent proof of the engine.

**Verdict.** Conditional on Anthropic's #3-SAT theorem; no human review. It
confirms that the formalization is reproducible, not that the mathematics is
correct.

### 5.4 The shared dependency, and what "Lean-verified" does and does not mean

All three artifacts reduce factoring to exact counting of a multiplication or
divisor network, and then invoke a claimed `2^{o(n)}` #SAT/counting engine:

```
factoring  <--  exact count of divisor/multiplication networks
           <--  #SAT / Boolean tensor contraction in 2^{o(n)}
           <--  OpenAI "ETH is false" / Anthropic "2^{o(n)} 3-SAT"
                (unrefereed, under review, no human expert audit)
```

The two engine sources are OpenAI, *The Exponential Time Hypothesis is False*
(17 October 2026, revised 25 October 2026),
[PDF](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf),
and Anthropic, *A `2^{o(n)}` Time Algorithm for 3-SAT* (26 October 2026),
[repository](https://github.com/anthropics/formal-math) (folder `eth`). Both
are unrefereed; the Lean developments are public, the mathematical review is
not complete.

The Lean kernel checks the formal proof of the formal statement. It does not
check that the formal statement captures the intended mathematics, and it does
not independently validate the unrefereed engine. The Rudich–Rousseau statement
is short and auditable, which is a genuine strength; the proof is 36,000 lines
of AI-generated Lean, and the authors state that they did not read it. The
constants are astronomical,
so even a correct result is "galactic" and has no practical consequence.

If the ETH refutations are correct, these are genuine deterministic
sub-`L[1/3]` factoring algorithms, and they dominate every constant discussion
in this note. If they are not, the claims collapse. There is no middle ground
in which they are "just" an `L[1/3]` constant improvement.

### 5.5 The social-media and blog claim

Elliot Glazer's 30 October 2026 post says:

> In case you missed it, integer factorization has been proven subexponential
> (deterministically, worst-case bound)!

([X post](https://x.com/ElliotGlazer/status/2115977690385895828).)

This is a secondary report, not a theorem statement. It omits the condition on
the ETH refutations and the fact that the formal artifact proves `minFac`, not
complete factorization. The explainx article
([link](https://explainx.ai/blog/ai-integer-factorization-subexponential-lean-claim-glazer-rudich-claimed-vs-verified-2026))
is more careful: it distinguishes "claimed" from "verified", notes the
astronomical constants, and says the Lean statement needs a human audit.

**Verdict.** Treat the tweet and the headlines as pointers to the artifacts,
not as evidence. "Subexponential" is technically true of `N^{o(1)}`, but it is
not an `L[1/3,c]` claim and it is conditional.

The same caution applies to the Cogentic press coverage. Headlines such as
"a proven fast algorithm for factoring numbers"
([OfficeChai](https://officechai.com/ai/googles-cogentic-ai-releases-six-math-papers-in-one-day-including-a-proven-fast-algorithm-for-factoring-numbers/))
or "an unconditional `L[1/3]` factoring proof" describe an exponent claim with
constant `105`, not a speedup. The articles' own bodies usually note that
`105` is far larger than the NFS constant and that the result does not threaten
deployed RSA; the
[mlq.ai](https://mlq.ai/news/googles-cogentic-agent-posts-six-math-papers-led-by-a-claimed-proven-l13-bound-for-factoring-integers/)
piece is more careful, putting "claimed" in the headline. Cite the paper and
its constant, not the headline.

## 6. Claims that do not change the `L[1/3]` constant

### 6.1 Cogentic: `L[1/3,105]` and deterministic `L[3/4]`

**Source.** Google Research / Cogentic, *Unconditional Integer Factorization in
Time `L_N[1/3,O(1)]`*, 25 November 2026,
[pinned PDF](https://github.com/google-research/google-research/blob/4a7bc8ab0bc770e71a259b7966c500496b99010a/cogentic_research_papers/integer_factorization/paper.pdf);
and *Unconditional Deterministic Subexponential Integer Factoring and
Quadratic Nonresidue Construction*,
[pinned PDF](https://github.com/google-research/google-research/blob/4a7bc8ab0bc770e71a259b7966c500496b99010a/cogentic_research_papers/deterministic_factoring_l34/paper.pdf).

**Exact claim (randomized, Theorem 1.1).**

> There exists an unconditional, zero-error Las Vegas uniform probabilistic
> multitape Turing machine `M` with the following properties for every integer
> `N >= 2` given in standard binary representation: ... The worst-case expected
> number of bit operations satisfies ... `E_omega[T_M(N;omega)] <= L_N[1/3,105]`.
> Moreover, the worst-case deterministic workspace satisfies
> `S_M(N) <= L_N[1/3,40]`.

**Model and constant.** Uniform probabilistic multitape TM, per-input
worst-case expectation, Las Vegas, deterministic workspace. This is a strong
model. The constant is `105`, not `1.05`; it is far above `1.90`. The
improvement is the exponent: `1/3` instead of Lenstra–Pomerance's `1/2`, with a
worse constant.

**Proof status.** The paper is entirely AI-generated ("This paper was entirely
obtained by Cogentic ... using Gemini 4 ... no human interaction other than the
initial prompt"). The README says a complete Mathlib-only Lean formalization
"has also been completed and will be released in a companion submission"; at
the pinned commit only the PDF and README are present, so the formalization is
not available for checking. The proof is not peer-reviewed and has not been
independently verified. The deterministic companion claims
`O(exp(3(ln N)^{3/4}))`, which is `L[3/4,o(1)]` in the paper's normalization
(up to the usual `(ln ln N)^{1/4}` factor), not `L[1/3]`.

**Verdict.** Potentially the first claimed *unconditional* `L[1/3]` exponent if
the manuscript is correct, but it does not improve the constant and is
unverified. It should
never be cited as "factoring in `L[1/3,1.05]`" or as a constant improvement.

### 6.2 `factoring-connection`: `L[1/2,0.919]`, `L[2/5]`, conditional `L[3/8]`

**Source.** `kasper0406/factoring-connection`,
[https://github.com/kasper0406/factoring-connection](https://github.com/kasper0406/factoring-connection).

The README's own summary table claims:

> **Theorem A:** `L_N[1/2,c]` for every `c > 1/sqrt(2)` (`0.919` at degree 9)
> ... **Theorem U:** `L_N[2/5,c]` for a finite `c` ... **Theorem 2L-final:**
> `L_N[alpha]` for every `alpha in (3/8, 2/5)`, and `L_N[3/8]` under a design
> constraint.

**Verification.** These are **not** sub-`L[1/3]` claims. `L[1/2,0.919]` is a
constant improvement inside the `L[1/2]` scale (over Lenstra–Pomerance's `1`),
but the exponent is still `1/2`. `L[2/5]` is exponent `0.4`, worse than `1/3`.
`L[3/8]` is exponent `0.375`, also worse than `1/3`, and is conditional on a
design constraint. The repository states the results are "proved internally and
audited by blind AI referees, but NOT refereed by a human", with confidence
figures around 70% for one window and 55% for `3/8`; at the time of reading it
had zero stars and no independent scrutiny. It also says explicitly that
"rigorous `L[1/3]` needs ERH plus a far stronger all-target supply."

**Verdict.** Interesting as evidence that an aggressive AI-assisted program
still stops at `L[2/5]`/conditional `L[3/8]`; it does not claim an `L[1/3]`
improvement and does not change the constant race.

### 6.3 Stănică: `N^{1/5}` with a smaller secondary factor

**Source.** Pantelimon Stănică, *Improved deterministic integer factorization by
quadratic-image sieving*, [arXiv:2611.06580](https://arxiv.org/abs/2611.06580),
4 November 2026.

**Exact claim (abstract).**

> ... we obtain a deterministic factorization algorithm ... [with] the
> bit-complexity bound `N^{1/5} exp(-(log(4/3)/50 + o(1)) log N / log log N)`.
> Its secondary factor is asymptotically smaller than every fixed negative
> power of `log N`, improving the general bound of Harvey and Hittmeir
> (*Math. Comp.*, 2022) and the balanced-semiprime bound of Gao et al.
> (arXiv, 2025).

**Verdict.** This is a deterministic polynomial-exponent record (`N^{1/5+o(1)}`),
not an `L[1/3]` algorithm. It improves the secondary factor, not the `L[1/3]`
constant. It must not be reported as "subexponential": `N^{1/5}` is polynomial
in `N` (still exponential in the bit length), not subexponential in the input
size.

### 6.4 Tensor-network Schnorr's sieving: numerical scaling, not a theorem

**Source.** *Integer Factorization via Tensor Network Schnorr's Sieving*,
[arXiv:2410.16355](https://arxiv.org/abs/2410.16355); published in *Physical
Review A* (2026), [DOI](https://doi.org/10.1103/d9dl-ctt4).

**Exact claim (abstract).**

> This tensor network Schnorr's sieving algorithm displays numerical evidence
> of polynomial scaling of resources with the bit-length of the semiprime. We
> factorize RSA numbers up to 100 bits and assess how computational resources
> scale through numerical simulations up to 130 bits, encoding the optimization
> problem in quantum systems with up to 256 qubits. Only the high-order
> polynomial scaling of the required resources limits the factorization of
> larger numbers.

**Verdict.** This is a numerical/empirical claim, not an asymptotic theorem.
The "polynomial scaling" is a fit over at most 130 bits, with tensor-network
bond dimension and optimization costs that are not proved polynomial. It should
not be cited as an `L[1/3]` constant or as a classical factoring breakthrough.
It is peer-reviewed as a numerical study, which does not turn the fit into a
proof.

### 6.5 Conditional polynomial-exponent claims

- **A number-theoretic conjecture implying faster algorithms for polynomial
  factorization and integer factorization**,
  [arXiv:2511.10851](https://arxiv.org/abs/2511.10851), claims that a
  structured-set conjecture with `alpha = beta = 1/3` would reduce the
  deterministic integer-factoring exponent from `1/5` to `1/6`. This is a
  conditional polynomial-exponent improvement, not an `L[1/3]` constant claim.
- **Deterministic integer factorization from abundance decisions**,
  [arXiv:2611.34242](https://arxiv.org/abs/2611.34242), proves an equivalence
  between abundance testing and factoring under deterministic polynomial-time
  Turing reductions. It gives no faster algorithm; it is a reduction, not a
  constant.
- **Murru–Salvatori 2024**,
  [arXiv:2409.03486](https://arxiv.org/abs/2409.03486), gives a
  continued-fraction/quadratic-form method in
  `O(exp((3/sqrt(8)) sqrt(ln N ln ln N))) = L[1/2, 3/sqrt(8) ≈ 1.0607]`. This
  is an `L[1/2]` method, not `L[1/3]`; the numerical constant is not comparable
  to `1.90`.
- **Schnorr's 2021 SVP claim** (ePrint 2021/933) is outside the date window
  but is a useful caution: it claimed tiny operation counts for `N ≈ 2^400`,
  and Ducas's `SchnorrGate` test found zero factoring relations in 1000 trials
  at the claimed parameters. It should be treated as refuted/unsupported, not
  as a candidate. Source:
  [SchnorrGate](https://github.com/lducas/SchnorrGate).

## 7. Invalid or overstated claims found

| Pattern | Example | What is wrong | Correct statement |
|---|---|---|---|
| Amortized as worst-case | Fan factory `1.7929` | A `1.923` precomputation is charged once; one input costs `1.923`. | `1.7929` is a marginal per-target exponent after a full GNFS-cost precomputation. |
| Batch as per-input | Fan batch `1.8839` | `1.8839` is per integer for `L[0.0213]` integers; total is `1.9052`. | A batch amortization, not a single-input bound. |
| AT as RAM | Batch NFS `1.704` | `1.704` is an area–time product per key; area is `L[1.181]`. | Not a serial RAM time; do not compare with `1.9019`. |
| Special form as general | Index NFS `1.526`/`1.211` | The general squarefree rows are `2.201`/`1.923`; `1.526` is conditional/open, `1.211` assumes a known coarse split. | No general-`N` sub-`1.90` routing. |
| Oracle as general | Affine-root `1.5803`; Rabin-padding `1.5263` | The oracle supplies roots or redundancy; the algorithm does not factor an arbitrary `N` from scratch. | Oracle/special-model bounds, not factoring constants. |
| Accounting object as field norm | Internal `6^{1/3} = 1.8171` | The natural `r=3` field norm gives `2.1165`/`2.2894`; the `1.8171` object has no prime ideals or square certification. | A blocked accounting route, not a published algorithm. |
| Wrong constant attached to the wrong method | "MNFS floor `1.526`" | `1.526` is the SNFS/FFS special-form/finite-field constant; MNFS is `1.9019`. | MNFS is `1.9018836...`; SNFS/FFS is `1.5262856...`. |
| Heuristic as proved | MNFS `1.9019`; fan factory | NFS smoothness, independence and fruitfulness are unproved. | Heuristic constants, not theorems. |
| Conditional as unconditional | Shunia `2^{O(n/sqrt log n)}` | The paper invokes OpenAI's unrefereed contraction theorem. | Conditional on the ETH-refutation preprint. |
| Formal verification as mathematical verification | Rudich–Rousseau, Tulsyan | Lean checks the formal statement and proof relative to Mathlib; it does not validate the unrefereed engine or the statement's fidelity. | A very strong formal artifact, not an independent mathematical proof of the engine. |
| Numerical as asymptotic | Tensor-network Schnorr | "Polynomial scaling" is a fit up to 130 bits. | Empirical evidence, no asymptotic theorem. |
| Exponent as constant | Cogentic `L[1/3,105]` | `105 >> 1.90`; the improvement is `1/2 -> 1/3`. | An exponent improvement with a much worse constant. |
| "Subexponential" as `L[1/3]` | `N^{o(1)}`; `L[3/4]` | `N^{o(1)}` is far below `L[1/3]`; `L[3/4]` is far above. | State the exponent and the constant separately. |

A special case of the "heuristically proved" pattern is the **Fan Factories**
paper: its Lean development checks the algebraic identities and exact
feasibility witnesses behind the closed forms, but the running-time theorems
assume H1–H3. "Lean-checked" there does not mean "the NFS heuristics are
proved"; the paper says the calculus arguments were "proved in the text and
checked numerically."

The "MNFS floor `1.526`" error appears in an AI-generated "expert knowledge"
file, `agent-factoring/expert.md`:
[source](https://github.com/iliazintchenko/agent-factoring/blob/master/expert.md).
MNFS is `1.9018836...`; `1.5262856...` is SNFS/FFS. This is a useful example of
why constants must be checked against the primary paper, not an AI summary.

## 8. What would actually change the per-input constant

The survey's ledger isolates the binding rows at the MNFS optimum: sieve and
linear algebra both cost `L[2 beta] = L[1.9019]`, while the algebraic-test row
is slack at `L[1.7768]`. Therefore:

1. **Cheaper smoothness tests do not help.** ECM, batch smoothness, and
   recursive descent improve a slack row.
2. **More fields do not help.** The fan size `v` is already optimized.
3. **The two live levers inside NFS are** (a) output-sensitive enumeration of
   rational-smooth pairs in time close to their number, and (b) sparse linear
   algebra over `GF(2)` with exponent `omega < 2`. Neither has a recent
   general-`N` claim.
4. **Leaving the framework** via a #SAT/counting engine is the only route in
   the window that claims sub-`L[1/3]`. It is currently conditional on the
   unrefereed ETH refutations. A complete, human-checkable proof of the
   counting engine would be the real breakthrough; the factoring reductions are
   comparatively small corollaries.

A genuine per-input constant improvement below `1.9019` would need to state a
uniform model, charge all precomputation, cover general `N`, and either prove
the NFS heuristics or replace them. None of the 2024–2026 claims does all four.

## 9. Search coverage and status notes

A parallel search note, [sub-190-search.md](sub-190-search.md), covers the
2020–2026 NFS/factory/oracle literature and is cited where its model checks are
used. The search below was run for this note. Searches performed
(30 November 2026):

- arXiv API queries for `integer factorization`, `number field sieve`,
  `factoring algorithm`, and `L(1/3)`-type abstracts, filtered to 2024–2026.
- IACR ePrint Archive (including 2026/3085) and Hexagon (2610.00600,
  2610.00711, 2611.00115, 2611.00149).
- Google Research / Cogentic pinned directories and READMEs.
- GitHub repositories: Rudich–Rousseau, Tulsyan, `factoring-connection`, and
  the `bigospeedrun` integer-factoring board.
- Lab blogs and press coverage: OpenAI's ETH announcement, explainx,
  OfficeChai, mlq.ai, and the public discussion board.
- The DeepMind Fan Factories PDF and the Bernstein–Lange Batch NFS abstract.

The ePrint PDF for 2026/3085 was behind a bot challenge; its abstract was read
from the ePrint page, and its complexity table is quoted from
[sub-190-survey.md](sub-190-survey.md) §4.4. The Fan Factories constants were
checked against the PDF text. The Cogentic, Rudich–Rousseau and Shunia theorem
statements were checked against the pinned PDF/LaTeX sources; Tulsyan's claim
was checked against the public repository table and its stated caveats.

**Status of the sub-`L[1/3]` claims as of this note.** The OpenAI and Anthropic
ETH-refutation preprints are unrefereed and under review. The Lean artifacts
are reproducible and use only standard axioms, but no human expert has verified
that the formal statements match the intended mathematics, and the engine's
correctness is exactly the contested point. Treat the sub-`L[1/3]` factoring
claims as **conditional on the ETH refutations**, not as established theorems.
Treat the amortized and special-form sub-`1.90` constants as **real in their
stated models but not per-input general-`N` bounds**.
