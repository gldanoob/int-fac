# Check of `rigorous-factoring/paper-t3/paper.pdf`

Checked on 30 November 2026 against release 3.1.0
(`https://github.com/sulmone/ai-research/commit/12a530d8c7af26aeb7a58b1ae88704defeadf433`,
29 November 2026, 55 pages). The 3.1.0 source is
`rigorous-factoring/paper-t3/paper.tex` (blob
`38c5aa24933dcf6be796e6bc1b1969e578cdeaa6`; SHA-256
`08de74e57f30c74f4701825c2f350b4bd80a285f5ee9fd71141783c1dd5d20f7`),
`paper.pdf` SHA-256
`c7dd8d3d0e71ac50a87dfcb1fa49627f955cdadae22d71425933d507d21a8f4a`.
The earlier 2.0.3 check used blob `9f4da29c…`; the coefficient, premises and
Lean code are unchanged in 3.1.0.

## 1. What the paper claims

**Headline.** *Factoring every integer N ≥ 2 in expected randomized bit time
L_N[1/3, 1.9431417] assuming RH, GRH for Dirichlet L-functions and the corrected
KeyBreak estimates* (Diana Sulmone, Astra/GPT-6.2 Astra, 29 November 2026,
release 3.1.0). The constant is `19431417 / 10^7 = 1.9431417` exactly.

**Theorem 1** (paper §4, release 3.1.0): under RH, Dirichlet GRH, the
corrected KeyBreak estimates (A1–A2), and supporting results S1
(Cureton–Thorner zero-free strip `Re s > 31/32`, claimed unconditionally in an
unrefereed preprint) and S2 (Younis, under RH), there is a randomized multitape
Turing machine that on every tape halts and outputs the complete factorization
of `N`, with expected bit cost at most `exp((1.9431417 + o(1)) Λ(N))`, where
`Λ(N) = (log N)^{1/3} (log log N)^{2/3}`. As of 3.1.0 Theorem 1 no longer
assumes the multitape refinement as a premise: Appendix B supplies a
paper-level implementation of the r44 program on a fixed multitape machine
within its ledger ("Theorem B.1", `thm:mtr44`).

**Premises.** RH and Dirichlet GRH (cited to the `grh-lean` Lean project);
corrected KeyBreak estimates G.2–G.55/H.1–H.32/E.1–E.27 with three errata and
the guard-(29) change from r19 on; the Cureton–Thorner `31/32` strip for short
probes; Younis's short-interval smooth-number theorem (S2); and estimate (6)
(smooth orders in half-Hasse intervals), which is new in this paper and is
called the main risk. Classical inputs are Lenstra/Deuring, the effective
Chebotarev theorem of Lagarias–Odlyzko Theorem 1.3 (cited as unconditional),
Canfield–Erdős–Pomerance, Wiedemann, and **`L(1,χ) ≫ 1/log log|D|` under
Dirichlet GRH** (paper §3, "Classical inputs").

**Review status.** All proofs, audits and committee votes are AI-produced.
No human referee. The headline is the r44 round, committee 3/3 on 29 November
2026, with a recorded 2–1 Fable panel split and a fresh exact-rational
recompute (`rb-r44-recompute`) of the binding margins. Estimate (6) carries
every coefficient below 2.248; one red-team seat headed a FATAL finding on it
while its own derivation reached the same bound. Release 3.1.0 adds Appendix B
(paper-level multitape implementation, 98 priced rows; the smallest headroom is
the second residual timer at `1.943141616108376`) with review verdicts
`REFINEMENT-PROVED-WITH-GAPS` and `AUDIT-PASS`; one AI proof job and one
adversarial AI audit checked it, with no human review.

**Lean status.** The paper does *not* formalize Theorem 1. Its Lean content is
(i) the finite r09 ledger arithmetic (`leanledger`), (ii) an *interface* for
the r09 reduction with eleven named analytic hypotheses H01–H11 (H01 is
estimate (6), H02 the curve mass), and (iii) an r44 interface with thirteen
hypotheses. Both interfaces still take `MultitapeRefinement` as a hypothesis:
the 3.1.0 release says explicitly "No Lean file changed" and "the gaps are in
the Lean refinement only." Paper §29 says the r09 interface is "not yet a
formal proof of the running time."

## 2. Arithmetic spot checks

All displayed ledger relations are consistent (Python exact/decimal check):

| Quantity | Value |
|---|---|
| r41 `19457/10000` | 1.945700000000000 |
| r42 `7773/4000` | 1.943250000000000 |
| r43 `38863/20000` | 1.943150000000000 |
| r44 `19431417/10^7` | 1.943141700000000 |
| KeyBreak `62/25 + sqrt(76313/322500)` | 2.966445739383480 |
| r03 private row `364796287830651971/156372524010000000` | 2.332866915976386 |
| `3(8/15)^{1/3}` | 2.432880798229360 |
| `3(1/2)^{1/3}` | 2.381101577952299 |
| GNFS `(64/9)^{1/3}` | 1.922999427076544 |
| r44 model exclusion `3886273/2000000` | 1.943136500000000 |

Gains: r41→r42 `49/20000`, r42→r43 `1/10000`, r43→r44 `83/10^7`,
r22→r41 `1/100000`, exclusion gap `13/2500000 = 0.0000052`. All agree with
the text.

## 3. Relation to this repository's Lean endpoint

This repository does **not** formalize paper-t3. It formalizes a *different*
randomized route with headline constant `1.983982411807138…`, described in the
README as the pinned KeyBreak/staged-screening line (`L_N[1/3, 1.98398…]`),
not the T3 r44 descent. The current Lean endpoint is

```
RandomizedPaperEndpointWave58.serialized_assembled_balancedEnvelopeInfimum_from_wave58Inputs
```

with conclusion `1.9839824118071388228 < balancedEnvelopeInfimum <
1.9839824118071388230` and a `HardEpochAsymptoticBound` runtime statement,
conditional on the 29 residual fields. It cannot be presented as a verification
of paper-t3's Theorem 1: the constants, the algorithm and the premise lists
differ. Conversely, paper-t3's Lean content does not verify the 1.98398 route.

The premises do overlap in kind: both assume RH/Dirichlet GRH, KeyBreak-type
analytic estimates, a short-interval smooth-number theorem, and an effective
Chebotarev input. The differences matter for faithfulness:

1. **`cheb`.** The paper uses Lagarias–Odlyzko Theorem 1.3 (called
   unconditional) for probe supply, and the `31/32` strip for short probes. The
   repository's Wave-57 derives its conductor-3 Chebotarev residual from
   Dirichlet GRH instead, and `RandomizedL34ZeroFreeError` proves the pinned
   `tree` Landau machinery cannot supply a uniform error. This is a library gap,
   not a contradiction with the paper.

2. **`L(1,χ)`.** This is the serious mismatch. The paper only needs
   `L(1,χ) ≫ 1/log log|D|` (under GRH). The repository's
   `SiegelLowerResidual` (`RandomizedL27HurwitzDefined.lean:449`) demands a
   *fixed positive constant* `l` with `l ≤ L1 D` for every Frobenius
   discriminant, and `kappa_le` uses it as
   `I.κ ≤ (1/(2π) · l) · sqrt θ` (`RandomizedL27ClassNumberTree.lean:422`,
   `RandomizedL27HurwitzDefined.lean:653`). A uniform positive lower bound is
   strictly stronger than the paper's input and is not implied by GRH:
   Littlewood-type bounds give `L(1,χ)` as small as `c/log log|D|` along a
   subsequence, so the uniform constant fails in the intended regime. The
   Wave-58 L27 block is therefore not a faithful rendering of the paper's
   classical input, and may be uninhabited. The correct replacement is the
   paper's log-log lower bound (or per-`D` positivity plus a restated `κ`
   budget), not a uniform constant.

3. **Cost model / C4.** `RandomizedC4Satisfiable` (new, verified) proves:

   - the canonical repaired root-search epoch has
     `mean pubWork = φ(n)` exactly (`mean_pubWork_canonical`);
   - hence `¬ C4Inputs canonicalEpoch C` for **every** `C`
     (`not_c4Inputs_canonical`), and even
     `¬ HardEpochAsymptoticBound canonicalEpoch C`;
   - C4 is satisfiable only by renormalizing the work by `φ(n)`
     (`normalizedEpoch`), which decouples the charged work from the computation
     that produces the public square root.

   `C4Inputs.work_le` is live (`RandomizedEpochAnalyticInputs.lean:321`), so the
   Wave-58 endpoint is not logically vacuous but its intended concrete
   instantiation is vacuous: the honest epoch cannot supply `c4`, and supplying
   it requires a cost model that does not charge the root search. Paper-t3's
   cost model charges every stage (trial division, field setup, private screen,
   probes, linear algebra, root) and therefore does not have this defect.

4. **Estimate (6) / Younis.** The paper's main risk is estimate (6), a transfer
   of Younis's theorem to half-Hasse windows, proved twice under RH but not
   formalized. The repository's residual `localCount`
   (`ShortIntervalSmoothCountLower elementaryX elementaryC elementaryX`) is the
   corresponding sharp short-interval smooth count; `RandomizedL21CentralInstance`
   reduces it exactly to the `δ = 0`, `η = 0` Dickman endpoint. Both projects
   therefore leave the same analytic input outside Lean.

5. **Multitape refinement.** Release 3.1.0 closes this at paper level via
   Appendix B: it prices all 98 r44 ledger rows, the searches, the sparse solve
   and the timed r42/r22/r20 calls, with an audit recomputing every headroom.
   The paper explicitly leaves the Lean refinement open: the r09 and r44
   interfaces still assume `MultitapeRefinement`, and the review verdict is
   `REFINEMENT-PROVED-WITH-GAPS`. The repository likewise models work through
   `pubWork`/`stageCosts` without a machine refinement. So the *paper-level*
   gap is now closed for r44, but neither project has a formal refinement.

## 4. Verdict

- The paper is internally consistent in its arithmetic and clearly labels its
  AI-only review status, its unrefereed inputs, its main risk (6), and the fact
  that its Lean artifact is an interface, not a proof of the running time.
  3.1.0 strengthens the paper-level theorem (no multitape premise) but does not
  change the coefficient, the premises or the Lean code.
- It is **not** the theorem formalized in this repository. The repository's
  `1.9839824…` endpoint is a separate conditional development; the paper's
  `1.9431417` is a different algorithm and remains a paper-level result.
- The comparison exposes two genuine faithfulness defects on our side:
  (a) the uniform-constant `SiegelLowerResidual`, which is stronger than the
  paper's log-log input and is not a true statement under GRH; and
  (b) the `C4` residual, which the canonical concrete epoch provably fails at
  every ceiling. The `S0` audit shows this is a stage-role artifact: the
  blueprint's `S0` is deterministic setup, while the repaired epoch charges it
  the `φ(n)` root search. A root-sampled epoch with sampled work is the
  faithful repair (`RandomizedConcreteRootSampledEpoch`).
- Recommended repairs: replace `SiegelLowerResidual` by the paper's
  `L(1,χ) ≫ 1/log log|D|` shape, absorbing the log-log loss into `κ` as the
  L27 loglog rebuild does; and use the root-sampled epoch rather than the
  canonical `φ(n)`-charged one.
