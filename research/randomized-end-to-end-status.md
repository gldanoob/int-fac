# Randomized factoring: end-to-end Lean status

Branch `explore/randomized-one-third`, base commit `0bcb1db`, Lean
`leanprover/lean4:v4.33.1`. This note records what the end-to-end pass actually
proved. The short version: the conditional assembly is kernel-checked and is now
composed with an explicit analytic-input ledger, a paper-assumption endpoint,
and a chain of strengthened endpoints `Wave13`–`Wave25`. The strongest
meaningful theorem is
`RandomizedPaperEndpointWave58.serialized_assembled_balancedEnvelopeInfimum_from_wave58Inputs`:
it quantifies over the actual epoch family `E`, uses `E` in the conclusion, and
its record `PaperResidualFor58 line K ι N χ (E s) D` contains the genuine `C1Inputs (E s)`,
`C2Inputs (E s)`, concrete adapters and C5 data together with the reduced
analytic leaves. The earlier `Wave18`/`Wave22` endpoints specialize to a
placeholder epoch `Egood`, whose `C1Inputs` is *provably false*
(`RandomizedC1C2FromConcrete`: `2² ≠ 1` in `ZMod 15`); those records are empty
and those endpoints are vacuous, retained only as reduction scaffolding.
Wave 27 reduces the L21 input to `RiemannZetaZerosOnLine` plus the central
short-interval count (the `ZetaSide` lower/upper sequences are replaced by the
proved off-pole strip bound under RH), and the L30 analytic residual is exactly
`YounisOddPaperSharpIntervalCount`:
the sharp upper density is proved unconditionally from `PaperDensityGrowth` and
`ε > 0`, the global lower bound is proved from GRH at constant `1/8`, and the
finite-set binomial bound is no longer needed by any ledger consumer.

The manuscript bound is still **not** proved unconditionally: the remaining
inputs are the classical `L(1,χ)` lower bound, the zeta line zero-free/lower
bound, the central short-interval smooth count, the eventual binomial lower
bound, the faithful Dedekind strip, Stark, effective Chebotarev, the concrete
product identity for the actual epoch, and the subexponential prepass. The interface history below records the vacuity
repairs that were needed to reach this state.

## Reproduction

```sh
cd /home/gldanoob/dev/int-fac-randomized
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1
flock /tmp/intfac-lean.lock -c 'make check-randomized-end-to-end'
```

The target builds:

```text
Cogentic.RandomizedEndToEnd
Cogentic.RandomizedEpochVacuity
Cogentic.RandomizedCostedEpoch
Cogentic.RandomizedConcreteEpoch
Cogentic.RandomizedConcreteEpochChecks
Cogentic.RandomizedConcreteEpochCost
Cogentic.RandomizedPaperLeafStatements
Cogentic.RandomizedPaperEndpoint
```

All printed axioms are `[propext, Classical.choice, Quot.sound]`. The target
does not build the whole randomized tree; `make check-randomized-lean` does
that.

## What is kernel-checked

### 1. The interface is vacuous as stated

`Cogentic/RandomizedEpochVacuity.lean`:

- `oracleEpoch` is a zero-work epoch with a uniform hidden-label law and
  `publicRoot := Classical.choose (...)`.
- `oracleEpoch_bound : HardEpochAsymptoticBound oracleEpoch 0`.
- `oracle_end_to_end` applies the conditional theorem at `C = 0` and obtains an
  `exp(ε · scale n)` expected-cost claim for every `ε > 0`.

This is the regression test for the interface. It is not a factoring algorithm:
the hidden square root is supplied for free and no work is charged for it.

### 2. A costed interface that charges sampler and extractor

`Cogentic/RandomizedCostedEpoch.lean`:

- `Program` is a finite decision tree; `Program.cost` counts Boolean queries.
- `CostedRealization E` requires
  - a seed law and a `samplerProgram` generating the hidden labels,
  - `E.actual = seedLaw.map (...)` (the hidden sample is a pushforward, not a
    free coordinate),
  - a `program` computing `E.data` from the public transcript,
  - `E.pubWork` equal to sampler cost plus data-program cost plus explicit
    helper work.
- `serialized_costed_assembled_epoch_from_critical_line` reuses the existing
  assembly for the underlying bare epoch.
- `oracleEpoch_not_costed` and `oracleEpoch_no_zero_cost_sampler` reject the
  zero-work oracle unconditionally.
- `OracleRootExtractionLowerBound` is the explicit missing asymptotic lower
  bound; `not_costedHardEpochAsymptoticBound_zero_of_oracle` shows it is exactly
  what is needed to exclude an oracle that declares small positive work.

The model is a soundness device, not a complexity lower bound. A modified
oracle declaring `O(log n)` work is not rejected by the model; that requires the
residual `OracleRootExtractionLowerBound`.

### 3. The end-to-end composition with an explicit ledger

`Cogentic/RandomizedEndToEnd.lean`:

```lean
theorem serialized_assembled_epoch_from_analyticInputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, ...),
    ∀ (E : ∀ n, 3 ≤ n → HardEpochData n) {C : ℝ}, 0 ≤ C →
      EpochAnalyticInputs E C →
      (correctness of outputBits) ∧
      ∀ ε > 0, ∀ᶠ n, ∀ hn : 2 ≤ n,
        mean (serializedFactor ...) ... ≤ ofReal (exp ((C + ε) * scale n))

theorem serialized_assembled_balancedEnvelopeInfimum_from_analyticInputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ...),
    ∀ (E : ∀ s n, 3 ≤ n → HardEpochData n),
      (∀ s D, s.Valid D → EpochAnalyticInputs (E s) D) →
      1.9839824118071388228 < balancedEnvelopeInfimum ∧
      balancedEnvelopeInfimum < 1.9839824118071388230 ∧
      (correctness of outputBits) ∧
      ∀ ε > 0, ∀ᶠ n, ∀ hn : 2 ≤ n,
        mean (serializedFactor ...) ... ≤
          ofReal (exp ((balancedEnvelopeInfimum + ε) * scale n))
```

`EpochAnalyticInputs` (`Cogentic/RandomizedEpochAnalyticInputs.lean`) groups:

| Field | Content | Status |
|---|---|---|
| C1 | `CongruenceCheck` | discharged for `HardEpochData.ofMultiField` |
| C2 | `HiddenUniform` | discharged for `HardEpochData.ofMultiField` |
| C3 | total-variation budget `ε` | explicit field |
| C4 | expected public work | explicit field |
| C5 | good-transcript mass and leaf ledger | explicit fields |

The C5 ledger has one loss slot per blueprint leaf: L18.4, L19.4, L19.5, L19.6,
L20.2, L20.4, L21.2, L27.1, L30, L34, L4/L25/L36, and P1. Each slot is a
**weakened Lean-facing eventuality** `≤ exp(-2 · scale n)`, not the full
manuscript statement, because `HardEpochData` does not expose the field pool,
moment functionals, or recognizer events. The C5 `hitMass` field is the
remaining a–e assembly bridge. These are the unproved inputs of the endpoint.

### 4. Supporting glue

| Module | Content |
|---|---|
| `RandomizedEpochWork.lean` | stage decomposition and finite-sum public-work bound; `hardEpochAsymptoticBound_of_stagewise`, `serialized_assembled_epoch_stagewise_from_critical_line` |
| `RandomizedEpochTV.lean` | explicit direct-sampler TV budget, `pmfTotalVariation_le_directSamplerEpsilon`, and the epoch bridge `assembledAttempt_hit_prob_ge_of_directSampler` |
| `RandomizedEpochPool.lean` | C5.a pool coverage from Paley–Zygmund, upper-cut, bad-child, dyadic trimming and the union bound |
| `RandomizedEpochPrivate.lean` | private-slot probability lower bound, Rankin upper bound, and `privateSlotProbability_isExpLowerBound` (band/genus and slot-loss forms), with the form-composition bridge `realized` explicit |
| `RandomizedEpochAlgebra.lean` | `γ/2 - ε` split assembly and the `hardEpochAsymptoticBound_of_const_hit` bridge |
| `RandomizedRoughEndpoint.lean` | hard-epoch hypothesis restricted to `IsRough (roughThreshold n) n`; prepass splitting discharged; prepass cost at `exp((log n)^{2/3})` kept explicit (P1) |
| `RandomizedTrialEndpoint.lean` | unconditional `O(√N)` randomized endpoint; sanity check that the framework can prove a real theorem with no epoch hypothesis |

### 5. Build repair

`RandomizedDirectClassSampler.lean` had two failing proof terms in
`gcdExitProb_toReal_le_scaled`:

- `by ring` → `by field_simp`;
- `by omega` → `Nat.lt_one_iff.mp (Nat.lt_of_not_le hUp)`.

After the repair the module elaborates and `gcdExitProb_toReal_le` /
`gcdExitProb_toReal_le_scaled` no longer depend on `sorryAx`. This removes the
pre-existing `sorryAx` blocker for the TV workstream.

## Wave 2: concrete epoch, cost bridge, and paper endpoint

Wave 2 (W11–W15) adds five modules. All five compile and are listed in
`check-randomized-end-to-end`. The final run reported exit 0,
`Build completed successfully (9209 jobs)`, no `sorryAx`, and no axiom outside
`[propext, Classical.choice, Quot.sound]`.

| Module | Workstream | Content |
|---|---|---|
| `RandomizedConcreteEpoch.lean` | W11 | Concrete S0–S9 epoch from an explicit solver |
| `RandomizedConcreteEpochChecks.lean` | W12 | C1/C2 reduced to two explicit paper hypotheses |
| `RandomizedConcreteEpochCost.lean` | W13 | C3/C4 bridge from explicit TV/work hypotheses |
| `RandomizedPaperLeafStatements.lean` | W14 | Twelve paper-level leaf statements |
| `RandomizedPaperEndpoint.lean` | W15 | Paper-assumption endpoint theorem |

### W11 — construction-level concrete epoch

`RandomizedConcreteEpoch.ConcreteEpochData N` carries public coins, hidden
labels, field identities, the ideal and actual laws, an explicit
`solver : Coins → (Label → (ZMod N)ˣ) → Option (PublicMultiFieldTranscript …)`,
an explicit finite `publicCandidates` universe, and the ten stage-cost fields
`StageCosts.s0 … s9`. Its `toHardEpochData` sets

- `trace := solver` (the solver output, not a chosen transcript),
- `good := publicCandidates.filter (·.isSome)` (exactly the successful solver
  outputs, with `mem_good_iff_solver` proving both directions),
- `data := (Option.get t.val (good_isSome t.2)).toTranscriptData`,
- `pubWork := StageCosts.total`, the explicit sum of `S0`–`S9`.

The file proves `pubWork_eq_sum`, `stageCost_le_pubWork`, `pubWork_eq_zero_iff`
(a zero-work epoch must have every named stage zero), the pointwise
`stageDecomposition`, and that the public root comes from the solver output
rather than `Classical.choose`. The only `choose` in the data path is the
pre-existing mask-representative selection inside `toTranscriptData`. No
analytic estimate is asserted here.

### W12 — C1 and C2

Two `Prop`-valued hypotheses are stated with manuscript citations:

- `GlobalProductIdentity D`: the global modular product identity of the public
  multi-field transcript (blueprint C1 / leaf L1).
- `HiddenSignSymmetry D`: coordinatewise hidden-sign symmetry of the ideal law
  on the mask (blueprint C2 / leaves L2–L5).

The file proves `congruenceCheck` from `GlobalProductIdentity` via
`HardEpochData.ofMultiField_congruenceCheck`, and `hiddenUniform` from
`HiddenSignSymmetry` via `HardEpochData.ofMultiField_hiddenUniform`. It then
bundles `C1Inputs` and `C2Inputs` for a concrete epoch family
(`c1Inputs_concreteEpoch`, `c2Inputs_concreteEpoch`,
`c1_and_c2_inputs_concreteEpoch`). Thus C1/C2 are no longer part of the
analytic gap: they follow from those two explicit statements.

### W13 — C3 and C4

- `ConcreteC3Hypotheses D` collects the `DirectFormSpec`, retry parameters
  `J`/`J₀`, root-count majorant `R` and its side conditions, the ideal-to-uniform
  error `eta`, the gcd-exit budget `gcdMass`, `hideal`, `hgcd`, the exact-law
  hypothesis `hactual`, and the small-budget condition
  `directSamplerEpsilon ≤ 1/32`. From these it proves `tv_le` (the direct-sampler
  TV bound), `hit_prob_ge` (the epoch-level hit-probability bridge), and
  `c3Inputs`.
- `ConcreteC4Hypotheses D C` supplies per-stage weights `stageWeight`, exponents
  `stageExponent`, `exponent_lt`, and the eventual `mean_le`/`weight_le` bounds.
  From these it proves `mean_pubWork_le_exp_of_concreteStages` and `c4Inputs`,
  using the actual `S0`–`S9` decomposition, not an assumed one.

`concreteCostInputs` and `hardEpochAsymptoticBound_of_concreteCost` assemble the
pair. Every numeric TV and work estimate is an explicit structure field; the
file proves only the bridge and the pointwise `S0`–`S9` decomposition. Because
`DirectFormSpec` requires `DecidableEq` on the sample type, the module installs
a noncomputable `Classical.decEq` instance on the concrete sample space. This is
a decidability instance, not a choice of epoch data or of a public root, but it
is why `Classical.choice` appears in the `tv_le`/`c3Inputs` axiom lists.

### W14 — the twelve paper leaves

`PaperAnalyticAssumptions E C` has exactly twelve fields, one per manuscript
leaf: `l18_4`, `l19_4`, `l19_5`, `l19_6`, `l20_2`, `l20_4`, `l21_2`, `l27_1`,
`l30`, `l34`, `l4_l25_l36`, `p1`. The leaf shapes are:

- `SubexpLeaf` — the paper's `D^{-B}` for every `B`; the ledger slot is `B = 2`.
- `RatedLeaf` — the paper's quoted rate plus an explicit extra `ledger` estimate.
  L21.2, L27.1 and L34 use this shape because their quoted rates
  (`exp(-c H / log H)`, the ECM curve-count rate, and the effective-Chebotarev
  error) do not by themselves imply `exp(-2H)`.
- `ConcentrationLeaf` — L20.2's `D^{-2A}` with `A = D^{1/48}`.
- `AlgebraicLeaf` — L4/L25/L36, exact identifications with zero loss.
- `P1Leaf` — the prepass success probability plus its `costExponent` and
  `cost_sublinear`; the C5 ledger consumes only the success side (C4 charges
  the work).

The module proves `slot_le`, `toC5Inputs`, `paper_total_le_exp_neg_scale`, and
the reduction `epochAnalyticInputs_of_paperAssumptions` /
`hardEpochAsymptoticBound_of_paperAssumptions`. No paper lemma is proved.

### W15 — the paper-assumption endpoint

`PaperEndpointInputs E D` bundles the twelve `PaperAnalyticAssumptions` fields,
`C1Inputs`–`C4Inputs`, and the C5 `hitMass` bridge. The main theorem is

```lean
theorem serialized_assembled_balancedEnvelopeInfimum_from_paperAssumptions
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, ...),
    ∀ (E : ∀ s n, 3 ≤ n → HardEpochData n),
      (∀ s D, s.Valid D → PaperEndpointInputs (E s) D) →
      1.9839824118071388228 < balancedEnvelopeInfimum ∧
      balancedEnvelopeInfimum < 1.9839824118071388230 ∧
      [correctness] ∧
      ∀ ε > 0, ∀ᶠ n, ∀ hn : 2 ≤ n,
        mean (serializedFactor ...) ... ≤
          ofReal (exp ((balancedEnvelopeInfimum + ε) * scale n))
```

The statement no longer mentions `HardEpochAsymptoticBound`, and the proof
introduces no new axiom; it composes W14 with the wave-1 endpoint. **It remains
conditional on the paper leaves, C1–C4, and `hitMass`.**

### Build history

The first full `make check-randomized-end-to-end` run exited 2 and failed in W13
(`RandomizedConcreteEpochCost.lean`) because `DirectFormSpec` needs `DecidableEq`
on the sample type while `ConcreteEpochData` only supplied `DecidableEq Label`.
The exact leading errors were:

```text
error: Cogentic/RandomizedConcreteEpochCost.lean:107:14: failed to synthesize instance of type class
  DecidableEq (D n).Sample
error: Cogentic/RandomizedConcreteEpochCost.lean:162:19: failed to synthesize instance of type class
  DecidableEq ((D n).Coins × ((D n).Label → (ZMod n)ˣ))
```

The subsequent `sorryAx` entries in that module's `#print axioms` output were a
symptom of elaboration failure, not source `sorry`s. After W13 added local
`Classical.decEq` instances it built with exit 0 and zero `sorryAx`. A transient
`RandomizedEndToEnd ↔ RandomizedPaperEndpoint` import cycle from a concurrent
edit was then removed; the final full target run is clean.

### Exact remaining paper assumptions

The paper-level endpoint assumes, for the epoch family and schedule:

1. the twelve leaves of `PaperAnalyticAssumptions`: L18.4 (large sieve / G.3),
   L19.4–L19.6 (narrow-width second moment), L20.2 (interior concentration),
   L20.4 (child-root-conditioned two-point bound), L21.2 (RH smooth numbers near
   integer centres), L27.1 (Lenstra–Pomerance ECM), L30 (genus-two partial
   factorer), L34 (effective Chebotarev), L4/L25/L36 (form composition), P1
   (prepass);
2. C1 `GlobalProductIdentity` and C2 `HiddenSignSymmetry` (or the already
   discharged `C1Inputs`/`C2Inputs` for `ofMultiField`);
3. the C3 fields of `ConcreteC3Hypotheses` (direct-sampler TV estimate, exact
   actual law, `≤ 1/32` budget);
4. the C4 fields of `ConcreteC4Hypotheses` (per-stage mean and weight bounds
   below the ceiling `C`);
5. the C5 `hitMass` bridge (`1/4 - total loss ≤` ideal good-transcript mass).

No item on this list is proved in Lean.

## Wave 3: discharging sub-lemmas

Wave 3 attacks the first concrete sub-lemmas behind `PaperEndpointInputs`. It
does **not** prove the twelve leaves; it replaces several opaque leaves or
bridges by smaller explicit inputs and proves the reductions.

| Module | Content |
|---|---|
| `RandomizedL18_4.lean` | L18.4 split into `large_sieve`, `cell_prime_count`, `cell_numerator_count`, `thin_pair_fraction`; the numeric `SubexpLoss`/`SubexpLeaf` chain is proved |
| `RandomizedL18_4LargeSieve.lean` | single-modulus Parseval/Bessel lemmas; `large_sieve` reduced to `multiModulusSum` + `rationalCellPartition` |
| `RandomizedL18_4CellCount.lean` | `cell_prime_count` from integer `CellData` + the existing critical-line prime-bin supply; real-to-integer rounding proved |
| `RandomizedL18_4Numerator.lean` | `cell_numerator_count` from an actual root-progression count and the existing `PrimePatternProgressionBound`; two numeric residuals isolated |
| `RandomizedL18_4Thin.lean` | determinant-level lattice count and `thin_pair_fraction` from `ThinPairInputs`; `loss` unchanged |
| `RandomizedPaperL18_4.lean` | reassembles `PaperAnalyticAssumptions` from the eleven remaining leaves plus `L18_4Inputs` |
| `RandomizedConcreteStageCost.lean` | concrete S0 and S7 costs, with `≤ 4·(log₂N+1)²` and `≤ 12·(log₂N+1)⁴`; `ConcreteC4Hypotheses.ofS0S7` |
| `RandomizedConcreteTV.lean` | explicit `DirectFormSpec`, exact-zero toy TV instance, and a full `ConcreteC3Hypotheses` instance `bigConcreteC3` with `heps_le` proved |
| `RandomizedConcreteHitMass.lean` | C5 `hitMass` decomposed into pool coverage, survivor recurrence, descent tree, algebra, and coupling |
| `RandomizedConcreteHitMassCount.lean` | `c5abc_compl_le` proved from `C5abcInputs`; the remaining H.8 counting field is `half_mass` |

### L18.4 status

The L18.4 leaf is no longer opaque. `L18_4Inputs` defines the scales and the
deficit, and the file proves

```lean
theorem L18_4Inputs.subexpLoss : SubexpLoss I.loss
theorem L18_4Inputs.slot_le : ∀ᶠ n, slots .rationalGoodEnvironments n ≤ exp (-(2:ℝ) * scale n)
```

from four inputs. Each input now has a separate reduction:

- `large_sieve` ← `LargeSieveInputs.multiModulusSum` and
  `rationalCellPartition`; the single-modulus Parseval and Bessel lemmas are
  proved (`zmod_parseval`, `zmod_unit_bessel`, `multiModulus_residueEnergy_le`).
- `cell_prime_count` ← `CellData` plus the existing
  `cell_card_lower_from_critical_line`; the real-to-integer cell rounding and
  the supply/width compatibility are proved.
- `cell_numerator_count` ← `NumeratorCountInputs`, tied to an actual
  `progressionCount` and the existing `PrimePatternProgressionBound`; the
  remaining residuals are `mass_lower` and `error_le`.
- `thin_pair_fraction` ← `ThinPairInputs`; the per-level determinant lattice
  count (`card_modEq_le`, `det_level_card_le`) is proved, and the aggregated
  strip sum is the remaining input.

The only factor-level caveat is recorded in `RandomizedL18_4CellCount`: the
paper's equal subdivision gives width `2V/(3dK)`, while the literal field asks
for `V/(2dK(1+W))`. The module isolates this in `CellData.width` and
`cell_prime_count_of_paper_cell_width`.

### C5 hitMass status

`HitMassInputs` decomposes the good-event mass:

```text
totalLoss = preLoss + algebra.loss + coupling.loss
preLoss   = pool.loss + survivor.loss + descent.loss
```

and proves `HitMassInputs.hitMass_of_inputs` and
`toC5Inputs_of_hitMassInputs`. The C5.a pool coverage is the actual L17
`PoolCoverageBudget`; C5.b/C5.c are the existing survivor/descent recurrences.
`RandomizedConcreteHitMassCount` proves `c5abc_compl_le` from `C5abcInputs`,
leaving the single H.8 counting field `half_mass` (the paper's "at least half
the ideal mass reaches an immediate factor or an accepted dense field").

### C3 and C4 status

`RandomizedConcreteTV.bigConcreteC3` is a genuine full
`ConcreteC3Hypotheses` instance: the structural `DirectFormSpec` fields are
explicit, the sample type's `DecidableEq` obstruction is resolved with a
one-point `BigCoins` type, and `heps_le` is proved as the numeric inequality
`big_heps_le` (not assumed). The modulus is a huge opaque prime, not the paper's
class group, so this is a concrete instance of the interface rather than the
paper's sampler.

For C4, `s0Cost ≤ 4·(log₂N+1)²` and `s7Cost ≤ 12·(log₂N+1)⁴` are proved, and
`ConcreteC4Hypotheses.ofS0S7` discharges those two stages. The other eight stage
costs remain explicit.

## Waves 4-7: sub-lemma discharge and the discharged endpoint

Waves 4-7 replace most of the opaque `PaperEndpointInputs` fields by smaller
explicit certificates and compose them.

| Module group | Content |
|---|---|
| `RandomizedL18_4{CellData,CellCount,Numerator,Mass,Thin,ThinAggregate,LargeSieve,LargeSieveInputs,LatticeCount,Full}.lean` | L18.4 fully decomposed and recomposed: large sieve, RH cell counts, numerator count, mass/error, thin-pair lattice aggregation, canonical cell data, rational-cell lattice count, and the full `L18_4Certificate` |
| `RandomizedL19{SecondMoment,Energy,Poisson,ZeroMode,Thin,ThinFinite,Muq,Full}.lean` | L19.4-L19.6 decomposed into energy/denominator/zero-mode/thin certificates and recomposed in `L19FullCertificate` |
| `RandomizedC5{Algebra,Coupling,HalfMass,Full}.lean` | C5.a-e decomposed into pool coverage, H.8 half-mass, algebra (L34-L37), adaptive coupling, and recomposed in `C5FullInputs` |
| `RandomizedConcreteStageCost{S1S2,S3,S469,S5,S8}.lean` | Concrete S0-S9 costs; all ten stages have polynomial bounds and `ConcreteC4Hypotheses` compatibility |
| `RandomizedL{20_2,20_4,21_2,27_1,30,34,4,P1}.lean` | The remaining paper leaves decomposed into explicit paper-level inputs |
| `RandomizedPaperEndpointDischarged.lean` | Composes L18.4Full, L19Full and C5Full into `DischargedPaperEndpointInputs`; no `hitMass` field remains |

The capstone theorem is

```lean
theorem serialized_assembled_balancedEnvelopeInfimum_from_dischargedInputs
    (line : DirichletLZerosOnLine) :
  ∃ (k : ℕ) (sound : ∀ n ≥ 2, ...),
  ∀ (E : ∀ s n, 3 ≤ n → HardEpochData n),
    (∀ s D, s.Valid D → DischargedPaperEndpointInputs (E s) D) →
    1.9839824118071388228 < balancedEnvelopeInfimum ∧
    balancedEnvelopeInfimum < 1.9839824118071388230 ∧
    (decoder permutation correctness) ∧
    ∀ ε > 0, ∀ᶠ n, ∀ hn : 2 ≤ n,
      mean (serializedFactor ...) ... ≤
        ofReal (exp ((balancedEnvelopeInfimum + ε) * scale n))
```

`DischargedPaperEndpointInputs` contains the eleven paper leaves not reduced
here, the C1-C4 inputs, and the C5Full certificate. The old opaque L18.4 leaf,
L19.4-L19.6 leaves and `hitMass` bridge are gone. The remaining adapters are
`concrete`/`concrete_eq` (the ambient epoch family is the concrete one) and
`loss_le` (the concrete C5 total loss is dominated by the paper ledger).

### Wave 8: the real reduced-form spec and the sub-lemma layer

`RandomizedConcreteFormSpec.lean` constructs the actual `DirectFormSpec` over
`ReducedForms N` for discriminant `-8N`:

- `Form = ℕ × ℤ × ℕ` (`[A, 2b, C]`), `U = sqrt (8N/3)`;
- `roots N A` is the explicit balanced-root image of `x² = -2N` under
  `ZMod.valMinAbs`;
- `buildForm` computes `C = (b² + 2N)/A` and accepts exactly the reduced forms;
- `concreteFormSpec N hN` proves all seven `DirectFormSpec` fields.

This replaces the toy prime modulus in `bigConcreteC3` as the C3 interface.

`RandomizedDischargedAdapters.lean` reduces the three discharged-endpoint
adapters:

- `concrete`/`concrete_eq` are definitional for `concreteHardFamily` and
  `concreteCostFamily`;
- `loss_le` is equivalent to the explicit inequality between the eight-term
  concrete C5 loss and the twelve-term paper ledger
  (`loss_le_iff_explicit`);
- `dischargedInputsOfConcrete` and `dischargedInputsOfConcreteCost` build
  `DischargedPaperEndpointInputs` from concrete C1–C4/C5 inputs.

The remaining sub-lemma modules are:

| Module | Reduced content |
|---|---|
| `RandomizedL18_4LargeSieveResidual` | `perCell_ge_one` and `energy_le` from the spectral energy identity; residual `MellinConvolutionEnergyBudget` |
| `RandomizedL19EnergyMass`, `RandomizedL19ZeroModeFinite`, `RandomizedL19ThinFinite` | envelope growth, marginal mass, and the finite initial segments |
| `RandomizedL20_2Sub`, `RandomizedL20_4Sub` | saddle/CRT arithmetic, conditioned Paley–Zygmund, pool/dyad/G.11–G.12 reductions |
| `RandomizedL27_1Sub`, `RandomizedL30Sub`, `RandomizedL34Sub` | Hasse/Deuring arithmetic, curve-budget/union bounds, probe/class-count/mask arithmetic |
| `RandomizedL4Sub` | local splitting/CRT, principal-genus bridge, small-band product, reduced-form construction |

These files keep the genuinely paper-level estimates as explicit `Prop`s; no
loss, mass, count, or error is set to zero.

### Wave 9: real-form C3, good-event composition, and the fully discharged endpoint

- `RandomizedConcreteC3Real.lean` instantiates the C3 interface with the real
  `concreteFormSpec` over `ReducedForms N` (discriminant `-8N`). Its
  `ConcreteC3RealInputs` reduces the TV hypotheses to explicit `eta`/`gcdMass`/
  `hideal`/`hgcd`/`hactual`/`heps_le` fields; `c3Inputs` and `hit_prob_ge` are
  proved. This replaces the toy prime modulus of `bigConcreteC3`.
- `RandomizedC5GoodIff.lean` removes the structural `good_iff` hypothesis for
  the concrete epoch: `ConcreteEpochData.good` is definitionally the solver
  success set, and the C5 events are defined as its projections. It also
  provides a concrete `C5FullInputs` instance (`ofToyEpoch`) with positive loss.
- `RandomizedPaperEndpointFullyDischarged.lean` replaces the remaining
  `L18_4Inputs`/`L19Inputs` fields by `L18_4Certificate`/`L19FullCertificate`
  and composes the full C5 certificate. The endpoint
  `serialized_assembled_balancedEnvelopeInfimum_from_fullyDischargedInputs` has
  only the eight unreduced paper leaves, C1-C4, the full certificates, and the
  concrete adapters left.

### Wave 10: the real C3 budget and its exact obstruction

`RandomizedConcreteC3Budget.lean` discharges the definitional C3 fields for
`realEpoch`:

- `eta = 0`, `hideal` by reflexivity (`ideal` is the uniform law itself);
- `hactual` by reflexivity (`actual` is the direct retry law);
- `gcdMass = (gcdExitProb (realSpec N hN) (realJ N)).toReal`, `hgcd` by
  `le_rfl`.

It reduces `heps_le` to the single explicit inequality

```text
2·L·(1+log L)·(∑_{p|N} 4/(p−1))·(log 2N)^80 / #(ReducedForms N)
  + ∑_{p|N} 1/p  ≤  1/32,        L = sqrt(8N/3).
```

**This inequality is false for every sufficiently large `N` divisible by 3**
under the current crude `directMissingRootMass` bound: the numerator carries
`(log 2N)^80`, while the GRH class-number lower bound is only `√N/log N`, and
`∑_{p|N} 1/p ≥ 2` for `3 ∣ N`. The budget therefore grows like
`(log N)^82`, not decays. The file proves this and does not assert an
eventual-for-all-`N` statement.

For **prime** `N` the reciprocal sum is `4/(N−1)` and the budget is
`O((log N)^82 / N)`, so `heps_le` does hold eventually under
`DirichletLZerosOnLine`:

```lean
eventually_heps_le_of_prime (line : DirichletLZerosOnLine) :
  ∃ N₀, ∀ N ≥ N₀, ∀ hN h2, Nat.Prime N →
    directSamplerEpsilon (realSpec N hN) realEta (realGcdMass N hN) ≤ 1/32

exists_concreteC3RealInputs_of_prime (line) :
  ∃ N₀, ∀ N ≥ N₀, ∀ hN h2, Nat.Prime N →
    Nonempty (ConcreteC3RealInputs N hN h2)
```

**Wave 11 closes the rough branch.** `RandomizedConcreteC3Rough.lean` proves
that for `IsRough (roughThreshold n) n` the `1/B` saving dominates the
polylogarithmic numerator:

```lean
theorem eventually_heps_le_of_rough (line : DirichletLZerosOnLine) :
  ∀ᶠ n, ∀ (hN : Odd n), 3 ≤ n → IsRough (roughThreshold n) n →
    directSamplerEpsilon (realSpec n hN) realEta (realGcdMass n hN) ≤ 1/32

theorem eventually_concreteC3RealInputs_of_rough (line) :
  ∀ᶠ n, ∀ hN, 3 ≤ n → IsRough (roughThreshold n) n →
    Nonempty (ConcreteC3RealInputs n hN ...)
```

The proof uses `∑_{p|N} 1/p ≤ ω(N)/B`, `ω(N) ≤ log N/log B`, and
`B = exp((log n)^{2/3})` beating `(log N)^83`. So the real C3 budget is
discharged on exactly the rough branch the randomized endpoint uses; the false
general-`N` statement is only the small-prime branch, which the prepass handles.

### Wave 11: the last sub-lemma reductions

| Module | Reduction |
|---|---|
| `RandomizedL20_2Saddle` | saddle scale/mean to explicit smooth-number count/mass; character sums to `PrimeBinProductBound`/Mellin envelope |
| `RandomizedL20_4Conditioned` | conditioned two-point/mean to unconditioned second moment + event/complement mass; interior concentration split into base/rational/elliptic |
| `RandomizedL21_2Perron` | Plancherel split eliminated; tent smoothing reduced to Chebyshev + polynomial absorption; Perron/Fourier/density remain minimal |
| `RandomizedL27Deuring` | Deuring counts to Frobenius discriminant + Hurwitz lower bound; curve total to the `j`-line stratification |
| `RandomizedL30Younis` | Younis count to odd relative short-interval + global lower; LPP to raw model count + normalization |
| `RandomizedL34Dedekind` | zero-free/Stark/range/Chebotarev to smallest equivalent one-sided forms; slack error form |
| `RandomizedL4Faithful` | coprime composition proved by CRT; non-coprime Cox correction and squaring primitive selection isolated; `FaithfulFormComposition` shown false for odd `N` |
| `RandomizedP1Analytic` | genus-two/ECM success and cost interfaces; trial-division cost obstruction formalized |
| `RandomizedConcreteC3Rough` | rough-branch C3 budget discharged under GRH |

The remaining explicit `Prop`s are the genuinely analytic inputs of those
modules (smooth-number saddle/concentration, Perron/Fourier/tent estimates,
Hurwitz/Deuring curve counts, Younis/LPP short-interval counts, Dedekind
zero-free/Stark/Chebotarev, Cox correction, prepass success/cost).

### Wave 12: obstruction audit

The deeper reductions exposed several places where the current formal
interfaces are not just unproved but **inconsistent with the paper regime**:

- **L20.4 incoming-root complement.** `RandomizedL20_4Incoming` proves that
  `IncomingRootComplement` cannot hold when the child modulus satisfies
  `4 ≤ q n` eventually. The Gaussian root-residue estimate gives only
  `Pr(R) ≤ (1+q/σ)/q`, hence
  `Pr(g ∧ R) ≤ 3/(2q)`; a co-large `Pr(g ∧ R)` then forces `q ≤ 3`. Thus the
  `PairEventMassData` field `incoming_complement` is false in the paper’s
  large-modulus regime. The L20.4 event decomposition needs the paper’s actual
  child-root lower law (or a different mass split), not this complement.
- **L20.2 empty bins.** `PrimeBinCharacterDecay` is false for empty prime bins
  (`primeBinCharacterDecay_false_of_emptyBin`). The nonempty-bin hypothesis is
  explicit in `RandomizedL20_2DecayNonempty`. The paper-band width is reduced
  to the scalar `PaperBandScaleInequality` in `RandomizedL20_2ScalarWidth`.
- **L21.2 powers of two.** `RandomizedL21_2PaperLocal` proves that a `√p`
  window contains at most `O(log p)` powers of two, so `PowTwoCountLower` is
  false in the growing paper regime. The residual is the full short-interval
  smooth count `ShortIntervalSmoothCountLower`.
- **L27 discriminant scale.** `HasseBound` does not imply
  `HurwitzDiscriminantScale`; near the Hasse endpoints the Hurwitz class number
  can be much smaller than `κ√p`. `RandomizedL27Scale` proves the countermodel
  and identifies the scale with the central-trace window.
- **L27 raw Deuring–Waterhouse.** The classical identity is weighted by
  `1/#Aut(E)`, not the raw curve count. `RandomizedL27Waterhouse` proves the
  weighted form and shows the raw exact identity is false over odd
  characteristic (`two_le_classAutOrder`).
- **L4 faithful composition.** `FaithfulFormComposition` is false for odd `N`
  (the form `[2,0,N]` has no form of leading coefficient `4`). The correct
  Cox-corrected law is proved in `RandomizedL4Cox`.
- **C3 general `N`.** The literal real C3 budget is false for large `N`
  divisible by 3; the rough branch is proved in
  `RandomizedConcreteC3Rough`.

These are formalization/interface corrections, not claims that the manuscript’s
sharper estimates are false. They are the main reasons the remaining endpoint is
still conditional.

### Waves 13-14: leaf assembly and the remaining honest inputs

Wave 13 replaces the opaque paper leaves with named, reduced certificates:

| Module | What is now reduced |
|---|---|
| `RandomizedL20_2PaperSmooth`, `...PaperMass` | paper-regime smooth count/mass from the fixed-power saddle estimates; only `log 2 ≤ D log D` remains |
| `RandomizedL20_2ConcentrationLeaf` | a real `ConcentrationLeaf` built from `SaddleConcentrationSource`, with the manuscript `a = 1/48` exponent |
| `RandomizedL20_2ScalarWidth`, `...BandScale` | band width to the floor-free scalar `PaperBandFloorFreeCore` |
| `RandomizedL20_4ChildLower`, `...PairAlt` | the false `IncomingRootComplement` is replaced by `ChildRootMassLower` and the disjunction event `g ∨ R`; both pair-event masses follow |
| `RandomizedL20_4{EtaSource,BaseSource,RationalSource,Additive,Top}` | G.11 base/rational/eta sources and the additive G.12 comparison |
| `RandomizedL20_4LeafAssembly` | a real `SubexpLeaf` from `L20_4SourcedLeafInputs`; the single remaining estimate is `PaperTopComparison` |
| `RandomizedL21_2LineBound` | `VerticalLineBound` from the explicit `ZetaStripInput` (strip non-vanishing + line lower bound) via Borel-Carathéodory |
| `RandomizedL21_2Remainder` | the exact `-ζ'/ζ` contour identity is proved from the rectangle residue theorem; `PerronShiftRemainder` follows from `ReferencePerronBound`/`ContourRemainderBound`/`VerticalTailBound` |
| `RandomizedL21_2PaperLocal` | powers of two are proved insufficient in the growing regime; the residual is `ShortIntervalSmoothCountLower` |
| `RandomizedL27Siegel`, `...ClassNumber` | Hurwitz/Siegel lower trace from the Dirichlet class-number formula plus the absence of an exceptional `L(1,χ)` sequence |
| `RandomizedL27Waterhouse`, `...Weighted` | the classical weighted Deuring/Waterhouse identity as an explicit finite model count; orbit-stabiliser double count proved |
| `RandomizedL27Fiber`, `...Window`, `...KillLaw` | the `j`-line fiber count, central trace window, and the exact weighted kill-mass law |
| `RandomizedL30Interval`, `...ShortInterval`, `...GlobalLower` | the paper-scale short-interval/global counts from explicit prime-bin and binomial data, with a genuine positive witness count |
| `RandomizedL34DedekindStrip`, `...ClassicalRegion` | Dedekind strip input from the classical height-dependent region plus the explicit height bound `log(|Im ρ|+2) ≤ log|Δ_E|` |
| `RandomizedL34ClassicalStark`, `...Stark`, `...Range` | classical Stark exceptional zero at `1 - 1/(4F log Δ)` and the range/Chebotarev side arithmetic |
| `RandomizedL4Cox`, `...Bands` | the non-coprime Cox composition and the split-prime band assembly |
| `RandomizedP1Prepass` | subexponential prepass interface; trial division is proved *not* subexponential, making the ECM/genus-two gap explicit |
| `RandomizedPaperEndpointWave13` | `Wave13Inputs → FullyDischargedInputs` and the serialized endpoint |

The still-unproved statements are therefore concentrated in:

1. a uniform lower bound `L(1,χ_D) ≥ l > 0` (Siegel's theorem), equivalently no
   exceptional sequence;
2. the classical zero-free region for Dedekind zeta plus the zero-height bound;
3. smooth-number saddle/concentration and the paper short-interval counts;
4. the truncated Perron reference bound in the `T ≫ u` regime;
5. the subexponential prepass success/cost (ECM/genus-two);
6. the L4 band bit budget.

### Wave 15-16: further discharges and two interface corrections

- **Wave 15 endpoint** (`RandomizedPaperEndpointWave15`): the L4 leaf is the
  proved bit-budget realization, the L27 leaf is `L27StageOneFinishInputs`, the
  L34 leaf is `L34ChebotarevSidesInputs`, C5 is built by `c5FullOfCount`, and
  the L19.6 thin slot comes from `ThinLatticeData`.
- **L21.2 reference Perron bound is unconditional**
  (`RandomizedL21_2ReferenceBound.referencePerronBound`): the library kernel
  bound `GlobalTheory.PerronPsi.kernel_bound` is uniform in `T`, so the
  `T ≤ u` side condition is removable. This closes one previously listed input.
- **`StripZetaBound` was false as stated** (`RandomizedL21_2StripBound`): it
  quantifies over `Re s = 1 + ε`, where `ζ'/ζ` has the pole. The correct
  pole-free statement `StripZetaBoundOffPole` is proved unconditionally under
  `RiemannZetaZerosOnLine` with an explicit constant `stripK`, and recomposed
  into `ContourRemainderBound`/`PerronShiftRemainder`.
- **Wave 14 L30 vacuity repair**: the fixed-density form
  `c p^{3/2} ≤ centralOddSmoothCount` together with `A B ≥ 4` and `A C ≤ c`
  (and the global lower/upper sandwich `B ≤ C`) is contradictory. The Wave 14/15
  records now use the paper-scale `YounisOddPaperShortCount` with the
  `exp (-(1+ε) t_p)` factor, which is the actual manuscript statement.
- **L4 bit budget** (`RandomizedL4BitBudget`): the paper private budget
  `⌊(n-1)/2⌋ - 2` is positive, `(2^bits)^2 ≤ 2N`, the full split band is
  realized under the budget, and `unrealizedTuples` has cardinality zero.
- **L18.4 cell/numerator and thin lattice counts**
  (`RandomizedL18_4CellFinish`, `RandomizedL18_4ThinFinish`): the cell prime
  supply and pattern progression error are reduced to explicit finite sums; the
  thin/small-determinant fractions are genuine normalized counts.
- **C3 composite-`N` prepass accounting** (`RandomizedConcreteC3Prepass`): the
  rough branch uses `realBudget`, the small-prime branch a nonzero prepass TV
  charge, giving an all-`N` filtered `C3Inputs` and `exists_prepassC3Inputs`.
- **L19.4 Poisson/energy and L19.6 thin** (`RandomizedL19PoissonEnergy`,
  `RandomizedL19ThinWiring`): explicit finite mode/mass data with Cauchy–Schwarz
  energy identities and genuine nonzero losses; the thin certificate is wired
  into `L19FullCertificate.withThin`.

### Wave 17: constant Perron reference and the last interface repairs

- **Absolute constant Perron reference.** `RandomizedPaperEndpointWave17`
  proves `referencePerronBound_of_errorBound_absolute`: the truncated Perron
  error is `C(v log²v/T + log v) ≤ (2C+2)√v log²(2v)`, so the reference constant
  can be an absolute `wave17KrefConst = 2C+2`. The earlier `X`-growing
  `wave16Kref` made `Wave16L21_2Inputs.Ksum_le` unsatisfiable on unbounded `X`;
  wave 17 derives `Ksum_le` from `Kline = max KlineRaw (π(Kref+Kcont+Ktail))`
  and proves `lineBound` by monotonicity.
- **`Wave17Inputs`** is the strongest endpoint; the conclusion is
  `serialized_assembled_balancedEnvelopeInfimum_from_wave17Inputs`, with the
  perron reference/horizontal-remainder fields no longer assumed.
- **Node-count interface.** `FailureData.nodes_pos` (and the copy in
  `L30Inputs`) was `∀ n, 0 < nodes n`, which contradicted
  `factor_tree_nodes : nodes n ≤ 2n` at `n = 0`. It is now
  `∀ n, 1 ≤ n → 0 < nodes n`; the epoch regime is `n ≥ 3`, so nothing is lost
  and the structure is inhabited.
- **L19 zero mode and L34 zero-free arithmetic.** A concrete diagonal spectral
  `ZeroModeCertificate` with positive retained/discarded energies and an
  explicit elliptic-discard ratio; and the paper's `β₀ = 1 - 1/(4F log|Δ|)`
  proved to lie in `(0,1)` and to satisfy the Stark/strip/classical-region
  inequalities.

### Wave 18: non-vacuity and the C5 ledger repair

- **L20.2 source witness** (`RandomizedL20_2SourceWitness`): an explicit
  `SaddleConcentrationSource` built from the actual smooth-number cell, with
  `a = 1/48`, positive saddle mass, and loss `(1/2)/mass > 0`. This makes the
  Wave 17 `l20_2` field non-vacuous.
- **L21.2 tent witness** (`RandomizedL21_2TentWitness`): an explicit
  `TentProfile` with sharp finite Plancherel, nonzero low-band energy, the
  three Fourier band bounds, and a bad-set fraction `≥ 1/3`.
- **Factor-tree interface.** `FactorTreeNodes` is now guarded at `1 ≤ n`
  (a factor tree at input `0` is outside the epoch regime), so
  `FailureData` is inhabited: `RandomizedL30CountsNonvacuous` and
  `RandomizedWave17Audit` both construct explicit witnesses
  (`nodes = 1`, `k = 1200`, `pTrial = 1/2`, positive failure probability),
  and `Nonempty Wave14L30Inputs` is proved.
- **C5 placeholder repair.** `c5algebraOfCount` had three losses set to `1` for
  the events `oddDegreeOk = True`, `valuationOk = True`, `henselOk = True`.
  Those events have exact failure probability `0`, so the losses are now `0`
  (with proofs from `pmfProb_not_true_eq_zero`). Consequently the C5 total is
  `pool + survivor + descent + algebraMass + coupling`; the previous `+3`
  made the Wave 15/16/17 `loss_le` adapter unsatisfiable (a constant `3` versus
  a ledger total that is eventually `≤ 1`).

- **Perron and L21.2.** `RandomizedL21_2ReferenceBound` proves the truncated
  Perron reference bound with an **absolute** constant `2C+2`;
  `RandomizedL21_2TailBound` proves the vertical contour shift
  `X³ → X³+1` unconditionally under RH with `tailK = 28 wideC + 3`;
  `RandomizedL21_2StripBound` proves the pole-free strip bound; and
  `RandomizedL21_2LocalFromGRH` shows the L30 global bin strip is centred at
  `p²/4` and therefore **cannot** supply the L21.2 central window `(p−√p,p+√p)`.
  The L21.2 local count is therefore genuinely the paper's central-density
  construction, not the global smooth count.
- **L19 common scale.** `RandomizedL19ConcreteAssembly` inhabits the full
  `Wave15L19Inputs` at `commonW n = concreteW n + 2`. It proves that no
  `PoissonQuotientInputs` can live at `concreteW` (at `n = 0`, `e^{W 0} < 3`
  admits only one prime mark), so the zero-mode certificate is re-presented at
  the common scale with the same ellipse geometry.
- **Wave 17 non-vacuity.** `RandomizedWave17Audit` proves
  `nonempty_wave17Inputs_of_remaining`: the `Wave17Inputs` record is inhabited
  by the good one-point epoch and small C5 budgets, so `loss_le` is discharged
  by construction and no field is structurally impossible. The remaining inputs
  are exactly the ten analytic leaf records plus C1–C4.

- **Central bin obstruction.** `RandomizedL21_2CentralBin` constructs the honest
  central schedule (`P^m = p`, additive width `√p/4`) and proves the products lie
  in the literal window `(p−√p, p+√p)`. It then proves the L30 prime-supply
  guard is **false** for every `K ≥ 0` in the `√p` window: the GRH prime-count
  error is larger than the window width. Thus the central short-interval smooth
  count cannot be obtained from the L30 insertion argument; it is the genuine
  paper-level estimate that remains in L21.2.

- **Zeta line input.** `RandomizedL21_2LineMinimal` identifies the exact
  residual hypothesis: `ZetaLineZeroFree X` (no zero of `ζ` on
  `Re s = 2/3`, `|Im s| ≤ 2X³`). It proves this is equivalent to the existence
  of a positive lower bound `b n ≤ ‖ζ(2/3+iu)‖`, relates it to the range-local
  `O(log²)` log-derivative bound and to `ZetaLineEstimate`, and shows it follows
  from `RiemannZetaZerosOnLine`. A zero on `Re s = 2/3` is not excluded by the
  classical region, so this is a genuine input.
- **Siegel `L(1,χ)`.** `RandomizedL27LOneSiegel` proves that the classical
  Siegel `ε`-loss bound and the Brauer–Siegel `c√D/log D` bound are *strictly
  insufficient* for the constant `κ` (explicit countermodels), and isolates the
  smallest sufficient input `SiegelLOneLower`, equivalent to
  `NoExceptionalLOneSequence` under class-number positivity and implied by the
  Landau–Page alternative. It rebuilds `L27HurwitzAssemblyInputs` from it.
- **L30 upper density.** `RandomizedL30UpperDensity` isolates
  `PaperScaleSmoothUpper` and proves the odd-density reduction from it, plus a
  Rankin-based sufficient condition. It also proves a sharp negative result: the
  genuine Dickman bound `ρ(u) ≤ exp(-(1-δ)u log u)` is *weaker* than the
  paper-scale upper density at this cutoff, because `u log u ≤ t_p/(1+ε)`, so
  the paper-scale upper bound is an additional estimate, not a consequence.

- **Effective Chebotarev.** `RandomizedL34EffectiveChebotarev` states the
  effective Chebotarev estimate as `EffectiveChebotarevStatement` with the
  standard range condition `x ≥ exp(K (log|Δ|)²)`, proves it implies the L34
  residual count slack, and reduces the error-negligibility conditions to two
  explicit log budgets. It also proves those budgets are *not* consequences of
  the standard statement: a factorial factor `F = e^{1000}` satisfies the
  statement but violates both. The missing content is exactly an upper bound on
  the factorial factor against the exponential gain.

- **L21.2 concrete leaf.** `RandomizedL21_2ConcreteLeaf` builds an actual
  `Wave17L21_2Inputs` on the elementary profile with the three-mode tent witness,
  the proved Fourier band bounds, the unconditional vertical tail and the
  elementary growth relations. Only two residual components remain: the zeta
  side (`RiemannZetaZerosOnLine` plus the line estimate / `ZetaLineZeroFree`)
  and the central `ShortIntervalSmoothCountLower`. RH is genuinely required: the
  line condition alone does not exclude zeros off `Re s = 2/3`.

### Wave 18: the single residual bundle

`RandomizedPaperEndpointWave18` defines `PaperResidualInputs D`, a 73-field
named record, and proves

```
serialized_assembled_balancedEnvelopeInfimum_from_wave18Inputs
  (R : ∀ D : ℝ, PaperResidualInputs D) :
  ∃ k sound, 1.9839824118071388228 < balancedEnvelopeInfimum ∧
    balancedEnvelopeInfimum < 1.9839824118071388230 ∧
    (decoded factors are a permutation of the prime factors) ∧
    (expected serialized cost ≤ exp ((infimum + ε) scale n))
```

through `toWave17Remaining` and `nonempty_wave17Inputs_of_remaining`. The field
groups are:

- **zeta/GRH**: `line : DirichletLZerosOnLine`, `zetaRH`;
- **L21.2**: the profile and its elementary parameters, the Fourier band bounds,
  the vertical tail, `ZetaLineZeroFree` plus the range-local log-derivative
  bound, and the central `ShortIntervalSmoothCountLower`;
- **L30**: `PaperDensityGrowth`, the *sharp* global upper density
  `global/p² ≤ C exp(-u log u)` and the *sharp* central interval count at
  `exp(-u log u)`, the eventual binomial lower bound, the Cantor cost data and
  the failure data;
- **L27**: class-number formula, `SiegelLOneLower`, Hasse, the weighted
  Deuring/Waterhouse model, the `j`-line fiber count, the central trace window,
  the kill-mass law and the budget arithmetic;
- **L34**: `L34EffectiveChebotarevInputs`, the Dedekind classical region plus
  zero-height bound, and Stark;
- **L18.4/L19/L20.2/L20.4**: the recomposed certificates and sources;
- **prepass and control**: `SubexpPrepassInput` and C1–C4.

### Wave 19: the L30 density normalization repair

`RandomizedL30Normalization` proves that the previously used
`GlobalOddUpperDensity C p (paperT p) (paperError ε)` (same `ε` on both the
local and global side) is **false for every `C`**. The exact identity is

```
(1+ε)(u log u) = t_p - (log p / t_p)(log log log p + 2 log(1+ε) - 2 log 2),
```

so `u log u = t_p/(1+ε)(1-o(1))`, and `exp(-u log u)` is *larger* than
`exp(-(1+ε)t_p)`. The file proves the falsity from the already-proved global
lower bound at `ε/2`, and hence `PaperResidualInputs → False` for the old
record.

The repair (`RandomizedL30Sharp`, `RandomizedL30SharpWitness`,
`RandomizedL30Normalization`, and edits to the Wave 13/14/18 records):

- introduces `GlobalOddUpperDensitySharp` and
  `PaperScaleSmoothUpperSharp` at the true exponent `u log u`, plus
  `YounisOddPaperSharpIntervalCount`/`YounisOddPaperSharpCount`;
- derives relative density through `paperRelative_of_sharpUpper` and the
  central count through `paperCentralCount_of_sharpUpper(_grh)`, never through
  the old `short count + same-ε upper` pair;
- proves the corrected sharp fields are **not refuted** and constructs an
  explicit nonempty `Wave14L30Counts` (`p = 4`, central count `1`, global
  count `4`, all constants positive);
- also proves `GlobalOddUpperDensityEps` (the `(1-ε)` weakening) is safe, and
  `not_relative_of_epsUpper_and_paperLocal` shows it cannot be combined with the
  paper local count at `(1+ε)t_p` — the sharp exponent must be used on both
  sides.

`PaperResidualInputs` now carries `l30SharpUpper` and `l30SharpCentral`; the
old `l30PaperScaleUpper`/`l30CentralCount` fields are gone.

`RandomizedWave18Audit` gives the final field-by-field status of the 73-field
record:

| block | proved/inhabited | reduced | refutable |
|---|---:|---:|---:|
| GRH | 0 | 2 | 0 |
| L21 structural | 19 | 0 | 0 |
| L21 analytic | 0 | 4 | 0 |
| L30 arithmetic/data | 17 | 0 | 0 |
| L30 analytic (sharp) | 0 | 3 | 0 |
| L27 | 2 | 16 | 0 |
| L34 | 0 | 1 | 0 |
| L18.4 / L19 / L20.2 / L20.4 | 2 | 2 | 0 |
| P1 | 1 | 0 | 0 |
| C1–C4 | 0 | 4 | 0 |
| **total** | **41** | **32** | **0** |

The audit proves the sharp L30 fields are not refutable (`l30SharpUpper_not_refutable`,
`l30SharpCentral_not_refutable`), re-proves the old positive-error upper density
refutable, and checks every unguarded positivity field at `n = 0`. It also
proves the L30 central interval is disjoint from the L21.2 window
(`centralOrderInterval_disjoint_shortInterval`) and that a `logDeriv` bound is
insensitive at zeros (`logDeriv_eq_zero_of_zeta_eq_zero`), so `ZetaLineZeroFree`
is genuinely separate from the line estimate.

Finally, `RandomizedL30SharpRankin` reduces the sharp upper density to the
Euler-product saddle and proves the sharp estimate with constant `C = 1` at the
exact exponent `-u log u`; the `(1+o(1))` saddle error is absorbed by the
`-u log log u + u` slack. `RandomizedL30RankinEuler` notes that the all-tilt
form `RankinEulerSaddleUpper` is **false** (the `α = 1 - 1/log Y` tilt leaves
the Euler product at `e^A` while `log log Y → ∞`), and replaces it by the true
optimal-saddle input `PrimeReciprocalSaddleUpper`
(`∑_{q≤Y} q^{-α} ≤ C e^s/s`), from which the `C = 1` sharp upper bound follows
with explicit constants `rankinPrimeConstant = 32`,
`rankinEulerConstant = 128`.

The audit also provides a smaller final interface:
`PaperResidualModulo` and
`serialized_assembled_balancedEnvelopeInfimum_from_moduloInputs`, with the
structural L21/L19/L20.2/P1/Cantor data already discharged.

- **L34 factorial budgets discharged.** `RandomizedL34FactorialBudgets` proves
  the error and discarded-ideal log budgets from the elementary Stirling bound
  `log k! ≤ k log k` and the `T⁶` range plus `degree ≤ T`, with explicit
  thresholds; the budgets are no longer extra assumptions once the range input
  and effective statement are supplied.
- **L19 finite energy bounds.** `RandomizedL19EnergyBounds` proves all five
  residual `Prop`s (`EnvelopeGrowth₁/₂`, `MassLowerBound₁/₂`,
  `DenominatorGrowth`) for an explicit finite Poisson model with positive
  masses/energies and the same quotient as the concrete assembly.
- **L27 `κ` scalar.** `RandomizedL27KappaBudget` shows `CurveBudget` gives
  `θ ≤ 4`, hence the assembly bound `κ ≤ c√θ` implies the weakened `κ ≤ 2c`
  (the converse is false, with counterexamples), and the only scalar content is
  the equivalent squared inequality `(κ/c)² ≤ θ`. `CurveBudget` alone does not
  bound `κ`.

- **L18.4 energy residual from GRH.** `RandomizedL18_4EnergyGRH` proves the
  energy residual from the nonprincipal prime-bin Mellin estimate of
  `DirichletLZerosOnLine` and the numerator support from the cell count, with
  strict positivity and a genuine nonzero error witness; it assembles
  `LargeSieveFinishData`.

### Wave 20: the L34-budget-refined endpoint

`RandomizedPaperEndpointWave18L34` replaces the bundled `l34 :
L34EffectiveChebotarevInputs` field by the raw Chebotarev parameters
(`degree`, `discLog`, `T`, count/inert data, `cZ`, `cbr = 1/16`, the effective
statement, zero-free/Stark/range data, the log-integral bracket, probe/class
budgets). It derives

- `F = absoluteFactorialFactor degree = (2·degree)!`,
- both factorial log budgets from
  `RandomizedL34FactorialBudgets.chebotarevErrorLogBudget_of_threshold` and
  `degreeLossLogBudget_of_threshold`,
- `T → ∞` from the scale-cubic condition,

and proves `PaperResidualInputsL34 → PaperResidualInputs` plus
`serialized_assembled_balancedEnvelopeInfimum_from_wave18L34Inputs`. The only
added scalar condition is the uniform threshold
`max (errorLogBudgetThreshold …) (degreeLossLogBudgetThreshold …) ≤ T n`, which
is a growth condition on `T`, not the budgets themselves (the Stirling proof
only gives them eventually).

### Wave 21: collapsing the L21.2 structural block

`RandomizedPaperEndpointWave21` replaces the 24 L21.2-specific fields of
`PaperResidualInputs` (the zeta-side bundle plus the 23 profile/Fourier/tail
fields) by the single two-component `ConcreteLeafResidual` from
`RandomizedL21_2ConcreteLeaf`. The new record has 50 fields, and the
`l21*` hypotheses are gone; the only L21 content left is the zeta side
(`RiemannZetaZerosOnLine` plus the line estimate and `ZetaLineZeroFree`) and
the central `ShortIntervalSmoothCountLower`. The endpoint
`serialized_assembled_balancedEnvelopeInfimum_from_wave21Inputs` is proved.

### Wave 24 (repair): the E-generic endpoint and two interface falsehoods

Two interface defects were found and are being repaired:

- **The `Egood` specialization is vacuous.** `RandomizedC1C2FromConcrete` proves
  `¬ C1Inputs Egood` (the placeholder transcript has `publicRoot = 1` but a
  hidden unit `2` with `2² ≠ 1` in `ZMod 15`), hence
  `¬ Nonempty (PaperResidualInputsFinal D)`. `Wave18`/`Wave22` therefore prove
  statements about an empty hypothesis record and are not the algorithm. The
  valid shape is Wave 17, which quantifies over `E` and uses `E` in the
  conclusion; `RandomizedPaperEndpointWave24` rebuilds the reduced record in
  that shape. Its `concreteFamily` non-vacuity witness still uses the
  placeholder `goodEpochOfLe`, whose `GlobalProductIdentity` is false, so that
  witness is conditional on a false identity; the endpoint itself is unaffected
  because `E` is universally quantified and `C1Inputs (E s)` is an explicit
  field.
- **The zero-sequence interface is vacuous.** `ZetaZeroSequence` has no
  completeness field, so `DedekindZeroFreeInput` can be satisfied by omitting
  every zero above `β₀`. `RandomizedL34ZeroFaithful` proves this
  (`zeroFunction_current_not_faithful`,
  `dedekindZeroFreeInput_not_imp_complete`) and defines the faithful all-zeros
  packet `DedekindZeroFreeInputComplete`, which for `ζ_K` is equivalent to
  `DedekindZetaStripInput`. The packet is restricted to `Re < 1`, which also
  excludes Mathlib's junk zero at `s = 1` (`LSeries` is a `tsum` and its value
  at `1` is the junk value `0` when the defining series diverges).

### Wave 25: the sharp L30 upper bound is unconditional

`RandomizedL30PrimeReciprocal` proves the prime-reciprocal saddle estimate
unconditionally from Mathlib's explicit Chebyshev bound
`π(x) ≤ 2(log 4)x/log x + √x`, Abel summation and one integration by parts:

```
primeReciprocalSaddleUpper_rankinPrimeConstant :
  PaperDensityGrowth p → 0 < ε → PrimeReciprocalSaddleUpper 32 p ε
paperScaleSmoothUpperSharp_one_unconditional :
  PaperDensityGrowth p → 0 < ε → PaperScaleSmoothUpperSharp 1 p ε
```

so the entire Rankin/Euler-product chain now has no hypotheses beyond the
paper density growth and `ε > 0`. `Wave25` removes the `l30SharpUpper` field and
derives it from the arithmetic condition `1 ≤ l30C` by monotonicity.

### Wave 26: removing the L30 binomial and upper-density fields

`RandomizedL30NoBinomial` defines `Wave14L30CountsNoBinomial`, replacing the
finite-set binomial lower bound `GlobalOddBinomialCount` by the direct
`global_lower : YounisOddGlobalLower` (which `RandomizedL30SmoothDensity`
derives from GRH + density growth at constant `1/8`). No ledger consumer needs
the binomial bound (`toWave13Counts` consumes `global_lower` directly), and the
literal Wave-14 round trip only needs the binomial as an argument. A Wave-26
agent is combining this with the Wave-25 derived upper density so that the
generic L30 leaf has only the sharp central short-interval count as its
analytic input.

- **The C1 product identity is a real epoch property.** `GlobalProductIdentity`
  is not a consequence of `ConcreteEpochData` (the solver is arbitrary), and the
  placeholder `goodEpochOfLe` fails it at `N = 15`
  (`not_globalProductIdentity_goodEpochOfLe`). `RandomizedConcreteC1` builds a
  repaired concrete epoch with an explicit finite square-root search
  (`concreteSolver`) and proves `concreteEpoch_globalProductIdentity` and
  `c1Inputs_concreteEpoch`. The search is charged to stage `S0`, so this is a
  genuine (costly) epoch, not a free oracle; it shows the C1 field is
  inhabitable but does not by itself give the paper's cost bound.


### Wave 27-29: RH-only L21 and the arithmetic Stark content

- `RandomizedPaperEndpointWave27` removes the entire `ZetaSide` bundle from
  L21.2: `VerticalLineBound` is derived directly from
  `stripZetaBoundOffPole_of_RH` and the vertical tail from
  `verticalTailBound_of_RH`; the L21 residual is exactly
  `RiemannZetaZerosOnLine ∧ ShortIntervalSmoothCountLower`.
- `RandomizedPaperEndpointWave28` proves that
  `StarkExceptionalZeroInput beta0 F discLog` is definitionally just
  `0 < F`, `0 < log|Δ|` and `beta0 ≤ paperBeta0` — it stores no zero
  information — and replaces it by that arithmetic content in
  `Wave28L34Inputs`.
- A Wave-29 agent is merging the two reductions with the Wave-26 L30 record
  into one E-generic endpoint.


### Wave 29: the combined E-generic endpoint

`RandomizedPaperEndpointWave29` combines the Wave-27 L21 reduction (RH plus the
central short count), the Wave-28 Stark replacement, and the Wave-26 L30
reduction (a single sharp central count) into one record of **18 fields**. The
endpoint stays `E`-generic. Its analytic residual names are:

```
zetaRH, localCount, short_interval,
hurwitzClassNumber, siegelLower, hasse, waterhouseTrace,
killMass, curveBudget,
zeroFree, cheb, range, beta0_le_half,
l18_4, l19, l20_2, l20_4,
c1, c2, c3, c4, concrete, p1
```

### Wave 30: the central density and class-number residuals

- `RandomizedL30CentralCount` proves the L30 insertion guard is **false for
  every `K`** at the central scale (the per-bin width is `< 1` while the guard's
  left side is `≥ 1`), so the GRH prime-bin route cannot produce the central
  count. It reduces `YounisOddPaperSharpIntervalCount` exactly (up to the forced
  factor `4`) to the sharp local smooth-density count
  `SharpCentralOddSmoothCount`. The residual is therefore a Dickman/Buchstab
  short-interval density theorem, not a prime-supply estimate.
- `RandomizedL27ClassNumberFormula` derives the Dirichlet class-number formula
  for maximal imaginary quadratic orders from Mathlib's Dedekind-zeta residue
  (leaving `FundamentalOrderFieldRealization` and
  `DedekindZetaResidueIsQuadraticL` as the exact geometric/analytic residuals)
  and isolates the non-maximal order-conductor formula and the Hurwitz
  decomposition `H(D) = Σ_{g|f} 2h(D₀g²)/w(D₀g²)`. It proves the unweighted
  `DirichletClassNumberFormula` is the wrong statement on non-maximal orders
  (it would force the conductor product to be `1`) and keeps Siegel's
  `L(1,χ)` input strictly separate.


- `RandomizedL27ResidueFactorization` reduces the maximal-order residue
  identification to the abelian factorization with one principal character
  (`AbelianFactorizationWithRiemannZeta`) plus the explicit product identity
  `∏_{i≠i₀} L(1,χ_i) = L1 D` (`QuadraticCharacterProduct`). Given the
  factorization, the residue identity is *equivalent* to that product identity,
  so the geometric/analytic residual is now precisely factored into
  (i) the maximal-order field realization and (ii) the nonprincipal product.


- `RandomizedL30Dickman` formalizes the Dickman factor `exp(-u log u)` and an
  exact Buchstab decomposition: the map `(P,a) ↦ aP` is bijective onto the
  central smooth orders, and the count splits exactly into large-prime and
  small-prime parts. It reduces the sharp odd central count to
  `BuchstabLargePrimeShortIntervalLower` plus an odd-half parity fraction, and
  gives an explicit non-vacuous witness at `p = 9`. The residual is now a
  single short-interval Buchstab estimate, not a generic density assertion.
- `RandomizedL27MaximalOrder` realizes the maximal orders for `D = 4` and
  `D = 3` using `CyclotomicField 4` and `CyclotomicField 3`: it proves
  `discr = -4/-3`, signature `(0,1)`, regulator `1`, class number `1`,
  torsion order `4/6`, and the residues `π/4` and `π/(3√3)`. For general `D`
  it isolates `QuadraticFieldGap` (the integral basis/discriminant computation
  for `AdjoinRoot (X² + D)`) and proves the reduction to
  `FundamentalOrderFieldRealization`.


### Wave 31: Buchstab and parity fields in the endpoint

`RandomizedPaperEndpointWave31` replaces the single L30 analytic field
`YounisOddPaperSharpIntervalCount c` by the two explicit fields derived from
the Dickman/Buchstab decomposition: `BuchstabLargePrimeShortIntervalLower c`
and `CentralOddHalfParity θ` (with `θ = 1/2` or `3/8`). The effective sharp
count constant is `θ*c`, `AC_le` is adjusted accordingly, and the H.3 failure
loss is unchanged. The record has 24 residual names; the L30 analytic content
is now exactly the Buchstab short-interval estimate plus the parity fraction.


- `RandomizedL27GaussianFactor` constructs the character `χ_{-4}` mod 4, proves
  the local-factor identity `gaussianLocal = zetaLocal · chiLocal` at every
  prime (ramified/split/inert), derives `ζ_{ℚ(i)}(s) = ζ(s)L(s,χ_{-4})` for
  `Re s > 1` from the Dedekind-zeta Euler product, and computes the residue
  `π/4` from `L(1,χ_{-4}) = π/4`. The exact residuals are the Dedekind-zeta
  Euler product, its all-`s` meromorphic continuation, and the Abel/Dirichlet
  bridge for the beta value.


- `RandomizedL30BuchstabProof` proves the exact Buchstab split and the
  containment of the small-prime part in the `√y`-smooth central set, but also
  proves the **negative** result that the Rankin upper bound is eventually
  larger than `C p^{3/2} ρ(u)`, so it cannot control the small-prime part.
  The residual is now exactly a short-interval upper bound
  (`CentralSqrtSmoothUpper`) or directly the large-prime short-interval lower
  bound; a positive-proportion sub-interval version is also reduced.
- `RandomizedL34RangeArithmetic` derives `ChebotarevT6RangeInput` from the paper
  choice `T = exp(C (log|Δ|)^2)`, and reduces the raw Wave-18/29 range fields to
  explicit growth conditions (`degree ≤ log|Δ|`, `log|Δ| ≥ e`, constant margin).
- `RandomizedL34EffectiveInhabitant` constructs an explicit
  `L34EffectiveChebotarevInputs` with loss `(1/2)^{(n+2)^10}`; it shows the
  faithful `Li` bracket fails at `cbr = 128` and is available at the proved
  Stark constant `cbr = 1/16`.
- `RandomizedL21BaseInhabitant` constructs a concrete `L21_2Inputs` (finite
  measure Fourier gap, real smooth/bad cardinalities) and inhabits the L20.4
  source leaf modulo `perronShift` (provable unconditionally from the reference
  and strip bounds) and the central `ShortIntervalSmoothCountLower`.


### Wave 32: parallel reductions (Gaussian, quadratic fields, Buchstab, range, inhabitants)

- `RandomizedL27GaussianFactor`: `χ_{-4}`, local factors, `ζ_{ℚ(i)} = ζ·L(χ_{-4})`
  on `Re s > 1`, residue `π/4`; residuals are the Dedekind Euler product,
  continuation and beta value.
- `RandomizedL27QuadraticField`: for squarefree `D>0`, the full ring of
  integers (both mod-4 cases), discriminant `-4D`/`-D`, signature `(0,1)`,
  regulator `1`; `QuadraticFieldGap ↔ QuadraticArithmeticInput` (only the
  class-number/torsion-order identifications remain).
- `RandomizedL27HurwitzArithmetic`: `OrderConductorCover` proved
  unconditionally, plus the conductor-product normalization/geometric bound,
  Euler's `φ(f)/f` product, the Hurwitz splitting, and the assembly of
  `HurwitzClassNumberFormula`.
- `RandomizedL27WaterhouseSmall`: the weighted Deuring/Waterhouse identity is
  verified for `p=3` with explicit weighted/Hurwitz values.
- `RandomizedL30BuchstabProof`: exact Buchstab split and small-prime
  containment; proves the Rankin upper bound is eventually *larger* than
  `C p^{3/2} ρ(u)`, so it cannot control the small-prime part. The residual is
  now a short-interval upper bound (`CentralSqrtSmoothUpper`) or the large-prime
  lower bound.
- `RandomizedL34RangeArithmetic`: `ChebotarevT6RangeInput` from
  `T = exp(C(log|Δ|)^2)`.
- `RandomizedL34EffectiveInhabitant`: explicit L34 inhabitant; faithful `Li`
  bracket fails at `cbr=128`, available at `cbr=1/16`.
- `RandomizedL21BaseInhabitant`: concrete `L21_2Inputs`; L20.4 source leaf
  inhabited modulo the Perron shift (provable) and the central count.
- `RandomizedC3C4Concrete`: C3 holds for both concrete epochs; C4 fails for the
  C1-correct root-search epoch at every fixed ceiling, so C1+C4 cannot be
  satisfied by a free/cheap epoch.
- `RandomizedWave29Inhabitation`: the non-analytic part of
  `PaperResidualFor29` is explicitly inhabited at the repaired epoch; the exact
  residual is eight leaves (`l18_4, l21, l27_data, l27_finish, l30, l34, p1,
  c4`), and the fake `p=4` L30 witness is proved not to satisfy
  `PaperDensityGrowth`.


### Repaired: L18.4 growth fields are guarded at the paper regime `3 ≤ n`

The unguarded interface was inconsistent: at `n = 0` (`scale 0 = 0`) the
`D^{O(1)}` bounds gave `W 0 ≤ 1` and `d 0 ≤ 1`, while `CellData.width 0` and
`CellData.B_le_V 0` forced
`1 ≤ exp(3W/4) ≤ B−A ≤ exp W − 2 < 1`.  The same contradiction occurred at
`n = 1` (`scale 1 = 0`) and `n = 2` (`scale 2 < 0`), so the exact guard is
`3 ≤ n`, not `1 ≤ n`.

`L18_4Inputs`/`L18_4Ambient` now state `W_upper, C_upper, M_upper,
Econv_upper, d_upper, ell_upper, rho_inv_upper` as `∀ n, 3 ≤ n → …`.
`W_dominates` is already an eventual statement and needs no guard.  The
positive-index content is unchanged: the eventual loss bounds supply `3 ≤ n`
from `eventually_ge_atTop 3`, and the Wave 13–31 records consume
`L18_4Certificate` only through `toInputs`, so their statements are unchanged.

`RandomizedL18_4Inhabitant` now proves that `iCore` supplies all seven guarded
bounds (`iCore_W_upper` … `iCore_rho_inv_upper`) and constructs an actual
`L18_4Certificate` from exactly two remaining inputs (`iCertificate`): the
critical-line prime-bin supply `cellSupply`, and `W_dominates`.  The toy core's
constant `W = 4 log 5` provably does not dominate `scale`
(`iCore_not_W_dominates`); a paper-regime witness takes `W = log V` and does.
The old `no_L18_4Certificate` no-go is gone.


### Wave 33: repaired L18.4 and zero-index audit

The L18.4 growth fields are now guarded at the exact paper regime `3 ≤ n`
(`scale 0 = scale 1 = 0`, `scale 2 < 0`, `scale 3 > 0`). The repaired
`L18_4Certificate` is inhabited modulo exactly `L18_4CoreResidual`:
`W_dominates` and `cellSupply (PrimeBinCellSupply)`; all finite cell, mass,
large-sieve and thin data are constructed by `RandomizedL18_4Inhabitant`.
`RandomizedZeroIndexAudit` re-audits every residual structure at `n = 0`:
`PoissonQuotientInputs`, `EnergyScaleInputs`, `ZeroModeCertificate`,
`LatticeThinInputs`, `Wave15L19Inputs`, `CellData`, `SaddleConcentrationSource`,
`L20_2Inputs`, `DyadData`, `TopG12AdditiveData`, `L27_1Inputs`,
`L27StageOneFinishInputs`, `HasseBound`, `CurveBudget`, `Wave28L34Inputs`,
`L34ChebotarevSidesInputs` (no zero-index conflict), `FailureData` (guarded at
`1 ≤ n`) and `SubexpPrepassInput` are all inhabited; no further `n = 0`
structural repair is needed. The L34 witness quality caveat (vacuous zero-free
field, placeholder `liX`/`liBetaY`) is recorded.


### Wave 32: faithful L34 + Buchstab + RH-only L21

`RandomizedPaperEndpointWave32` combines Wave 31 (Buchstab + parity), Wave 30
(faithful Dedekind strip with a nontrivial-zero sequence), and Wave 27
(RH-only L21) in one `K`- and `E`-generic record. The residual list is 26
names; in particular there is no `zeroFree` and no generic `short_interval`.
The endpoint is
`serialized_assembled_balancedEnvelopeInfimum_from_wave32Inputs`.


### Wave 33: Stark and zero-free derived

`RandomizedPaperEndpointWave33` extends the Wave-32 record over
`Wave33L34Inputs`, which carries the faithful all-zeros strip, a genuine zero
sequence with `Re < 1`, and the Wave-28 arithmetic fields, while `Stark` and
the sequence-indexed `zeroFree` are **derived** rather than stored. The
endpoint remains `K`- and `E`-generic. `D = 3` and `D = 4` class-number
formulas are now unconditional (only the isolated Kronecker values
`π/(3√3)` and `π/4` remain).


- `RandomizedL30BuchstabSubInterval` strengthens the Buchstab reduction: it
  proves the exact windowed split, identifies the sub-interval statement with
  `LargePrimeSmoothWindowLower`, and shows that the missing input is a
  short-interval lower bound for smooth *cofactors* `a` in
  `((p² − η p^{3/2})/P, p²/P]`, not a prime count near `p²` (primes near `p²`
  contribute no Buchstab pair because the cutoff is `P ≤ y`). The sufficient
  pair `WindowSmoothLower` + `WindowSqrtSmoothUpper` with `c + D ≤ C` is proved
  to imply the target, and the sub-interval form is inhabited at `p = 9`.


- `RandomizedL18_4CertificateGRH` constructs the literal `L18_4Certificate`
  from `line : DirichletLZerosOnLine`: paper-regime `W = max (t_p) (scale²)`
  for `W_dominates`, the actual integer cell `(2, ⌊V⌋]`, a concrete one-cell
  modulus-3 large-sieve certificate, the actual prime-bin mass/error data, and
  explicit thin marks. `cellSupply` comes from
  `cellSupply_of_critical_line`, and the loss `thin = 1/R > 0` is genuine. The
  endpoint `serialized_assembled_balancedEnvelopeInfimum_from_grhCertificate`
  removes the `l18_4` hypothesis from the Wave-31 record. A Wave-34 agent is
  combining this with Wave 33.


### Wave 34: the L18.4 hypothesis is gone

`RandomizedPaperEndpointWave34` combines the Wave-33 record with the
unconditional GRH certificate `paperCertificate line`: the `l18_4` field is
removed and the ledger uses the constructed certificate (loss `thin = 1/R > 0`).
The endpoint is `serialized_assembled_balancedEnvelopeInfimum_from_wave34Inputs`
(K- and E-generic). The residual list drops to **25** names; `l18_4`,
`zeroFree`, `stark`, and the generic `short_interval` are all absent.


### Wave 35: the Dedekind strip derived from GRH + factorization

`RandomizedPaperEndpointWave35` removes `zeroStrip` from the L34 block: the
strip packet is derived from `line : DirichletLZerosOnLine` and the explicit
abelian factorization `ζ_K = ∏ χ L(·,χ)` plus the `β₀ ≥ 1/2` arithmetic.
The endpoint is `serialized_assembled_balancedEnvelopeInfimum_from_wave35Inputs`,
quantifying over `K`, the factorization data and `E`. The remaining L34
residuals are the factorization, the zero sequence (`zeroSeq`,
`zeroSeq_lt_one`), `cheb`, `range`, `half_le_beta0`, `beta0_le_half`.


### Wave 36: no zero sequence, 24 residuals

`RandomizedPaperEndpointWave36` refactors the L34 side to consume the all-zeros
strip packet directly, deleting `zeroSeq`, `zeroSeq_realPart`, `zeroSeq_lt_one`
(and `zeroRealPart`). `zeroStrip` is derived from the factorization and
`Stark` from the half-line arithmetic. The endpoint is
`serialized_assembled_balancedEnvelopeInfimum_from_wave36Inputs`, with **24**
residual names; `zeroFree`, `zeroStrip`, `zeroSeq`, `zeroSeq_lt_one`, `stark`
and `l18_4` are all absent.


### Wave 37: `β₀ = 1/2`

`RandomizedPaperEndpointWave37` fixes `β₀ = 1/2` (the two former half-line
fields forced it), derives `half_le_beta0`/`beta0_le_half` as theorems and
deletes both. The residual list drops to **22**; only `paperBeta0_ge_half`
remains as the arithmetic side condition for Stark.


### Wave 39: fixed `β₀`, derived range

`RandomizedPaperEndpointWave39` combines Wave 37 (`β₀ = 1/2`, both half-line
fields deleted) and Wave 38 (`range` derived from an explicit arithmetic
bundle). The endpoint is
`serialized_assembled_balancedEnvelopeInfimum_from_wave39Inputs` with **22**
residual names:
`zetaRH, localCount, hbuchstab, hparity, hurwitzClassNumber, siegelLower,
hasse, waterhouseTrace, killMass, curveBudget, factorization, cheb,
rangeArithmetic, l19, l20_2, l20_4, c1, c2, c3, c4, concrete, p1`.
The range bundle carries the seven genuinely independent arithmetic atoms
(`K_pos`, `K_le_one`, `C_ge_one`, `degree_pos`, `degree_le_discLog`,
`discLog_ge_exp_one`, `T_eq`).


### Wave 40: kill law and budget decomposed; full target green again

The shared dependency cache was fully rebuilt and
`make check-randomized-end-to-end` is green again: exit 0, 0 `sorryAx`,
**9479 jobs**.

`RandomizedL27KillBudgetFinish` replaces the `killMass` and `curveBudget`
residuals: the kill law is derived from the scalar gcd cover
(`scalarCovers_killMassLaw`) with pointKill `j ↦ gcd j M`, and the stage-one
budgets come from the explicit budget arithmetic. `RandomizedL27Hasse` shows
Mathlib has no Hasse bound, isolates `PointCountHasse`/`CurveOrderHasse`, and
proves the L27.1 conclusions follow from the weaker `HasseSupport`
(nonzero orders positive and bounded by `orderTop`), which the actual fiber
model supplies without Hasse; the weakening is strict.
`RandomizedL30Parity` proves the exact dilation identities
(`centralOddSmoothCount = halfSmoothCount − quarterSmoothCount`), shows the
global density route cannot give a fixed `θ`, and proves a genuine `θ = 1/4`
instance at `p = 13` together with `¬ CentralOddHalfParity (1/2)` there.
A Wave-41 agent is replacing the remaining `hasse` field by `HasseSupport` in
the record.


- `RandomizedL34ChebReduction` exposes that the Wave-39 `cheb` field lives over
  free `count`/`liX`/`liBeta0`: at the canonical `count = mainOf liX liBeta0`
  it is exactly `0 < C ∧ 0 < cZ` and carries no counting content. The
  `Wave39L34CanonicalInputs`/`Wave39L34EffectiveInputs` variants remove
  `count`/`cheb` and derive the residual; the genuine effective Chebotarev
  estimate on the real cumulative count remains the missing analytic input.
  The error/degree log budgets are proved independent of the canonical choice
  (counterexamples with `F = exp 1000`).


- `RandomizedL30WindowDyadic` proves the exact dyadic partition and pigeonhole,
  then gives two honest negative results: a global cardinality lower bound does
  not localize (a set of size `≈ p²/2` can lie below `p²/2`), and fixed
  multiplication preserves relative width so no dyadic block can be scaled into
  the thin top window. The residual is isolated exactly as
  `WindowEquidistribution η θ` (top-window fraction `θ/√p`), equivalent up to
  constants to the window lower bound given a sharp global upper; the available
  global lower `exp(-(1+ε)t) ≤ ρ(u)` is strictly weaker than the sharp
  normalization.


### Wave 42: the combined best record

`RandomizedPaperEndpointWave42` combines Wave 41 (`HasseSupport`), Wave 40
(kill law/budget decomposition), Wave 39 canonical Cheb (`count = mainOf`,
`cheb` derived, `cZ_pos` retained), Wave 35 factorization, Wave 37 fixed `β₀`,
Wave 38 `rangeArithmetic`, Wave 31 Buchstab+parity L30, Wave 27 RH-only L21 and
the GRH L18.4 certificate. The endpoint is
`serialized_assembled_balancedEnvelopeInfimum_from_wave42Inputs`; the residual
list is 27 names, with the L34 block losing `count`/`cheb` and gaining only
`cZ_pos` (net −1 field).


### Wave 43: L27 decomposed into its classical components

`RandomizedPaperEndpointWave43` replaces the opaque L27 names
`hurwitzClassNumber`, `siegelLower`, `waterhouseTrace` by their internal
components: `hurwitz`, `L1`, `classInput : DirichletClassNumberInput`, the
`L(1,χ)` lower data `l`, `l_one_lower`, `κ`, `θ`, `central_trace`,
`waterhouse_model`, `orderCount_dominates_raw`, `fiber`, `p_ge_four`; the
Siegel trace is derived from `classInput` + `l`, and the trace-class/deuring
data from the weighted model. The endpoint is
`serialized_assembled_balancedEnvelopeInfimum_from_wave43Inputs` with 39
explicit residual names (more names, but strictly decomposed: the three opaque
fields are gone, everything else survives).


- `RandomizedL30WindowVariance` settles the second-moment route: the
  mean-square indicator reduction is proved, but for an indicator it is
  **vacuous** — any budget `δ < θ` is impossible (the empty window attains the
  minimum `ρ²|S|`). The existing variance modules are estimates for the
  randomized coefficient field, not for `globalSmoothOrders`. The exact
  sufficient input is the count-level `WindowFrequencyClose` (equivalently
  `WindowEquidistribution`) together with `GlobalSmoothLowerSharp`; the
  available `exp(-(1+ε)t)` normalization is proved to be a factor
  `exp(-(1+ε)t)/ρ(u) → 0` below the sharp one, so it cannot substitute.


- `RandomizedL27KillData` reduces the L27 kill data: `scalarM`/`scalarCover`
  are derived by taking the factorial `⌊w n⌋!` of the smooth-bound, and
  `success_ge_killed` is exactly `FullKillMass`; `noFactorData` is decomposed
  into `noFac`, the fraction identity and `p ≤ noFac`, and `gcdFail_eq` is
  reduced to the concrete singular fraction `p/p²` (not implied by the stored
  `GCDExitBound`); `cutoff` is exactly `1 ≤ scale` under `y = exp scale`.
  The reduced six-field `Wave40KillData` builds the Wave-40 block.


### Wave 44: the kill data reduced

`RandomizedPaperEndpointWave44` replaces the six Wave-43 kill-law fields by the
reduced bundle: `scalarM`/`scalarCover` are derived from the factorial scalar,
`success_ge_killed` from `fullKill`, `noFactorData` from `noFac`/`noFac_eq`/
`bad_le_noFac`, and `gcdFail_eq` from the singular fraction. The endpoint is
`serialized_assembled_balancedEnvelopeInfimum_from_wave44Inputs`; the residual
list removes `gcdFail_eq`, `noFactorData`, `scalarM`, `success_ge_killed`,
`scalarCover` and adds the five explicit count data.


### Faithfulness caveat: canonical Cheb is weaker

The Wave-42/43/44 records use `Wave39L34CanonicalInputs`, which pins
`count = mainOf liX liBeta0` and makes `cheb` exactly `0 < C ∧ 0 < cZ`. That is
a *weaker* record, not a proof of the effective Chebotarev estimate on the real
cumulative count. The faithful endpoint remains Wave 41 (genuine `cheb`); a
Wave-45 agent is combining the Wave-44 L27 reduction with the faithful Wave-41
L34 so that the headline record again contains the genuine `cheb` field.


### Wave 45: faithful Chebotarev restored

`RandomizedPaperEndpointWave45` combines the Wave-44 L27 reduction with the
**faithful** Wave-41 L34 block (genuine `cheb`, no canonical `count`). The
endpoint is `serialized_assembled_balancedEnvelopeInfimum_from_wave45Inputs`;
the residual list is the Wave-44 list with `cZ_pos` replaced by the genuine
`cheb` (`wave45RemainingFieldNames_eq_wave44_replace`). The canonical-count
variant is no longer on the headline path.


- `RandomizedL30ParityQuarter` reduces `CentralOddHalfParity (1/4)` to the exact
  smooth-count comparison (`#smooth(C₀) ≤ 4·#odd-smooth(C₁)`, equivalently
  `2Q ≤ H` plus `D ≤ H`), and proves the natural all-smooth candidate **false**
  at `p = 19` (`C₀=[320,361]`, `H=21`, `Q=11`, odd-half `10 < 10.5`). So
  `θ = 1/4` is not universal in the all-smooth regime; the paper parity remains
  a genuine sparse-cutoff equidistribution input.


- `RandomizedL19L20FromEpoch` proves that the concrete epoch family does **not**
  determine the L19/L20.2/L20.4 analytic data: the epoch projection has
  non-trivial fibres (`epoch_does_not_determine_l19`, `_l20_2`, `_l20_4`,
  `epoch_determines_no_analytic_field`), and
  `epochAnalyticEquiv : EpochAnalytic ≃ EpochFamily × AnalyticResidual` makes
  the independence explicit. The three residual bundles are non-vacuous
  (positive Poisson/zero-mode/thin losses, positive concentration loss,
  positive L20.4 loss), but they are genuine additional data, not epoch
  consequences.


- `RandomizedL30SharpGlobalLower` proves the strongest global smooth lower the
  existing bin/Stirling construction yields:
  `(1/4) p² exp(-(1+δ) u log u) ≤ Ψ(p²,y)` for every `δ > 0`, and isolates the
  exact frontier: `GlobalSmoothLowerSharp` is the `δ = 0` endpoint,
  `globalSmoothLowerSharp_iff_delta_zero`. The construction's lower-order loss
  is `O(u log log u)`, so it needs room `δ u log u`; no constant multiple of a
  fixed-`δ` bound can be upgraded because `ρ/exp(-(1+δ)u log u) = exp(δ u log u)
  → ∞`.


- `RandomizedL30WindowSieve` identifies the top window with a literal short
  interval at height `p²` and isolates the exact missing estimate
  `ShortIntervalSmoothLower η δ`: every interval of length `≥ η p^{3/2}` in the
  top window contains at least `(1−δ)(b−a)ρ(u)` smooth integers. It proves the
  reductions to `WindowSmoothLower`, the Buchstab sub-interval and full target,
  and explains why an ordinary sieve (which counts rough integers) is the wrong
  object; it has a non-vacuous witness at `p = 9`. The estimate itself remains
  the residual.


### Wave 45-defined: the Hurwitz class number by its divisor sum

`RandomizedL27HurwitzDefined` defines `hurwitzDefined` as the standard divisor
sum over the unique fundamental presentation `D = D₀f²`, making
`HurwitzOrderDecomposition` and `NonMaximalOrderConductorFormula`
**definitional**. The six class-number fields
(`hurwitz, L1, classInput, l, l_pos, l_one_lower`) are replaced by exactly
three residuals: `fundamentalOrderRealization`, `conductorProduct`,
`siegelLower`. The endpoint is
`serialized_assembled_balancedEnvelopeInfimum_from_wave45DefinedInputs`, with 36
residual names; it is the strongest faithful endpoint.


### Tree survey: class-number gains, Siegel gap confirmed

`RandomizedL27SiegelTree` surveys the pinned `tree` analytic class-number
package. It confirms there is **no** Siegel/Brauer–Siegel/Landau–Page/effective
zero-free/explicit-Chebotarev-error theorem. Positive bridges proved:

- `siegel_of_finite_support`: pointwise positivity plus *finite* Frobenius
  support would give `SiegelLOneLower`; the support is infinite
  (`frobeniusSupport_infinite`), isolating uniformity as the missing input.
- `landauPage_iff_siegel_of_positive`: a value-level one-exception alternative
  is equivalent to the residual under positivity.
- `tree_quadratic_LOne_torsionLower`: the tree's quadratic class-number formula
  gives the quantitative `L(1,χ) ≥ 2π/(w√|D|)` (polynomial loss), proved
  insufficient for the constant target (`quadratic_sqrtModulus_insufficient`).
- The tree's Chebotarev results are leading-term Dirichlet densities without
  error terms (`density_does_not_bound_L1`), and its Landau nonvanishing is
  pointwise, not uniform (`pointwise_insufficient`).


- `RandomizedL34ChebotarevTree` connects the tree's unconditional Chebotarev
  *Dirichlet density* to the L34 interface: the density gives exactly the
  `1/2` main-term coefficient in the quadratic case, and
  `ChebotarevResidualInput` is proved equivalent to positivity plus the genuine
  cumulutive error estimate `LeadingErrorBound (1/2) …` on the arithmetic
  count. The tree has no effective/explicit Chebotarev error, so this is the
  exact remaining analytic input; density alone is proved insufficient
  (`treeChebotarev_not_imply_cheb`).


### Wave 46: maximal-order realization discharged from the tree

`RandomizedL27ClassNumberTree` discharges `FundamentalOrderRealization` using
the tree's `Quadratic.classNumber_eq_of_discr_neg` /
`dedekindZeta_eq_mul` / `LFunction_kronecker_one`:

- proves the `Algebra.IsQuadraticExtension` instance for
  `ImaginaryQuadraticField D`;
- defines `treeL1 D = (L(1, kronecker K_D)).re` and proves
  `DedekindZetaResidueIsQuadraticL treeL1` (including the Kronecker-character
  comparison across fields with the same discriminant, via Dirichlet's
  theorem);
- defines `treeClassNumber`/`treeWeight` and proves
  `FundamentalOrderRealization treeClassNumber treeWeight treeL1`, hence the
  Dirichlet class-number formula `h(D) = (w/2π)√D L(1,χ_D)` from the tree
  theorem, not assumed;
- the class-number block reduces to exactly `conductorProduct` and
  `siegelLower`; the block-level Wave-46 inputs are provided
  (`Wave46L27DefinedInputs`, `toWave45L27DefinedInputs`), and a Wave-46
  endpoint wrapper is being added so the 35-name list becomes the headline.


### Wave 46: the fundamental-order residual removed

`RandomizedPaperEndpointWave46` wraps the tree class-number discharge: the
record carries `Wave46L27DefinedInputs`, whose class-number residuals are only
`conductorProduct` and `siegelLower` (the maximal-order realization is the tree
theorem). The endpoint is
`serialized_assembled_balancedEnvelopeInfimum_from_wave46Inputs` with **35**
residual names, explicitly excluding `fundamentalOrderRealization`.


### Wave 47: the Wave-46 class-number bundle was empty

`RandomizedL27ConductorTree` proves that the tree class number is the
maximal-order `h(D₀)`, invariant under `D ↦ D f²`, so the conductor product as
stated in Wave 46 is **false** at order discriminants:
`treeConductorProduct_eq_inv`, `treeConductorProductGeometric_false`,
`treeConductorProductResidual_false`, `not_treeResiduals`. Hence the Wave-46
record is vacuous (formally true, empty hypothesis). The fix is Wave 47: an
honest order class number with the genuine non-maximal Euler product
`OrderConductorEulerProduct` as the conductor residual. The class-number block
is again exactly `conductorProduct` + `siegelLower`, now as true statements,
and the endpoint is
`RandomizedL27ConductorTree.serialized_assembled_balancedEnvelopeInfimum_from_wave47Inputs`
(35 residual names).


- `RandomizedL34RangeChosen` chooses the paper parameters `K=1`, `C=1`,
  `T = exp((log|Δ|)²)` and proves
  `l34RangeArithmetic_iff_chosenRange`: the seven-atom range bundle becomes
  exactly `degree_pos`, `degree_le_discLog`, `discLog_ge_exp_one`. These three
  are proved independent of the remaining block (division by zero makes the
  other degree-dependent fields non-implicative; `paperBeta0_ge_half` is
  vacuous at `discLog = 0`). A Wave-49 agent is applying this to the honest
  Wave-47 record.


### Wave 49: chosen range on the honest class-number record

`RandomizedPaperEndpointWave49` applies the chosen-parameter range reduction to
the honest Wave-47 record (not the vacuous Wave-46): `K=1`, `C=1`,
`T=exp((log|Δ|)²)`, and `rangeArithmetic` is replaced by the three explicit
facts `degree_pos`, `degree_le_discLog`, `discLog_ge_exp_one`. The endpoint is
`serialized_assembled_balancedEnvelopeInfimum_from_wave49Inputs` with **37**
residual names; the ledger is unchanged (`loss_le` is `rfl`), and the L27 side
keeps the genuine order-conductor block.


### CRITICAL: the L34 zero-free chain uses the wrong zeta object

`RandomizedL34FactorizationQuadratic` proves `DedekindZetaFactorsIntoDirichletOffPole`
is **false for every number field**: Mathlib's `NumberField.dedekindZeta` is an
`LSeries`, hence `0` whenever the defining series is not absolutely summable
(e.g. at `s = 0`, and throughout the critical strip), while the Dirichlet
product is nonzero there. Consequently:

- every record containing `factorization` (Wave 35 onward) is **vacuous**;
- `DedekindZetaStripInput`/`DedekindZetaHalfPlane` stated on `dedekindZeta` are
  also degenerate/false in the strip;
- the faithful object is the tree's `continuedDedekindZeta`, for which the
  quadratic factorization `ζ_K = ζ·L(κ)` is available.

The current headline (Wave 49) must therefore be regarded as conditional
scaffolding, not a meaningful endpoint, until the L34 block is rebuilt on
`continuedDedekindZeta` or the unused zero-free/factorization fields are
removed. Two agents are doing exactly that (drop-unused-fields Wave 50, and
continued-zeta rebuild Wave 51).


- `RandomizedL30WindowConstruct` formalizes the explicit square construction
  `q²` in the top window: the count is *exactly* the number of smooth roots in
  `(√(p²−p^{3/2}/2), p]`, at most `p^{1/2}/2+1`. It proves the target is
  eventually at least `p^{11/8}` (`u log u ≤ t_p/(1+ε) < (log p)/8`), so no
  construction with `≤ p^{5/4}` elements can supply a positive multiple of it
  (`not_target_of_card_le_five_quarters`). Thus the square and two-factor
  candidate families are provably too small; the gap to the true
  `p^{3/2}ρ(u)` is `p^{1/4−o(1)}`. This rules out the natural explicit
  constructions, leaving only the genuine short-interval density theorem.


### Wave 50: faithful L34 restored by removing dead zero-free fields

`RandomizedL34NoZeroFree` audits the L34 chain and proves the
zero-free/strip/Stark/factorization fields are **dead**: the loss is literally
`excessLoss actualMiss …`, `inert_lower` uses only `cheb.lower`, and
`zeroFree`/`zeroStrip`/`stark.gap`/`factorization` are stored but never
consumed. It defines `Wave50L34Inputs` without them, proves the L34 loss is
exactly `actualMiss`, and builds `PaperResidualFor50 → FullyDischargedInputs`
**directly** (not through any vacuous parent). The endpoint is
`serialized_assembled_balancedEnvelopeInfimum_from_wave50Inputs`, with 36
residual names and no `factorization`, `zeroFree`, `zeroStrip`, or `stark`.
This removes the false raw-factorization defect from the headline path.

`RandomizedL34ChebError` additionally proves the tree's bounded prime sum is
qualitative and cannot yield a polylog or Lagarias–Odlyzko error; the exact
effective input is `EffectiveCharacterSumBound`. `RandomizedL27OrderConductor`
constructs the conductor order `ℤ+f𝓞_K`, defines its Picard number, and reduces
the order-conductor formula to the order-zeta analytic class-number formula.


- `RandomizedL34Continued` provides the faithful alternative L34 rebuild on
  `GroundTheory.Global.continuedDedekindZeta`: the honest off-pole
  factorization, the continued strip/half-plane inputs, the quadratic
  factorization from the tree, and a GRH reduction giving the continued strip
  for quadratic `K`. Its Wave-51 block replaces the false raw `factorization`
  by `continuedFactorization` and reproduces the L34 loss/side lemmas
  (`loss = actualMiss`). The endpoint
  `serialized_assembled_balancedEnvelopeInfimum_from_wave51Inputs` is proved.
  Wave 50 remains the headline because it removes the (dead) zero-free fields
  entirely, while Wave 51 documents the faithful continued-zeta reconstruction.


- `RandomizedL34ChebDead` audits the Chebotarev field: `cheb` is **live** — its
  lower half feeds `inertLower → probeMiss_le_ledger → loss_le_ledger →
  ratedLeaf → endpoint`. Removing it would force a fresh inert-lower field, so
  it stays. What is dead is only the upper half of the two-sided residual;
  the field can be weakened to `ChebotarevLowerInput` (same field count,
  strictly weaker content). The audit records the full dependency chain and
  the exact minimal replacement.


### Wave 52: the L30 counting fields are dead

`RandomizedL30DeadFields` traces the L30 path and proves only `FailureData` is
live: `toSubexpLeaf` is `failure.toSubexpLeaf`, the ledger uses
`l30.toWave26L30Inputs.toSubexpLeaf`, and the endpoint uses nothing else. The
counts (`hbuchstab`, `hparity`, `short_interval`, growth/band constants) and
the Cantor data are never read. Wave 52 keeps exactly `failure`, drops the rest,
proves the loss/ledger are definitionally unchanged, and builds
`PaperResidualFor52 → FullyDischargedInputs` directly. The endpoint
`serialized_assembled_balancedEnvelopeInfimum_from_wave52Inputs` has **34**
residual names, with `hbuchstab` and `hparity` gone.


- `RandomizedL27HurwitzDead` audits the L27 fields: `fiber` and `p_ge_four`
  are **dead** (only feed `hasseWindowCurveTotal`, whose value is already the
  parent `curve_total_le`); Wave 54 removes them, leaving 15 L27 fields. It
  also proves the stronger fact that `L27_1SupportInputs` already stores the
  caps (`deuring_count`, `curve_total_le`, `stage_one`, `curve_budget`,
  `logFactor_subexp`), so the fine-grained block is redundant for the loss
  caps (`loss_caps_of_parent`, `ratedLeafOfParent`). A Wave-55 agent is
  combining Waves 52 and 54 into a 32-field endpoint.


### Wave 55: all audited dead fields removed

`RandomizedPaperEndpointWave55` combines Wave 52 (L30 block is only
`failure`) and Wave 54 (L27 block without `fiber`/`p_ge_four`). The endpoint is
`serialized_assembled_balancedEnvelopeInfimum_from_wave55Inputs` with **32**
residual names, with no `hbuchstab`, `hparity`, `short_interval`, `fiber`,
`p_ge_four`, `factorization`, `zeroFree`, `zeroStrip`, or `stark`. The ledger
agrees pointwise with the Wave-52/54 ledgers; the L27 loss stays genuine.


- `RandomizedL34ZeroFreeError` inspects the tree's Landau zero-free
  development: the criterion consumes an unproved `RpowWindowHyp` and gives
  only fixed-width zero-freeness for a fixed finite character family. The exact
  obstruction is proved: a fixed half-plane `θ` implies the classical region
  with constant `c` iff `θ ≤ 1 - c/log 2`
  (`fixedHalfPlane_implies_classicalRegion_iff`), so no single `θ<1` gives a
  uniform positive constant; an empty family satisfies the rpow hypothesis for
  every `θ`. The smallest missing input is isolated as
  `UniformExplicitZeroFreeRegion`, and `L34AnalyticInput` pairs it with the
  separate Perron/partial-summation cumulative bound; neither alone implies
  `EffectiveCharacterSumBound` for an arbitrary sequence.


- `RandomizedL27OrderZeta` proves the restricted order Euler product
  `ζ_{O_f}(s) = ζ_K(s)·∏_{p|f}(1−χ(p)p^{-s})` for `Re s > 1` using the tree
  factorization (the local cancellation at `p|f` is exact), including the
  Kronecker character's quadrature/reality. It proves
  `OrderConductorEulerProduct ↔ OrderZetaResidueInput`, where the latter is the
  residue/continuation of the constructed order zeta at `s = 1` — the exact
  remaining analytic class-number input for orders.
- `RandomizedL19L20Dead` traces the L19/L20 certificates: the ledger only reads
  the five leaf losses; the endpoint additionally reads the leaf `paper` bounds.
  The certificate internals are proof support. Wave 56 replaces the bundles by
  the live leaves (34 names), but this is a *weakening* (free leaf losses rather
  than computed certificate losses), so Wave 55 remains the headline.


- `RandomizedL27OrderResidue` reduces `OrderZetaResidueInput` to the purely
  algebraic `OrderPicConductorRelation`
  `#Pic(O_f)·w(O_K) = #Pic(O_K)·w(O_f)·f·∏(1−χ(p)/p)`, using the order Picard
  group, unit torsion, the `f=1` tree class-number formula, and the Picard
  exact sequence. The analytic residue is now a group-theoretic order/Picard
  cardinality statement (with the converse and equivalence proved).


- `RandomizedL34AbelianCheb` proves the L34 Chebotarev residual **under GRH for
  the concrete quadratic conductor-3 case**: it identifies the tree's
  Hecke/Dirichlet L-functions (`hecke_LFunction_eq_dirichlet`), shows continued
  zeros lie on `Re=1/2` under `DirichletLZerosOnLine`, proves the cumulative
  progression residual bound
  `K(1+log(3qB))²√x`, absorbs it into the Lagarias–Odlyzko envelope with an
  explicit constant, and derives `EffectiveCharacterSumBound` (`cZ=1/2`) and
  `LeadingErrorBound (1/2)` for the actual arithmetic count with main term
  `(1/2)π(x)`. The general abelian ray-class-group bridge remains documented;
  the quadratic `q=3` `δ=1/2` instance used by L34 is fully proved from GRH.
  A Wave-57 agent is specialising the record to derive `cheb` from this.


### Wave 57: `cheb` and the range facts derived in the conductor-3 endpoint

`RandomizedPaperEndpointWave57` specialises the L34 block to the concrete
quadratic conductor-3 case: `degree = 2`, `discLog = 3`, `T = chosenT 3`,
`count = quadraticProgressionCount wave57Cutoff`, main term `(1/2)π(x)`. It
derives `cheb` (via the proved GRH quadratic residual and the
Lagarias–Odlyzko monotonicity in the degree), derives the three range facts
(`exp 1 < 3` etc.), and rebuilds the one-sided Chebotarev/probe chain at the
extracted error constant. The endpoint is
`serialized_assembled_balancedEnvelopeInfimum_from_wave57Inputs` with **28**
residual names: `cheb`, `degree_pos`, `degree_le_discLog`,
`discLog_ge_exp_one` are gone.


- `RandomizedL27OrderPic` proves the honest exact-sequence cardinal decomposition
  `#Pic(O_f) = #Pic(𝓞_K) · #(relative Picard)` (when the restriction is onto)
  and reduces `OrderPicConductorRelation` to two inputs:
  `OrderPicRestrictionSurjective` (onto) and
  `OrderRelativePicIndexFormula`
  `#Pic(𝓞_K/O_f) · [𝓞_K^×:O_f^×] = f·∏(1−χ(p)/p)`. It also proves the
  imaginary-quadratic unit facts (`[O_K^×:O_f^×]·w(O_f)=w(O_K)`, all units
  torsion) and corrects the naive unit-index exact sequence (the kernel is the
  relative Picard group; a counterexample at ℚ(i), f=2 is noted). A Wave-58
  agent is replacing the Wave-57 `conductorProduct` by these two inputs.


### Wave 58: conductor residual decomposed into OrderPic inputs

`RandomizedPaperEndpointWave58` replaces the opaque `conductorProduct` by
`orderPicSurjective` and `orderRelativePicIndex` (plus the tree class-number
identifications), derives the OrderPic conductor relation, the Euler product,
the class/weight positivity and the `ConductorProductResidual`, and rebuilds the
L27 block. The endpoint is
`serialized_assembled_balancedEnvelopeInfimum_from_wave58Inputs` with **29**
residual names; `conductorProduct` is absent, while `cheb` and the range facts
remain derived. Wave 57 (28 names) and Wave 58 differ by this decomposition.


- `RandomizedL27Page` extracts the tree's Landau dichotomy/nearest-exception
  statements and proves they are **purely zero-location**: the dichotomy gives
  either a zero-free ball with a nearby zero or a single isolated real zero,
  with an existential radius and no conductor uniformity and no connection to
  any `L`-value. It proves `zeroLocationShape_not_landauPage`,
  `dichotomyZeroSet_no_uniform_value`, `no_uniform_value_of_scaleInvariant`, and
  `zeroFreeAboveLocal_no_uniform_value`, so no zero-location property of this
  shape yields a uniform value bound. The exact missing bridge is isolated as
  `PageZeroToValueTransfer` (a uniform strip-to-value transfer), and
  `landauPageAlternative_of_zeroTransfer` / `siegelLOneLower_of_zeroTransfer` /
  `noExceptionalLOneSequence_of_zeroTransfer` show it would discharge the Siegel
  target. No Page repulsion is present in the tree.


## Check of paper-t3 (29 November 2026)

`research/paper-t3-check.md` checks the current
`rigorous-factoring/paper-t3/paper.pdf` (release 2.0.3, headline
`L_N[1/3, 1.9431417]`). Arithmetic checks of the r41--r44 ledger pass.
The paper is a *different* conditional result and says its Lean artifact is
only an r09 ledger plus an interface with eleven hypotheses, "not yet a formal
proof of the running time". It is not the `1.9839824...` theorem of this
branch.

The comparison exposed two faithfulness defects here:

1. `SiegelLowerResidual` demands a fixed positive constant
   `l <= L(1, chi_D)` on every Frobenius discriminant. The paper only uses
   `L(1, chi) >> 1/log log |D|` under GRH. `RandomizedL27SiegelElementary`
   proves the residual is exactly equivalent to
   `c sqrt(D) <= h(D)/w(D)`, so the uniform constant is strictly stronger than
   the paper's input and is not implied by GRH.
2. `RandomizedC4Satisfiable` proves the canonical repaired root-search epoch
   has `mean pubWork = phi(n)`, refutes `C4Inputs canonicalEpoch C` for every
   `C` (and `HardEpochAsymptoticBound`), and shows C4 is satisfiable only by
   renormalizing the charged work by `phi(n)`, which decouples work from the
   computation. `C4Inputs.work_le` is live, so the Wave-58 endpoint is
   satisfiable only in the formal sense, not for the honest epoch.


- `RandomizedL30FailureDerived` constructs a concrete `FailureData`
  unconditionally from the L30 split-bound data (`k = 1200`, `pTrial = 1/1024`,
  explicit curve cap, H.3 failure sequence `(1-pTrial)^R/2`), and builds a
  Wave-66 record with `l30` derived. It also proves `failure_underdetermined`:
  for every admissible `FailureData` the halved sequence is again admissible,
  so the record cannot distinguish the paper's actual FAIL probability from an
  arbitrary positive sequence below it. The exact missing identification is
  `IsFailProbability` / `FaithfulFailureData`; Wave 66 removes the formal slot,
  not the faithfulness gap.


### Siegel: the paper's log-log input is insufficient for the current L27

`RandomizedL27SiegelLogLog` formalizes the paper's input

`SiegelLogLogLower L1 := exists c > 0, forall D, c / log log(|D|+3) <= L1 D`

and proves:

- the uniform-constant residual implies it, strictly
  (`logLogDecayModel` satisfies log-log but has no positive uniform bound);
- every `L27HurwitzAssemblyInputs` (and every Wave-46 block) forces
  `L1 D >= kappa / (classNumberFormulaConstant * sqrt theta) > 0` on all
  Frobenius discriminants (`assembly_forces_siegelLOneLowerAt`);
- replacing the constant `l` by a sequence `l D` does not help: the fixed
  Hasse-scale constant `kappa` forces `kappa/(c0 sqrt theta) <= l D`
  (`pointwise_budget_forces_uniform_sequence`), and the trace-level log-log
  budget `kappa <= c0 (c/loglog) sqrt theta` is unsatisfiable for `kappa > 0`
  (`logLog_trace_budget_unsatisfiable`).

**Ledger impact.** The L27 loss value is `J.loss = log2(cofactor) * splitFail`,
which does not mention `κ`; `κ` enters only the cap proof (`DeuringSmoothOrderCount`,
`CurveBudget`, `HurwitzClassLower`) that bounds `splitFail`. Absorbing the
`1/log log` loss into `κ_eff n = κ(1 + log log(p n + 3))` therefore changes the
cap to `exp((C + o(1)) scale)` with `log log = o(scale)`, not the loss value.
The endpoint already concludes `mean ≤ exp((balancedEnvelopeInfimum + ε) scale)`
for every `ε > 0`, so the headline constant does not need recomputation; only
the `ε`-form of the L27 leaf cap changes.

Hence `paper_logLog_input_insufficient_for_l27`: a faithful restatement would
have to move the `1/log log` loss into the Deuring constant `kappa` itself,
which changes the L27 loss/ledger. The current residual is not the paper's
input, and the paper's input does not discharge it.

## What is not proved

1. **The concrete epoch's analytic content.** Waves 2-5 supply the
   construction-level S0–S9 epoch (`ConcreteEpochData`), a full concrete
   `ConcreteC3Hypotheses` instance (`bigConcreteC3`), concrete S0–S9 stage costs,
   and the C5 `HitMassInputs`/`C5FullInputs` decomposition. Wave 9 supplies the
   real reduced-form `DirectFormSpec`, and wave 10 reduces its C3 budget to the
   explicit `RealC3BudgetInputs`. That budget is **discharged on the rough
   branch** by wave 11 (`eventually_concreteC3RealInputs_of_rough`), which is
   exactly the branch the randomized endpoint uses. The literal budget is false
   for large `N` divisible by 3 under the crude missing-root bound, but those
   inputs go through the small-prime prepass.
2. **The analytic leaves.** L18.4 and L19.4–L19.6 are decomposed into
   explicit certificates and recomposed (`L18_4Full`, `L19Full`,
   `RandomizedL18_4CellFinish`, `RandomizedL18_4ThinFinish`,
   `RandomizedL18_4SieveFinish`); L19.4/L19.6 have concrete finite witnesses
   (`RandomizedL19PoissonEnergy`, `RandomizedL19ZeroModeConcrete`,
   `RandomizedL19ThinWiring`). L20.2 is non-vacuous with a fully explicit
   `SaddleConcentrationSource`, and its CRT/character budget is reduced to the
   prime-bin width (`RandomizedL20_2CRTBudget`). L20.4 is reduced to the
   additive G.12 comparison. L21.2 has an explicit tent/Fourier witness, the
   reference Perron bound is unconditional, and the off-pole zeta strip bound is
   proved under RH. L27 is reduced to the class-number formula, an `L(1,χ)`
   lower bound, Hasse, and the weighted Deuring/Waterhouse model. L30 now has
   the paper-scale bin count and eventual global lower from
   `DirichletLZerosOnLine` (`RandomizedL30SmoothDensity`) and an explicit
   non-vacuous count witness. L34 is reduced to the classical Dedekind region,
   the zero-height bound, Stark, and Chebotarev. L4 is proved with the paper bit
   budget. The remaining genuinely analytic inputs are therefore the classical
   `L(1,χ)` lower bound, the zeta line lower bound/vertical tail, the
   short-interval smooth count at the paper cutoff, the Dedekind zero-free
   region, Stark, Chebotarev, and the subexponential prepass.
3. **P1.** Trial division to `roughThreshold n = exp((log n)^{2/3})` has the
   correct splitting behaviour but cost `exp((log n)^{2/3})`, not
   `exp(o(scale n))`; `RandomizedP1Prepass` proves this gap explicitly and
   isolates `SubexpPrepassInput`, which is inhabited with a genuine positive
   miss and cost. This is the same gap as the blueprint's genus-two/ECM prepass.
4. **The residual lower bound.** `OracleRootExtractionLowerBound` is stated but
   not proved and not shown inhabited. It is the honest missing assumption
   behind a non-vacuous costed endpoint.
5. **The full manuscript bound.** Consequently, the numerical
   `L_N[1/3, 1.9839824…]` claim is not a theorem of this branch. What is a
   theorem is the reduction from the named ledger to the serialized driver, the
   wave-2/7/9 endpoints, the wave-13/14/15/16/17 endpoints, and the strongest
   current one,
   `serialized_assembled_balancedEnvelopeInfimum_from_wave17Inputs`, whose
   remaining inputs are the analytic inputs listed in item 2 plus C1–C4, the
   L18.4/L19/C5 certificates and the concrete adapters. The real C3 budget is
   certified on the rough branch, and `RandomizedConcreteC3Prepass` gives an
   all-`N` prepass-filtered budget; the literal all-`N` statement remains false
   under the crude missing-root bound.

## Reading order

1. `research/randomized-epoch-blueprint.md` — original dependency tree and gap
   estimates.
2. `research/randomized-gap-audit.md` — independent audit of the five serious
   gaps, with exact Lean anchors.
3. `Cogentic/RandomizedEpochVacuity.lean` — the counterexample.
4. `Cogentic/RandomizedCostedEpoch.lean` — the soundness repair and its residual
   lower bound.
5. `Cogentic/RandomizedEpochAnalyticInputs.lean` — the explicit ledger.
6. `Cogentic/RandomizedEndToEnd.lean` — the conditional end-to-end theorem.
7. `Cogentic/RandomizedConcreteEpoch.lean` — the concrete S0–S9 epoch.
8. `Cogentic/RandomizedConcreteEpochChecks.lean` — C1/C2 for the concrete epoch.
9. `Cogentic/RandomizedConcreteEpochCost.lean` — C3/C4 bridge.
10. `Cogentic/RandomizedPaperLeafStatements.lean` — the twelve paper leaves.
11. `Cogentic/RandomizedPaperEndpoint.lean` — the paper-assumption endpoint.
12. `Cogentic/RandomizedL18_4.lean` — the L18.4 decomposition and the
    `SubexpLeaf` numeric chain.
13. `Cogentic/RandomizedL18_4{CellCount,Numerator,Thin,LargeSieve}.lean` — the
    four L18.4 sub-lemma reductions.
14. `Cogentic/RandomizedConcreteHitMass{,Count}.lean` — the C5 `hitMass`
    decomposition and the C5.a–c counting reduction.
15. `Cogentic/RandomizedConcreteTV.lean` and
    `Cogentic/RandomizedConcreteStageCost*.lean` — the full concrete C3 instance
    and the concrete S0-S9 cost bounds.
16. `Cogentic/RandomizedL18_4Full.lean` — the recomposed L18.4 certificate.
17. `Cogentic/RandomizedL19Full.lean` — the recomposed L19.4-L19.6 certificate.
18. `Cogentic/RandomizedC5Full.lean` — the recomposed C5.a-e hit-mass
    certificate.
19. `Cogentic/RandomizedPaperEndpointDischarged.lean` — the discharged endpoint
    with no opaque L18.4/L19/`hitMass` fields.
