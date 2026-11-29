import Cogentic.RandomizedPaperEndpointWave58
import Cogentic.RandomizedP1Prepass
import Cogentic.RandomizedZeroIndexAudit

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# Wave 67: can the P1 prepass be *derived* from the P1 construction?

The Wave-58 record `PaperResidualFor58` still stores

```
p1 : SubexpPrepassInput
```

and the ledger reads it through `wave14P1Leaf p1`, while the endpoint reads
`p1.toP1Leaf`.  This file audits whether that field can be produced by the P1
construction already present in the tree.

## Verdict

`SubexpPrepassInput` has six fields:

```
miss miss_nonneg success cost cost_nonneg cost_subexp
```

In `Cogentic/RandomizedP1Prepass` the two analytic fields are **not** theorems
about a concrete prepass:

* `success : PrepassSuccess miss` is a field of the structure.  For the
  genus-two route it is derivable from an H.3 `FailureData`
  (`genusTwoPrepassSuccess`), and the H.3 failure law is already stored in the
  Wave-58 record as `l30.failure : FailureData`.  This half is therefore
  derived, not assumed, at the record.
* `cost_subexp : SubexpCostRate cost` is a field.  It *is* derivable from an
  `exp (o (H))` envelope (`subexpCostRateOfEnvelope`), but no envelope for the
  genus-two H.5 total cost is proved for the actual prepass: in `L30Inputs` it
  is the input field `cost_sublinear`, and `genusTwoCostEnvelope` merely
  projects that field.  Likewise the ECM route (`ecmSubexpPrepassInput`) takes
  an explicit `SubexpCostEnvelope cost` argument, and `RandomizedL27_1`
  contains no ECM cost analysis at all.
* The trial-division route is not a missing proof but a *refutation*: the
  counted prepass `trialDivisionCost` at `roughThreshold` is at least
  `roughThreshold`, every `exp (ε_n * scale n)` budget with `ε_n → 0` is
  eventually below it, and `trialDivision_no_subexpPrepass` proves that no
  `SubexpPrepassInput` can carry that cost.

So the structure is *logically* inhabited (`RandomizedZeroIndexAudit.p1Witness`
uses the unrelated miss `exp (-(scale n)^2)` and the constant cost `1`), but
there is no inhabitant derived from the actual prepass.  The synthetic witness
carries no algorithm and no work link, so it does not discharge P1.

The smallest missing statement relative to the Wave-58 record is therefore:

> **the H.5 total cost of the genus-two P1 prepass has an `exp (o (H))`
> envelope**, i.e. a cost function `cost` with `SubexpCostEnvelope cost`.

We package exactly that as `P1CostResidual` and prove, using only the existing
P1 lemmas, that it gives a genuine `SubexpPrepassInput` whose success is the
stored H.3 failure probability.

## The Wave-67 record

`PaperResidualFor67` is `PaperResidualFor58` with the field

```
p1 : SubexpPrepassInput
```

replaced by the smaller residual

```
p1Cost        : ℕ → ℝ
p1Cost_subexp : SubexpCostEnvelope p1Cost
```

and `p1` *derived* as `genusTwoPrepassInputOf l30 ⟨p1Cost, p1Cost_subexp⟩`.
We prove

* `PaperResidualFor67.p1_loss_eq_l30`: the P1 ledger loss is the H.3 failure
  loss already carried by `l30`;
* `wave14P1Leaf_toWave58`: the ledger slot `wave14P1Leaf` is unchanged under
  the transport `toWave58`;
* `toFullyDischargedInputs` and its `p1` projection;
* `serialized_assembled_balancedEnvelopeInfimum_from_wave67Inputs`;
* the exact residual list `wave67RemainingFieldNames`.

The companion wave 66 (`Cogentic.RandomizedL30FailureDerived`) removes the
`l30` field by inserting an explicit `FailureData`; the same reduction here
specialises to that block, since `genusTwoPrepassInputOf` accepts any
`Wave52L30Inputs`.

**Caveat.**  Formally, `P1CostResidual` is inhabited by `cost = 1`, exactly as
`SubexpPrepassInput` is inhabited by `p1Witness`.  The mathematical content of
the residual is the identification of `p1Cost` with the H.5 total cost of the
genus-two prepass.  That identification is not a field of either structure, so
the Wave-67 record removes the formal `p1` slot but does not prove the paper's
H.5 cost for the actual algorithm.  The genuine analytic obligation remains
`SubexpCostEnvelope (actual total cost)`, and no such theorem for the actual
prepass exists in the tree.

No `sorry`, `admit`, `axiom`, `native_decide` or zero-loss is used.
-/

noncomputable section

namespace Cogentic.RandomizedP1Derived

open Filter Real
open scoped BigOperators ENNReal Classical
open Cogentic.Randomized
open Cogentic.RandomizedConcreteEpoch
open Cogentic.RandomizedCostedFactorLaw
open Cogentic.RandomizedEpochAnalyticInputs
open Cogentic.RandomizedEpochAssembly
open Cogentic.RandomizedFactorSerialization
open Cogentic.RandomizedL18_4
open Cogentic.RandomizedL19Full
open Cogentic.RandomizedL20_2ConcentrationLeaf
open Cogentic.RandomizedL20_4LeafAssembly
open Cogentic.RandomizedL21_2
open Cogentic.RandomizedL27_1
open Cogentic.RandomizedL27_1Sub
open Cogentic.RandomizedL30
open Cogentic.RandomizedL30Sub
open Cogentic.RandomizedL30DeadFields
open Cogentic.RandomizedOneThirdAsymptotic
open Cogentic.RandomizedP1
open Cogentic.RandomizedP1Sub
open Cogentic.RandomizedP1Analytic
open Cogentic.RandomizedP1Prepass
open Cogentic.RandomizedPaperEndpoint
open Cogentic.RandomizedPaperEndpointDischarged
open Cogentic.RandomizedPaperEndpointFullyDischarged
open Cogentic.RandomizedPaperEndpointWave13
open Cogentic.RandomizedPaperEndpointWave14
open Cogentic.RandomizedPaperEndpointWave15
open Cogentic.RandomizedPaperEndpointWave27
open Cogentic.RandomizedPaperEndpointWave55
open Cogentic.RandomizedPaperEndpointWave57
open Cogentic.RandomizedPaperEndpointWave58
open Cogentic.RandomizedPaperLeafStatements
open Cogentic.RandomizedPreprocessing
open Cogentic.RandomizedSerializedDriver
open Cogentic.RandomizedUniversalSchedule
open Cogentic.RandomizedZeroIndexAudit

universe u v

/-! ## 1. Audit of the P1 interface

The two analytic fields of `SubexpPrepassInput` are `success` and
`cost_subexp`.  The lemmas below record what is actually proved about them. -/

/-- The exact field list of `SubexpPrepassInput`.  `success` and
`cost_subexp` are fields, not theorems. -/
def subexpPrepassInputFieldNames : List String :=
  ["miss", "miss_nonneg", "success", "cost", "cost_nonneg", "cost_subexp"]

theorem subexpPrepassInputFieldNames_length :
    subexpPrepassInputFieldNames.length = 6 := rfl

/-- `success` is a field of the interface. -/
theorem success_is_field (I : SubexpPrepassInput) : PrepassSuccess I.miss :=
  I.success

/-- `cost_subexp` is a field of the interface.  This is data (a structure), not
a proposition, so it is a `def`. -/
def costSubexp_is_field (I : SubexpPrepassInput) :
    SubexpCostRate I.cost :=
  I.cost_subexp

/-- **The success half is derivable from H.3.**  For any `FailureData`, the
genus-two failure probability is a `PrepassSuccess`.  The Wave-58 record
already stores such data as `l30.failure`. -/
theorem success_of_failureData (F : FailureData) : PrepassSuccess F.loss :=
  genusTwoPrepassSuccess F

/-- **The cost-rate half is derivable from an envelope.**  The missing object
is the envelope, not the little-o rate extracted from it.  This is data, so it
is a `def`. -/
def costRate_of_envelope {cost : ℕ → ℝ} (h : SubexpCostEnvelope cost) :
    SubexpCostRate cost :=
  subexpCostRateOfEnvelope h

/-- The genus-two constructor consumes an entire `L30Inputs`; its `cost_subexp`
comes from the input field `cost_sublinear`, not from a theorem. -/
theorem genusTwo_constructor_cost (I : L30Inputs) :
    (genusTwoSubexpPrepassInput I).cost = I.totalCost :=
  genusTwoSubexpPrepassInput_cost I

theorem genusTwo_constructor_success (I : L30Inputs) :
    PrepassSuccess (genusTwoSubexpPrepassInput I).miss :=
  (genusTwoSubexpPrepassInput I).success

/-- The ECM constructor also takes its success and its cost envelope as
explicit arguments. -/
theorem ecm_constructor_inputs (I : L27_1Inputs)
    (hsuccess : PrepassSuccess I.loss) (cost : ℕ → ℝ)
    (hcost : SubexpCostEnvelope cost) :
    (ecmSubexpPrepassInput I hsuccess cost hcost).cost = cost ∧
      PrepassSuccess (ecmSubexpPrepassInput I hsuccess cost hcost).miss :=
  ⟨rfl, (ecmSubexpPrepassInput I hsuccess cost hcost).success⟩

/-- **The trial-division route is refuted, not merely unproved.** -/
theorem trial_route_obstructed :
    (¬ Nonempty (SubexpCostRate trialDivisionCost)) ∧
      (¬ ∃ I : SubexpPrepassInput, I.cost = trialDivisionCost) :=
  ⟨trialDivision_no_subexpRate, trialDivision_no_subexpPrepass⟩

/-- The interface is inhabited synthetically: the existing zero-index audit
witness has an unrelated miss probability and the constant cost `1`.  This is
not a discharge of P1, because it carries no prepass and no work link. -/
theorem nonempty_subexpPrepassInput_synthetic : Nonempty SubexpPrepassInput :=
  Cogentic.RandomizedZeroIndexAudit.nonempty_subexpPrepassInput

/-- The synthetic witness really is the constant-cost one. -/
theorem p1Witness_cost_eq_one (n : ℕ) :
    Cogentic.RandomizedZeroIndexAudit.p1Witness.cost n = 1 := rfl

/-! ## 2. The smallest missing statement and its reduction -/

/-- **The smallest missing P1 statement.**  It is the H.5 `exp (o (H))` total
cost of the genus-two prepass, with no success component: success is derived
from the H.3 `FailureData` already carried by the L30 block. -/
structure P1CostResidual where
  /-- The actual total cost of the genus-two prepass. -/
  cost : ℕ → ℝ
  /-- **The missing analytic statement**: the cost is `exp (o (H))`. -/
  cost_subexp : SubexpCostEnvelope cost

/-- **The reduction from the existing P1 lemmas.**  The H.3 failure data in the
Wave-58 L30 block supplies `PrepassSuccess`, and the residual cost envelope
supplies the `SubexpCostRate`.  No loss or cost is set to zero. -/
def genusTwoPrepassInputOf (l30 : Wave52L30Inputs) (R : P1CostResidual) :
    SubexpPrepassInput where
  miss := l30.failure.loss
  miss_nonneg := l30.failure.loss_nonneg
  success := genusTwoPrepassSuccess l30.failure
  cost := R.cost
  cost_nonneg := R.cost_subexp.1
  cost_subexp := subexpCostRateOfEnvelope R.cost_subexp

/-- The derived P1 miss probability is exactly the H.3 failure probability. -/
theorem genusTwoPrepassInputOf_miss (l30 : Wave52L30Inputs) (R : P1CostResidual)
    (n : ℕ) :
    (genusTwoPrepassInputOf l30 R).miss n = l30.failure.loss n := rfl

/-- **No zero-loss.**  The derived P1 miss probability is strictly positive,
because the H.3 failure probability is. -/
theorem genusTwoPrepassInputOf_miss_pos (l30 : Wave52L30Inputs)
    (R : P1CostResidual) (n : ℕ) :
    0 < (genusTwoPrepassInputOf l30 R).miss n :=
  l30.failure.failure_pos n

/-- The derived P1 cost is exactly the residual cost. -/
theorem genusTwoPrepassInputOf_cost (l30 : Wave52L30Inputs) (R : P1CostResidual) :
    (genusTwoPrepassInputOf l30 R).cost = R.cost := rfl

/-- The derived P1 success is the H.3 success statement. -/
theorem genusTwoPrepassInputOf_success (l30 : Wave52L30Inputs)
    (R : P1CostResidual) :
    (genusTwoPrepassInputOf l30 R).success = genusTwoPrepassSuccess l30.failure :=
  rfl

/-- The derived P1 loss is the L30 ledger loss. -/
theorem genusTwoPrepassInputOf_loss_eq_l30 (l30 : Wave52L30Inputs)
    (R : P1CostResidual) (n : ℕ) :
    (genusTwoPrepassInputOf l30 R).toP1Leaf.loss n =
      l30.toSubexpLeaf.loss n := rfl

/-- The derived input discharges the C5 P1 slot. -/
theorem genusTwoPrepassInputOf_slot (l30 : Wave52L30Inputs) (R : P1CostResidual) :
    ∀ᶠ n : ℕ in atTop,
      (genusTwoPrepassInputOf l30 R).miss n ≤ Real.exp (-(2 : ℝ) * scale n) :=
  (genusTwoPrepassInputOf l30 R).slot

/-! ## 3. The Wave-67 record -/

/-- **The Wave-67 combined residual record.**  It is `PaperResidualFor58` with
`p1 : SubexpPrepassInput` replaced by the cost residual.  Every other field is
kept verbatim, and `p1` is derived in the namespace below. -/
structure PaperResidualFor67 (line : DirichletLZerosOnLine)
    (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i))
    (E : ∀ n, 3 ≤ n → HardEpochData n) (D : ℝ) where
  /-- The full L19 certificate. -/
  l19 : Wave15L19Inputs
  /-- L20.2: interior concentration from the paper-mass saddle source. -/
  l20_2 : SaddleConcentrationSource
  /-- L20.4: the sourced child-root-conditioned two-point data. -/
  l20_4 : Wave14L20_4Source
  /-- The L21.2 analytic input. -/
  l21 : Wave27L21Inputs
  /-- The parent L27.1 ECM data without Hasse. -/
  l27_data : L27_1SupportInputs
  /-- L27 with the conductor residual decomposed into order Picard data. -/
  l27_core : Wave58L27Inputs l27_data
  /-- L30 with only the H.3 failure data. -/
  l30 : Wave52L30Inputs
  /-- L34 specialised to the conductor-3 case. -/
  l34 : Wave57L34Inputs line K ι N χ
  /-- The actual total cost of the genus-two P1 prepass. -/
  p1Cost : ℕ → ℝ
  /-- **The only remaining P1 analytic statement**: H.5 total cost is
  `exp (o (H))`. -/
  p1Cost_subexp : SubexpCostEnvelope p1Cost
  /-- C1: the public congruence check (L1). -/
  c1 : C1Inputs E
  /-- C2: conditional hidden-sign uniformity (L2–L5, including L4). -/
  c2 : C2Inputs E
  /-- C3: the ideal/actual total-variation budget (L6–L10). -/
  c3 : C3Inputs E
  /-- C4: the expected public-work budget (L11–L16). -/
  c4 : C4Inputs E D
  /-- The concrete epoch family underlying the C5 certificate. -/
  concrete : ∀ n, 3 ≤ n → ConcreteEpochData n
  /-- Adapter: the ambient epoch is the concrete family's `toHardEpochData`. -/
  concrete_eq : ∀ n (hN : 3 ≤ n), E n hN = (concrete n hN).toHardEpochData
  /-- The C5 data assembled by `c5FullOfCount`. -/
  c5Data : Wave15C5Data concrete
  /-- Adapter: the concrete C5 loss is dominated by the Wave-58 ledger at the
  derived P1 input. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave58Slots line l19 l20_2 l20_4 l21 l27_data l27_core
        l30 l34 (genusTwoPrepassInputOf l30 ⟨p1Cost, p1Cost_subexp⟩)).total n

namespace PaperResidualFor67

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **`p1` is derived, not a field.** -/
def p1 (I : PaperResidualFor67 line K ι N χ E D) : SubexpPrepassInput :=
  genusTwoPrepassInputOf I.l30 ⟨I.p1Cost, I.p1Cost_subexp⟩

/-- The derived P1 miss probability is the stored H.3 failure probability. -/
theorem p1_miss_eq (I : PaperResidualFor67 line K ι N χ E D) (n : ℕ) :
    I.p1.miss n = I.l30.failure.loss n := rfl

/-- The derived P1 cost is the record's cost function. -/
theorem p1_cost_eq (I : PaperResidualFor67 line K ι N χ E D) :
    I.p1.cost = I.p1Cost := rfl

/-- The derived P1 miss probability is strictly positive. -/
theorem p1_miss_pos (I : PaperResidualFor67 line K ι N χ E D) (n : ℕ) :
    0 < I.p1.miss n :=
  I.l30.failure.failure_pos n

/-- The derived P1 cost is nonnegative. -/
theorem p1_cost_nonneg (I : PaperResidualFor67 line K ι N χ E D) (n : ℕ) :
    0 ≤ I.p1.cost n :=
  I.p1.cost_nonneg n

/-- The derived P1 loss is exactly the L30 ledger loss. -/
theorem p1_loss_eq_l30 (I : PaperResidualFor67 line K ι N χ E D) (n : ℕ) :
    I.p1.toP1Leaf.loss n = I.l30.toSubexpLeaf.loss n := rfl

/-- The derived P1 slot is the `δ = 2` C5 slot. -/
theorem p1_slot (I : PaperResidualFor67 line K ι N χ E D) :
    ∀ᶠ n : ℕ in atTop,
      I.p1.miss n ≤ Real.exp (-(2 : ℝ) * scale n) :=
  I.p1.slot

/-- The P1 ledger leaf is the derived leaf. -/
theorem wave14P1Leaf_eq (I : PaperResidualFor67 line K ι N χ E D) :
    wave14P1Leaf I.p1 =
      wave14P1Leaf (genusTwoPrepassInputOf I.l30
        ⟨I.p1Cost, I.p1Cost_subexp⟩) := rfl

/-- **The transport to Wave 58.**  It fills `p1` with the derived input and
keeps every other field. -/
def toWave58 (I : PaperResidualFor67 line K ι N χ E D) :
    PaperResidualFor58 line K ι N χ E D where
  l19 := I.l19
  l20_2 := I.l20_2
  l20_4 := I.l20_4
  l21 := I.l21
  l27_data := I.l27_data
  l27_core := I.l27_core
  l30 := I.l30
  l34 := I.l34
  p1 := I.p1
  c1 := I.c1
  c2 := I.c2
  c3 := I.c3
  c4 := I.c4
  concrete := I.concrete
  concrete_eq := I.concrete_eq
  c5Data := I.c5Data
  loss_le := by
    intro n hN
    simpa only [p1] using I.loss_le n hN

/-- The transport keeps the derived P1 input. -/
theorem toWave58_p1 (I : PaperResidualFor67 line K ι N χ E D) :
    I.toWave58.p1 = I.p1 := rfl

/-- **The ledger is unchanged by the transport.**  The P1 slot of the Wave-58
ledger at `toWave58 I` is literally `wave14P1Leaf I.p1`. -/
theorem wave14P1Leaf_toWave58 (I : PaperResidualFor67 line K ι N χ E D) :
    wave14P1Leaf I.toWave58.p1 = wave14P1Leaf I.p1 := rfl

/-- **The whole Wave-58 ledger at the transport is the record's ledger.** -/
theorem wave58Slots_toWave58 (I : PaperResidualFor67 line K ι N χ E D) :
    wave58Slots line I.l19 I.l20_2 I.l20_4 I.l21 I.l27_data I.l27_core
        I.l30 I.l34 I.toWave58.p1 =
      wave58Slots line I.l19 I.l20_2 I.l20_4 I.l21 I.l27_data I.l27_core
        I.l30 I.l34 I.p1 := rfl

/-- **`PaperResidualFor67 → FullyDischargedInputs`.** -/
def toFullyDischargedInputs (I : PaperResidualFor67 line K ι N χ E D) :
    FullyDischargedInputs E D :=
  I.toWave58.toFullyDischargedInputs

/-- The discharged P1 leaf is the derived ledger leaf. -/
theorem toFullyDischargedInputs_p1 (I : PaperResidualFor67 line K ι N χ E D) :
    I.toFullyDischargedInputs.p1 = wave14P1Leaf I.p1 := rfl

/-- The discharged P1 leaf is the derived input's P1 leaf. -/
theorem toFullyDischargedInputs_p1_eq (I : PaperResidualFor67 line K ι N χ E D) :
    I.toFullyDischargedInputs.p1 = I.p1.toP1Leaf := rfl

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor67 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

end PaperResidualFor67

/-! ## 4. The Wave-67 endpoint -/

/-- **Wave-67 paper endpoint.**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`
and every balanced-schedule epoch family `E` carrying a `PaperResidualFor67`
record, the kernel driver outputs a permutation of `n.primeFactorsList` with
expected serialized bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

The P1 field is not an assumption here: it is derived from the H.3 failure
data stored in `l30` and the H.5 cost residual `p1Cost`, `p1Cost_subexp`. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave67Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor67 line K ι N χ (E s) D) →
      1.9839824118071388228 < balancedEnvelopeInfimum ∧
      balancedEnvelopeInfimum < 1.9839824118071388230 ∧
      (∀ n (hn : 2 ≤ n) bits,
        bits ∈ (outputBits k sound
          (balancedUniversalHard (fun s => epochLaw (E s)) (fun s => epochAttempt (E s)))
          n hn).support →
        ∃ xs, decodeFactors bits = some xs ∧ xs.Perm n.primeFactorsList) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n,
        mean (serializedFactor k sound
          (balancedUniversalHard (fun s => epochLaw (E s)) (fun s => epochAttempt (E s)))
          n hn) (fun out => (out.2 : ℝ≥0∞)) ≤
          ENNReal.ofReal (exp ((balancedEnvelopeInfimum + ε) * scale n)) := by
  obtain ⟨k, sound, hmain⟩ :=
    serialized_assembled_balancedEnvelopeInfimum_from_fullyDischargedInputs line
  refine ⟨k, sound, ?_⟩
  intro K instK instNF ι instF instDec N instN χ E hI
  exact hmain E fun s D hvalid => (hI s D hvalid).toFullyDischargedInputs

/-! ## 5. Residual accounting -/

/-- **The exact Wave-67 residual list.**  It is the Wave-58 list with `p1`
replaced by the single P1 cost residual (`p1Cost` is the cost function and
`p1Cost_subexp` is the H.5 envelope statement). -/
def wave67RemainingFieldNames : List String :=
  wave58RemainingFieldNames.flatMap
    (fun s => if s = "p1" then ["p1Cost", "p1Cost_subexp"] else [s])

theorem wave67RemainingFieldNames_exact :
    wave67RemainingFieldNames =
      ["zetaRH", "localCount",
       "orderPicSurjective", "orderRelativePicIndex", "siegelLower", "θ", "θ_pos",
       "kappa_le", "central_trace", "p_prime", "waterhouse_model",
       "orderCount_dominates_raw",
       "hasseSupport",
       "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
       "budgetArithmetic",
       "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete",
       "p1Cost", "p1Cost_subexp"] := by
  unfold wave67RemainingFieldNames
  rw [wave58RemainingFieldNames_exact]
  decide

theorem wave67RemainingFieldNames_length :
    wave67RemainingFieldNames.length = 30 := by
  rw [wave67RemainingFieldNames_exact]
  decide

/-- **`p1` is no longer a residual.** -/
theorem wave67_no_p1_residual :
    wave67RemainingFieldNames.contains "p1" = false := by
  rw [wave67RemainingFieldNames_exact]
  decide

/-- The two P1 cost entries are present. -/
theorem wave67_p1_cost_residuals_present :
    wave67RemainingFieldNames.contains "p1Cost" = true ∧
      wave67RemainingFieldNames.contains "p1Cost_subexp" = true :=
  ⟨by rw [wave67RemainingFieldNames_exact]; decide,
    by rw [wave67RemainingFieldNames_exact]; decide⟩

/-- Every Wave-58 residual other than `p1` survives. -/
theorem wave67_contains_wave58_except_p1 :
    (wave58RemainingFieldNames.filter (fun s => decide (s ≠ "p1"))).all
      (fun s => wave67RemainingFieldNames.contains s) = true := by
  unfold wave67RemainingFieldNames
  rw [wave58RemainingFieldNames_exact]
  decide

/-- **The field names of `PaperResidualFor67` itself.** -/
def wave67FieldNames : List String :=
  ["l19", "l20_2", "l20_4", "l21", "l27_data", "l27_core",
   "l30", "l34", "p1Cost", "p1Cost_subexp", "c1", "c2", "c3", "c4",
   "concrete", "concrete_eq", "c5Data", "loss_le"]

theorem wave67FieldNames_length : wave67FieldNames.length = 18 := rfl

/-- The record has no `p1` field. -/
theorem wave67_no_p1_field :
    wave67FieldNames.contains "p1" = false := by
  unfold wave67FieldNames
  decide

/-! ## 6. Axiom audit -/

#print axioms success_of_failureData
#print axioms costRate_of_envelope
#print axioms genusTwo_constructor_cost
#print axioms ecm_constructor_inputs
#print axioms trial_route_obstructed
#print axioms nonempty_subexpPrepassInput_synthetic
#print axioms genusTwoPrepassInputOf
#print axioms genusTwoPrepassInputOf_miss_pos
#print axioms genusTwoPrepassInputOf_loss_eq_l30
#print axioms genusTwoPrepassInputOf_slot
#print axioms PaperResidualFor67.p1
#print axioms PaperResidualFor67.p1_miss_pos
#print axioms PaperResidualFor67.p1_cost_nonneg
#print axioms PaperResidualFor67.p1_loss_eq_l30
#print axioms PaperResidualFor67.wave14P1Leaf_eq
#print axioms PaperResidualFor67.toWave58
#print axioms PaperResidualFor67.wave14P1Leaf_toWave58
#print axioms PaperResidualFor67.wave58Slots_toWave58
#print axioms PaperResidualFor67.toFullyDischargedInputs
#print axioms PaperResidualFor67.toFullyDischargedInputs_p1
#print axioms serialized_assembled_balancedEnvelopeInfimum_from_wave67Inputs
#print axioms wave67RemainingFieldNames_exact
#print axioms wave67RemainingFieldNames_length
#print axioms wave67_no_p1_residual
#print axioms wave67_contains_wave58_except_p1

end Cogentic.RandomizedP1Derived
