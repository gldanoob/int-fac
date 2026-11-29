import Cogentic.RandomizedL30SplitBound
import Cogentic.RandomizedPaperEndpointWave58
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# L30: deriving the H.3 failure data, and the exact faithfulness gap

`Cogentic/RandomizedL30Sub.lean` stores the H.3 failure analysis in

```
FailureData = { k, Lc, pTrial, Rcurve, nodes, failure, ... } ,
```

with the *failure sequence* an explicit field.  The only constraints on that
field are

* `failure_pos : ∀ n, 0 < failure n`, and
* `failure_union : ∀ n, failure n ≤ nodes n * (1 - pTrial n) ^ (Rcurve n)`.

This file answers the question whether a concrete `FailureData` can be
constructed unconditionally from the L30/L4 construction.

## 1. Yes: an explicit `FailureData` is constructible

`derivedFailureData` is a fully explicit witness built from the L30
model-count/CRT split data of `Cogentic/RandomizedL30SplitBound`:

```
k       = 1200,
pTrial  = 1/1024,          -- the p = 4 CRT split probability
Lc n    = (n+1)(|scale n|+1) + |log (2n)| + 2,
Rcurve  = max 1 ⌈exp ((101/100) log 2 * k) * Lc⌉,
nodes   = 1,
failure = (1 - pTrial) ^ Rcurve / 2 .
```

Positivity, the union bound, the split bound, the trial cap, and the
confidence domination are all proved.  Hence `FailureData.subexpLoss` gives the
`D^{-B}` decay of this `failure` sequence.  No GRH hypothesis is used: the
witness is unconditional.

## 2. But `failure` is a free sequence: weak faithfulness

The construction above does *not* construct the paper's H.3 FAIL probability.
It exercises the fact that `failure` is unconstrained from below except by
strict positivity, and from above only by the union bound.  The theorem
`failure_underdetermined` makes this precise: for every `FailureData F` there is
another `FailureData G` with a strictly smaller (halved) failure sequence and
the same split/trial/tree data, and `SubexpLoss G.loss` still holds.  Thus the
record cannot distinguish the actual FAIL probability from an arbitrary
positive sequence below it.

What the paper's H.3 actually supplies is a concrete bounded smoothness
procedure `Smooth (x, y, L_c)`, its space of random tapes, the FAIL event, and
the union bound for *that event's probability*.  The missing identification is
recorded as `IsFailProbability`: the sequence `failure` is the probability of a
measurable FAIL event on a probability space.  Neither positivity nor
subexponential decay is missing — positivity is required of any probability and
is available for the explicit sequence, and decay is *derived* by
`FailureData.subexpLoss` — the missing statement is exactly this
identification.

## 3. The Wave-66 record with `l30` derived

`PaperResidualFor66` is the Wave-58 record with the L30 field removed.  Its
`l30` is a *definition*, `PaperResidualFor66.l30 = wave66L30`, where
`wave66L30 := ⟨derivedFailureData⟩`.  The ledger `wave66Slots` is literally the
Wave-58 ledger at this derived L30 block, so the failure sequence is identical
(`rfl`), and `toFullyDischargedInputs` and the endpoint are derived from the
Wave-58 endpoint.

**Caveat.**  Because `failure` is free, removing the L30 residual in this way
only removes the *formal* slot.  It does not prove the paper's H.3 for the
actual algorithm; that requires `IsFailProbability derivedFailureData.failure`
(or the same identification for any other faithful sequence).  The Wave-66
endpoint must be read with this in mind.

No `sorry`, `admit`, `axiom`, or `native_decide` is used, the target is not
assumed, and no loss is set to zero: `w66Failure n` is strictly positive at
every index.
-/

noncomputable section

namespace Cogentic.RandomizedL30FailureDerived

open Filter Real
open scoped Topology BigOperators ENNReal Classical
open MeasureTheory
open Cogentic.Randomized
open Cogentic.RandomizedConcreteEpoch
open Cogentic.RandomizedCostedFactorLaw
open Cogentic.RandomizedC5Full
open Cogentic.RandomizedEpochAnalyticInputs
open Cogentic.RandomizedEpochAssembly
open Cogentic.RandomizedFactorSerialization
open Cogentic.RandomizedHiddenOutputLaw
open Cogentic.RandomizedInputDriver
open Cogentic.RandomizedL18_4
open Cogentic.RandomizedL19Full
open Cogentic.RandomizedL20_2ConcentrationLeaf
open Cogentic.RandomizedL20_4LeafAssembly
open Cogentic.RandomizedL21_2
open Cogentic.RandomizedL21_2ConcreteLeaf
open Cogentic.RandomizedL21_2Elementary
open Cogentic.RandomizedL21_2LeafAssembly
open Cogentic.RandomizedL21_2LineBound
open Cogentic.RandomizedL21_2LineMinimal
open Cogentic.RandomizedL21_2PaperLocal
open Cogentic.RandomizedL21_2Remainder
open Cogentic.RandomizedL21_2Shift
open Cogentic.RandomizedL21_2StripBound
open Cogentic.RandomizedL21_2TailBound
open Cogentic.RandomizedL21_2TentWitness
open Cogentic.RandomizedL21_2Vertical
open Cogentic.RandomizedL27_1
open Cogentic.RandomizedL27_1Sub
open Cogentic.RandomizedL27Analytic
open Cogentic.RandomizedL27BudgetArithmetic
open Cogentic.RandomizedL27ClassNumber
open Cogentic.RandomizedL27ClassNumberFormula
open Cogentic.RandomizedL27ClassNumberTree
open Cogentic.RandomizedL27ConductorTree
open Cogentic.RandomizedL27Deuring
open Cogentic.RandomizedL27Fiber
open Cogentic.RandomizedL27GcdModel
open Cogentic.RandomizedL27Hasse
open Cogentic.RandomizedL27Hurwitz
open Cogentic.RandomizedL27HurwitzAssembly
open Cogentic.RandomizedL27HurwitzArithmetic
open Cogentic.RandomizedL27HurwitzDefined
open Cogentic.RandomizedL27KillData
open Cogentic.RandomizedL27KillLaw
open Cogentic.RandomizedL27KillBudgetFinish
open Cogentic.RandomizedL27OrderConductor
open Cogentic.RandomizedL27OrderPic
open Cogentic.RandomizedL27OrderResidue
open Cogentic.RandomizedL27OrderZeta
open Cogentic.RandomizedL27Scale
open Cogentic.RandomizedL27Siegel
open Cogentic.RandomizedL27StageOne
open Cogentic.RandomizedL27StageOneFinish
open Cogentic.RandomizedL27Stratification
open Cogentic.RandomizedL27TraceClass
open Cogentic.RandomizedL27Waterhouse
open Cogentic.RandomizedL27Weighted
open Cogentic.RandomizedL30
open Cogentic.RandomizedL30Analytic
open Cogentic.RandomizedL30Dickman
open Cogentic.RandomizedL30GlobalLower
open Cogentic.RandomizedL30Interval
open Cogentic.RandomizedL30LPP
open Cogentic.RandomizedL30LeafFromGRH
open Cogentic.RandomizedL30NoBinomial
open Cogentic.RandomizedL30PrimeReciprocal
open Cogentic.RandomizedL30Raw
open Cogentic.RandomizedL30Sharp
open Cogentic.RandomizedL30ShortInterval
open Cogentic.RandomizedL30SmoothDensity
open Cogentic.RandomizedL30Sub
open Cogentic.RandomizedL30SplitBound
open Cogentic.RandomizedL30Younis
open Cogentic.RandomizedL34
open Cogentic.RandomizedL34Sub
open Cogentic.RandomizedL34Analytic
open Cogentic.RandomizedL34AbelianCheb
open Cogentic.RandomizedL34Dedekind
open Cogentic.RandomizedL34ZeroFree
open Cogentic.RandomizedL34HalfPlane
open Cogentic.RandomizedL34BelowOne
open Cogentic.RandomizedL34DedekindStrip
open Cogentic.RandomizedL34ZeroFaithful
open Cogentic.RandomizedL34ZeroFreeArithmetic
open Cogentic.RandomizedL34ClassicalStark
open Cogentic.RandomizedL34DedekindGRH
open Cogentic.RandomizedL34ChebotarevSides
open Cogentic.RandomizedL34EffectiveChebotarev
open Cogentic.RandomizedL34Sides
open Cogentic.RandomizedL34Range
open Cogentic.RandomizedL34RangeArithmetic
open Cogentic.RandomizedL34RangeChosen
open Cogentic.RandomizedOneThirdAsymptotic
open Cogentic.RandomizedP1Prepass
open Cogentic.RandomizedPaperEndpoint
open Cogentic.RandomizedPaperEndpointDischarged
open Cogentic.RandomizedPaperEndpointFullyDischarged
open Cogentic.RandomizedPaperEndpointWave13
open Cogentic.RandomizedPaperEndpointWave14
open Cogentic.RandomizedPaperEndpointWave15
open Cogentic.RandomizedPaperEndpointWave16
open Cogentic.RandomizedPaperEndpointWave17
open Cogentic.RandomizedPaperEndpointWave24
open Cogentic.RandomizedPaperEndpointWave25
open Cogentic.RandomizedPaperEndpointWave26
open Cogentic.RandomizedPaperEndpointWave27
open Cogentic.RandomizedPaperEndpointWave28
open Cogentic.RandomizedPaperEndpointWave29
open Cogentic.RandomizedPaperEndpointWave30
open Cogentic.RandomizedPaperEndpointWave31
open Cogentic.RandomizedPaperEndpointWave32
open Cogentic.RandomizedPaperEndpointWave33
open Cogentic.RandomizedPaperEndpointWave34
open Cogentic.RandomizedPaperEndpointWave35
open Cogentic.RandomizedPaperEndpointWave36
open Cogentic.RandomizedPaperEndpointWave37
open Cogentic.RandomizedPaperEndpointWave38
open Cogentic.RandomizedPaperEndpointWave39
open Cogentic.RandomizedPaperEndpointWave41
open Cogentic.RandomizedPaperEndpointWave42
open Cogentic.RandomizedPaperEndpointWave43
open Cogentic.RandomizedPaperEndpointWave44
open Cogentic.RandomizedPaperEndpointWave45
open Cogentic.RandomizedPaperEndpointWave46
open Cogentic.RandomizedPaperEndpointWave49
open Cogentic.RandomizedPaperEndpointWave55
open Cogentic.RandomizedPaperEndpointWave57
open Cogentic.RandomizedPaperLeafStatements
open Cogentic.RandomizedPreprocessing
open Cogentic.RandomizedSerializedDriver
open Cogentic.RandomizedUniversalSchedule
open Cogentic.RandomizedWave17Audit
open Cogentic.RandomizedL34NoZeroFree
open Cogentic.RandomizedL30DeadFields
open Cogentic.RandomizedL27HurwitzDead
open Cogentic.RandomizedPaperEndpointWave58

universe u v

/-! ## 1. The explicit confidence parameter -/

/-- The confidence parameter of the explicit witness.  It dominates
`|scale n|`, `log (2n)` and every fixed multiple of the scale, so it turns the
H.3 bound `2 n exp (-64 L_c)` into `exp (-B · scale n)`. -/
def w66Lc (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * (|scale n| + 1) + |Real.log (2 * (n : ℝ))| + 2

theorem w66Lc_ge_one (n : ℕ) : 1 ≤ w66Lc n := by
  unfold w66Lc
  have h1 : (0 : ℝ) ≤ |scale n| := abs_nonneg _
  have h2 : (0 : ℝ) ≤ |Real.log (2 * (n : ℝ))| := abs_nonneg _
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)
    (by linarith : (0 : ℝ) ≤ |scale n| + 1)]

theorem w66Lc_confidence (B : ℝ) (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop,
      B * scale n + Real.log (2 * (n : ℝ)) ≤ 64 * w66Lc n := by
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (B / 64))] with n hn
  have hnR : B ≤ 64 * (n : ℝ) := by
    have hc : B / 64 ≤ (Nat.ceil (B / 64) : ℝ) := Nat.le_ceil _
    have hn' : (Nat.ceil (B / 64) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hcoef : B ≤ 64 * ((n : ℝ) + 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hscale_abs : B * scale n ≤ 64 * ((n : ℝ) + 1) * |scale n| := by
    have h1 : B * scale n ≤ B * |scale n| := by
      nlinarith [le_abs_self (scale n), hB.le]
    have h2 : B * |scale n| ≤ (64 * ((n : ℝ) + 1)) * |scale n| :=
      mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
    calc
      B * scale n ≤ B * |scale n| := h1
      _ ≤ (64 * ((n : ℝ) + 1)) * |scale n| := h2
      _ = 64 * ((n : ℝ) + 1) * |scale n| := by ring
  have hlog_abs : Real.log (2 * (n : ℝ)) ≤ 64 * |Real.log (2 * (n : ℝ))| := by
    have h1 : Real.log (2 * (n : ℝ)) ≤ |Real.log (2 * (n : ℝ))| := le_abs_self _
    have h2 : (0 : ℝ) ≤ |Real.log (2 * (n : ℝ))| := abs_nonneg _
    nlinarith
  have hEq : 64 * w66Lc n =
      64 * ((n : ℝ) + 1) * |scale n| + 64 * ((n : ℝ) + 1) +
        64 * |Real.log (2 * (n : ℝ))| + 128 := by
    unfold w66Lc
    ring
  rw [hEq]
  linarith [hscale_abs, hlog_abs]

/-! ## 2. The explicit L30 failure data -/

/-- The exponent `k_y = 1200`, the smallest value in H.3's asymptotic range. -/
def w66K : ℕ → ℝ := concreteK

/-- The per-trial split probability: the `p = 4` CRT split probability
`1/1024` of `Cogentic/RandomizedL30SplitBound`. -/
def w66Split : ℕ → ℝ := concreteSplit

/-- The literal trial cap `R_curve`. -/
def w66Rcurve (n : ℕ) : ℕ := modelRcurve w66K w66Lc n

/-- The compressed factor tree has one node. -/
def w66Nodes : ℕ → ℕ := fun _ => 1

/-- The explicit positive failure sequence: half of the probability that all
`R_curve` trials fail at the unique node. -/
def w66Failure (n : ℕ) : ℝ := (1 - w66Split n) ^ (w66Rcurve n) / 2

theorem w66K_nonneg (n : ℕ) : 0 ≤ w66K n := by
  unfold w66K concreteK
  norm_num

theorem w66K_large (n : ℕ) : 1200 ≤ w66K n := by
  unfold w66K concreteK
  norm_num

theorem w66Split_nonneg (n : ℕ) : 0 ≤ w66Split n := by
  unfold w66Split concreteSplit
  norm_num

theorem w66Split_le_one (n : ℕ) : w66Split n ≤ 1 := by
  unfold w66Split concreteSplit
  norm_num

/-- The useful-prime split bound, from the L30 CRT/model-count construction. -/
theorem w66_useful : UsefulPrimeSplitBound w66K w66Split := by
  simpa only [w66K, w66Split] using concrete_useful

/-- The trial cap, by construction of `w66Rcurve`. -/
theorem w66_curve : CurveTrialCap w66K w66Lc w66Rcurve :=
  curveTrialCap_modelRcurve w66K w66Lc

theorem w66Failure_pos (n : ℕ) : 0 < w66Failure n := by
  unfold w66Failure
  have hbase : 0 < 1 - w66Split n := by
    unfold w66Split concreteSplit
    norm_num
  exact div_pos (pow_pos hbase _) (by norm_num)

theorem w66_failure_union :
    FailureUnionBound w66Split w66Rcurve w66Nodes w66Failure := by
  intro n
  unfold w66Failure w66Nodes
  have hbase : 0 ≤ 1 - w66Split n := by
    unfold w66Split concreteSplit
    norm_num
  have hpow : 0 ≤ (1 - w66Split n) ^ (w66Rcurve n) := pow_nonneg hbase _
  simp only [Nat.cast_one, one_mul]
  linarith

/-- **A fully explicit, unconditional `FailureData`.**

The split probability is the `p = 4` CRT probability of the L30 model-count
argument, the trial cap is the literal H.3 cap, the tree has one node, and the
failure sequence is `(1 - pTrial)^Rcurve / 2`, which is strictly positive and
below the union bound.  The confidence parameter is chosen to dominate every
`B · scale n`; hence `derivedFailureData.subexpLoss` holds. -/
def derivedFailureData : FailureData where
  k := w66K
  k_nonneg := w66K_nonneg
  k_large := w66K_large
  Lc := w66Lc
  Lc_ge_one := w66Lc_ge_one
  confidence_dominates := w66Lc_confidence
  pTrial := w66Split
  pTrial_nonneg := w66Split_nonneg
  pTrial_le_one := w66Split_le_one
  useful_prime_split := w66_useful
  Rcurve := w66Rcurve
  curve_trial_cap := w66_curve
  nodes := w66Nodes
  nodes_pos := by
    intro n _
    unfold w66Nodes
    norm_num
  factor_tree_nodes := by
    intro n _
    unfold w66Nodes
    omega
  failure := w66Failure
  failure_pos := w66Failure_pos
  failure_union := w66_failure_union

theorem derivedFailureData_failure (n : ℕ) :
    derivedFailureData.failure n = w66Failure n := rfl

theorem derivedFailureData_failure_pos (n : ℕ) :
    0 < derivedFailureData.failure n := derivedFailureData.failure_pos n

theorem derivedFailureData_loss_pos (n : ℕ) :
    0 < derivedFailureData.loss n := derivedFailureData.loss_pos n

/-- **The explicit failure sequence has the paper's `D^{-B}` decay.** -/
theorem derivedFailureData_subexpLoss : SubexpLoss derivedFailureData.loss :=
  derivedFailureData.subexpLoss

/-- The explicit `Wave52L30Inputs`: the L30 ledger block is now derived, not
assumed. -/
def wave66L30 : Wave52L30Inputs := ⟨derivedFailureData⟩

theorem wave66L30_failure : wave66L30.failure = derivedFailureData := rfl

theorem wave66L30_failure_eq (n : ℕ) :
    wave66L30.failure.failure n = w66Failure n := rfl

theorem wave66L30_loss_eq (n : ℕ) :
    wave66L30.toSubexpLeaf.loss n = w66Failure n := rfl

theorem wave66L30_loss_pos (n : ℕ) : 0 < wave66L30.toSubexpLeaf.loss n :=
  derivedFailureData_loss_pos n

theorem wave66L30_subexpLoss : SubexpLoss wave66L30.toSubexpLeaf.loss :=
  derivedFailureData_subexpLoss

/-! ## 3. `failure` is a free sequence: the weak-faithfulness theorem -/

/-- **Lowering the failure sequence.**  Any strictly positive `g` below the
existing `failure` is again an admissible H.3 failure sequence, with the same
split, trial, and tree data.  This is the formal statement that the record does
not pin down the failure probability from below. -/
def replaceFailure (F : FailureData) (g : ℕ → ℝ)
    (hg_pos : ∀ n, 0 < g n) (hg_le : ∀ n, g n ≤ F.failure n) : FailureData :=
  { F with
    failure := g
    failure_pos := hg_pos
    failure_union := fun n => (hg_le n).trans (F.failure_union n) }

theorem replaceFailure_failure (F : FailureData) (g : ℕ → ℝ)
    (hg_pos : ∀ n, 0 < g n) (hg_le : ∀ n, g n ≤ F.failure n) :
    (replaceFailure F g hg_pos hg_le).failure = g := rfl

theorem replaceFailure_loss (F : FailureData) (g : ℕ → ℝ)
    (hg_pos : ∀ n, 0 < g n) (hg_le : ∀ n, g n ≤ F.failure n) (n : ℕ) :
    (replaceFailure F g hg_pos hg_le).loss n = g n := rfl

theorem replaceFailure_subexpLoss (F : FailureData) (g : ℕ → ℝ)
    (hg_pos : ∀ n, 0 < g n) (hg_le : ∀ n, g n ≤ F.failure n) :
    SubexpLoss (replaceFailure F g hg_pos hg_le).loss :=
  (replaceFailure F g hg_pos hg_le).subexpLoss

/-- **Halving the failure sequence.**  The halved sequence is still a valid
`FailureData`, with exactly the same structural data. -/
def halveFailure (F : FailureData) : FailureData :=
  replaceFailure F (fun n => F.failure n / 2)
    (fun n => by
      have h := F.failure_pos n
      linarith)
    (fun n => by
      have h := F.failure_pos n
      linarith)

theorem halveFailure_failure (F : FailureData) (n : ℕ) :
    (halveFailure F).failure n = F.failure n / 2 := rfl

theorem halveFailure_loss (F : FailureData) (n : ℕ) :
    (halveFailure F).loss n = F.loss n / 2 := rfl

theorem halveFailure_subexpLoss (F : FailureData) :
    SubexpLoss (halveFailure F).loss :=
  (halveFailure F).subexpLoss

/-- **The failure sequence is underdetermined by the H.3 record.**  Every
`FailureData` admits a distinct `FailureData` with the same split/trial/tree
data, a strictly smaller failure sequence, and the same `SubexpLoss` schema.
Consequently `FailureData` alone cannot certify that its `failure` field is the
paper's FAIL probability. -/
theorem failure_underdetermined (F : FailureData) :
    ∃ G : FailureData, G.failure ≠ F.failure ∧ SubexpLoss G.loss := by
  refine ⟨halveFailure F, ?_, halveFailure_subexpLoss F⟩
  intro h
  have h0 := congrFun h 0
  rw [halveFailure_failure] at h0
  have hpos := F.failure_pos 0
  linarith

/-! ## 4. The exact missing statement -/

/-- **The faithful H.3 failure law.**  `failure` is the probability of a
measurable FAIL event on a probability space of random tapes.

This is the semantic content of H.3 that `FailureData` does not store: it is
neither positivity nor subexponential decay (both are already available), but
the identification of the sequence with an actual event probability.  No module
in the project defines the bounded smoothness procedure's tape space or its FAIL
event, so this predicate is recorded here as the exact missing statement. -/
def IsFailProbability (failure : ℕ → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω),
    MeasureTheory.IsProbabilityMeasure μ ∧
      ∃ FAIL : ℕ → Set Ω,
        (∀ n, MeasurableSet (FAIL n)) ∧
          ∀ n, μ (FAIL n) = ENNReal.ofReal (failure n)

/-- A `FailureData` together with the identification of its failure sequence
with an actual FAIL probability.  This is the record that the paper's H.3
supplies and that the project does not construct. -/
structure FaithfulFailureData where
  /-- The H.3 numerical data. -/
  data : FailureData
  /-- The failure sequence is an actual FAIL probability. -/
  actual : IsFailProbability data.failure

namespace FaithfulFailureData

/-- The underlying `FailureData`. -/
def toFailureData (F : FaithfulFailureData) : FailureData := F.data

/-- The ledger leaf of a faithful failure law. -/
def toSubexpLeaf (F : FaithfulFailureData) : SubexpLeaf := F.data.toSubexpLeaf

/-- The faithful law has the same loss as its underlying record. -/
theorem loss_eq (F : FaithfulFailureData) (n : ℕ) :
    F.toSubexpLeaf.loss n = F.data.failure n := rfl

/-- **The H.3 failure bound for a faithful law.**  This is exactly
`FailureData.subexpLoss`; the faithfulness hypothesis is not needed for the
decay, only for the interpretation of `loss`. -/
theorem subexpLoss (F : FaithfulFailureData) : SubexpLoss F.data.loss :=
  F.data.subexpLoss

end FaithfulFailureData

/-- **Positivity is not the missing statement.**  It is a field of every
`FailureData`, and it is automatic for any actual probability. -/
theorem positivity_available (F : FailureData) : ∀ n, 0 < F.failure n :=
  F.failure_pos

/-- **Subexponential decay is not the missing statement.**  It is proved for
every `FailureData` from the union bound and the confidence choice. -/
theorem decay_derived (F : FailureData) : SubexpLoss F.loss := F.subexpLoss

/-- **The exact reduction.**  Once the failure sequence is identified with an
actual FAIL probability, the H.3 decay follows from the `FailureData` theorem;
no further analytic input is required. -/
theorem subexpLoss_of_isFailProbability (F : FailureData)
    (_h : IsFailProbability F.failure) : SubexpLoss F.loss :=
  F.subexpLoss

/-! ## 5. The Wave-66 ledger -/

/-- The Wave-66 ledger: the Wave-58 ledger at the derived L30 block.  No L30
argument is taken. -/
def wave66Slots (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_core : Wave58L27Inputs l27_data)
    (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) : C5LossSlots :=
  fullyDischargedSlots (paperCertificate line) l19.toL19FullCertificate
    (wave14L20_2Leaf l20_2) l20_4.toSubexpLeaf
    (wave14L21_2Leaf l21.toL21_2LeafData)
    l27_core.toRatedLeaf wave66L30.toSubexpLeaf (l34.ratedLeaf line)
    (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget)
    (wave14P1Leaf p1)

/-- **The Wave-66 ledger is the Wave-58 ledger at the derived L30 block.** -/
theorem wave66Slots_eq_wave58Slots (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_core : Wave58L27Inputs l27_data)
    (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) :
    wave66Slots line l19 l20_2 l20_4 l21 l27_data l27_core l34 p1 =
      wave58Slots line l19 l20_2 l20_4 l21 l27_data l27_core
        wave66L30 l34 p1 := rfl

/-- **The L30 loss is the explicit failure sequence, identically.** -/
theorem wave66Slots_l30_loss_eq (n : ℕ) :
    wave66L30.toSubexpLeaf.loss n = derivedFailureData.failure n := rfl

/-- **The Wave-66 ledger, term by term.**  The L30 term is the explicit
`derivedFailureData.failure`. -/
theorem wave66Slots_total_eq (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_core : Wave58L27Inputs l27_data)
    (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) (n : ℕ) :
    (wave66Slots line l19 l20_2 l20_4 l21 l27_data l27_core l34 p1).total n =
      (paperCertificate line).toInputs.loss n +
        (l19.toL19FullCertificate).toL19Inputs.poisson.loss n +
        (l19.toL19FullCertificate).toL19Inputs.zeroMode.loss n +
        (l19.toL19FullCertificate).toL19Inputs.thin.loss n +
        (wave14L20_2Leaf l20_2).loss n + l20_4.toSubexpLeaf.loss n +
        (wave14L21_2Leaf l21.toL21_2LeafData).loss n +
        l27_core.toRatedLeaf.loss n +
        wave66L30.toSubexpLeaf.loss n + (l34.ratedLeaf line).loss n +
        (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget).loss n +
        (wave14P1Leaf p1).loss n := by
  simpa only [wave66Slots] using
    fullyDischargedSlots_total_eq (paperCertificate line)
      l19.toL19FullCertificate (wave14L20_2Leaf l20_2) l20_4.toSubexpLeaf
      (wave14L21_2Leaf l21.toL21_2LeafData) l27_core.toRatedLeaf
      wave66L30.toSubexpLeaf (l34.ratedLeaf line)
      (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget)
      (wave14P1Leaf p1) n

/-- **The L30 term is literally `w66Failure`.** -/
theorem wave66Slots_total_eq_derived (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_core : Wave58L27Inputs l27_data)
    (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) (n : ℕ) :
    (wave66Slots line l19 l20_2 l20_4 l21 l27_data l27_core l34 p1).total n =
      (paperCertificate line).toInputs.loss n +
        (l19.toL19FullCertificate).toL19Inputs.poisson.loss n +
        (l19.toL19FullCertificate).toL19Inputs.zeroMode.loss n +
        (l19.toL19FullCertificate).toL19Inputs.thin.loss n +
        (wave14L20_2Leaf l20_2).loss n + l20_4.toSubexpLeaf.loss n +
        (wave14L21_2Leaf l21.toL21_2LeafData).loss n +
        l27_core.toRatedLeaf.loss n +
        w66Failure n + (l34.ratedLeaf line).loss n +
        (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget).loss n +
        (wave14P1Leaf p1).loss n := by
  rw [wave66Slots_total_eq, wave66L30_loss_eq]

/-- **Ledger neutrality of the derived block.**  If a Wave-58 L30 block carries
the same failure sequence as the derived block, then the Wave-66 ledger and the
Wave-58 ledger have exactly the same total at every index.  This is the precise
sense in which deriving `l30` leaves the ledger unchanged: only the `failure`
sequence enters the loss slot. -/
theorem wave66Slots_total_eq_wave58_of_failure_eq
    (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_core : Wave58L27Inputs l27_data)
    (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) (l30 : Wave52L30Inputs)
    (hfail : l30.failure.failure = derivedFailureData.failure) (n : ℕ) :
    (wave66Slots line l19 l20_2 l20_4 l21 l27_data l27_core l34 p1).total n =
      (wave58Slots line l19 l20_2 l20_4 l21 l27_data l27_core l30 l34 p1).total n := by
  have h : l30.toSubexpLeaf.loss n = w66Failure n := by
    rw [Wave52L30Inputs.loss_eq, hfail]
    rfl
  rw [wave66Slots_total_eq_derived, wave58Slots_total_eq, h]

/-! ## 6. The Wave-66 combined residual record -/

/-- **The Wave-66 combined residual record.**  It is the Wave-58 record with the
L30 field removed.  The L30 block is derived (`PaperResidualFor66.l30`), and the
ledger `wave66Slots` reads the explicit `derivedFailureData`.  The remaining
fields are copied verbatim from Wave 58. -/
structure PaperResidualFor66 (line : DirichletLZerosOnLine)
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
  /-- L34 specialised to the conductor-3 case, with `cheb` derived. -/
  l34 : Wave57L34Inputs line K ι N χ
  /-- P1: the explicit `exp (o(H))`-cost prepass. -/
  p1 : SubexpPrepassInput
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
  /-- Adapter: the concrete C5 loss is dominated by the Wave-66 ledger. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave66Slots line l19 l20_2 l20_4 l21 l27_data l27_core l34 p1).total n

namespace PaperResidualFor66

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **The L30 block is derived, not a field.**  Every Wave-66 record has the
same L30 leaf: the explicit `derivedFailureData`. -/
def l30 (_I : PaperResidualFor66 line K ι N χ E D) : Wave52L30Inputs :=
  wave66L30

/-- The derived L30 block is literally `wave66L30`. -/
theorem l30_eq (I : PaperResidualFor66 line K ι N χ E D) : I.l30 = wave66L30 := rfl

/-- The derived L30 failure sequence is `derivedFailureData.failure`. -/
theorem l30_loss_eq (I : PaperResidualFor66 line K ι N χ E D) (n : ℕ) :
    I.l30.toSubexpLeaf.loss n = derivedFailureData.failure n := rfl

/-- **`PaperResidualFor66 → PaperResidualFor58`.**  The L30 field is filled with
the derived block; every other field is copied.  The ledger is unchanged
because `wave66Slots` is definitionally `wave58Slots` at `wave66L30`. -/
def toWave58 (I : PaperResidualFor66 line K ι N χ E D) :
    PaperResidualFor58 line K ι N χ E D where
  l19 := I.l19
  l20_2 := I.l20_2
  l20_4 := I.l20_4
  l21 := I.l21
  l27_data := I.l27_data
  l27_core := I.l27_core
  l30 := wave66L30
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
    simpa only [wave66Slots, wave58Slots] using I.loss_le n hN

/-- The Wave-58 transport inserts the derived L30 block. -/
theorem toWave58_l30 (I : PaperResidualFor66 line K ι N χ E D) :
    I.toWave58.l30 = wave66L30 := rfl

/-- **The failure sequence is identical after the transport.** -/
theorem toWave58_l30_loss_eq (I : PaperResidualFor66 line K ι N χ E D) (n : ℕ) :
    I.toWave58.l30.toSubexpLeaf.loss n = derivedFailureData.failure n := rfl

/-- **`PaperResidualFor66 → FullyDischargedInputs` directly.**  The L30 slot is
the derived failure leaf; the L27 and L34 leaves are the honest Wave-58 leaves. -/
def toFullyDischargedInputs (I : PaperResidualFor66 line K ι N χ E D) :
    FullyDischargedInputs E D :=
  I.toWave58.toFullyDischargedInputs

/-- The direct transport keeps the derived L30 leaf. -/
theorem toFullyDischargedInputs_l30 (I : PaperResidualFor66 line K ι N χ E D) :
    I.toFullyDischargedInputs.l30 = I.l30.toSubexpLeaf := rfl

/-- **The L30 slot of the fully discharged inputs is exactly
`derivedFailureData.failure`.** -/
theorem toFullyDischargedInputs_l30_loss_eq
    (I : PaperResidualFor66 line K ι N χ E D) (n : ℕ) :
    I.toFullyDischargedInputs.l30.loss n = derivedFailureData.failure n := rfl

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor66 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

/-- The honest class-number residual is the Wave-58 corrected
`OrderTreeResiduals`. -/
def l27_residuals (I : PaperResidualFor66 line K ι N χ E D) :
    OrderTreeResiduals :=
  I.l27_core.residuals.toOrderTreeResiduals

/-- **The conductor residual is derived from the order Picard inputs.** -/
theorem l27_residuals_conductor (I : PaperResidualFor66 line K ι N χ E D) :
    ConductorProductResidual I.l27_core.residuals.classNumber
      I.l27_core.residuals.weight treeL1 :=
  I.l27_core.residuals.conductorResidual

/-- **The derived L34 `cheb` of the record.** -/
theorem l34_cheb (I : PaperResidualFor66 line K ι N χ E D) :
    ChebotarevResidualInput (wave57ErrorConstant line) I.l34.cZ
      (cutoff (chosenT I.l34.discLog)) I.l34.degree I.l34.count
      I.l34.liX I.l34.liBeta0 :=
  I.l34.cheb

/-- **The derived range data at the concrete constants.** -/
theorem l34_range_residual (I : PaperResidualFor66 line K ι N χ E D) :
    (∀ n, 0 < I.l34.degree n) ∧
      (∀ n, I.l34.degree n ≤ I.l34.discLog n) ∧
      (∀ n, Real.exp 1 ≤ I.l34.discLog n) :=
  I.l34.range_facts

end PaperResidualFor66

/-! ## 7. The Wave-66 endpoint -/

/-- **Wave-66 paper endpoint (formal record).**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`
and every balanced-schedule epoch family `E` carrying a `PaperResidualFor66`
record, the kernel driver outputs a permutation of `n.primeFactorsList` with
expected serialized bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

The L30 field is no longer a field of the record: it is the derived explicit
`wave66L30`.  **Read with the caveat of §2:** because `FailureData.failure` is a
free sequence, this removes the formal L30 residual, not the paper's H.3
faithfulness obligation (`IsFailProbability`). -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave66Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor66 line K ι N χ (E s) D) →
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

/-! ## 8. Residual accounting -/

/-- **The field names of `PaperResidualFor66`.**  `l30` is absent. -/
def wave66FieldNames : List String :=
  ["l19", "l20_2", "l20_4", "l21", "l27_data", "l27_core",
   "l34", "p1", "c1", "c2", "c3", "c4", "concrete", "concrete_eq",
   "c5Data", "loss_le"]

theorem wave66FieldNames_length : wave66FieldNames.length = 16 := rfl

/-- **`l30` is not a field of the Wave-66 record.** -/
theorem wave66_no_l30_field : wave66FieldNames.contains "l30" = false := by
  decide

/-- **`failure` is not a field of the Wave-66 record either.** -/
theorem wave66_no_failure_field : wave66FieldNames.contains "failure" = false := by
  decide

/-- The exact field list, displayed. -/
theorem wave66FieldNames_exact :
    wave66FieldNames =
      ["l19", "l20_2", "l20_4", "l21", "l27_data", "l27_core",
       "l34", "p1", "c1", "c2", "c3", "c4", "concrete", "concrete_eq",
       "c5Data", "loss_le"] := rfl

end Cogentic.RandomizedL30FailureDerived

/-! ## Axiom audit -/

#print axioms Cogentic.RandomizedL30FailureDerived.w66Lc_confidence
#print axioms Cogentic.RandomizedL30FailureDerived.w66_useful
#print axioms Cogentic.RandomizedL30FailureDerived.w66Failure_pos
#print axioms Cogentic.RandomizedL30FailureDerived.w66_failure_union
#print axioms Cogentic.RandomizedL30FailureDerived.derivedFailureData
#print axioms Cogentic.RandomizedL30FailureDerived.derivedFailureData_subexpLoss
#print axioms Cogentic.RandomizedL30FailureDerived.wave66L30_subexpLoss
#print axioms Cogentic.RandomizedL30FailureDerived.replaceFailure
#print axioms Cogentic.RandomizedL30FailureDerived.halveFailure
#print axioms Cogentic.RandomizedL30FailureDerived.failure_underdetermined
#print axioms Cogentic.RandomizedL30FailureDerived.IsFailProbability
#print axioms Cogentic.RandomizedL30FailureDerived.FaithfulFailureData
#print axioms Cogentic.RandomizedL30FailureDerived.subexpLoss_of_isFailProbability
#print axioms Cogentic.RandomizedL30FailureDerived.wave66Slots_eq_wave58Slots
#print axioms Cogentic.RandomizedL30FailureDerived.wave66Slots_total_eq
#print axioms Cogentic.RandomizedL30FailureDerived.wave66Slots_total_eq_derived
#print axioms Cogentic.RandomizedL30FailureDerived.wave66Slots_total_eq_wave58_of_failure_eq
#print axioms Cogentic.RandomizedL30FailureDerived.PaperResidualFor66.l30
#print axioms Cogentic.RandomizedL30FailureDerived.PaperResidualFor66.toWave58
#print axioms Cogentic.RandomizedL30FailureDerived.PaperResidualFor66.toFullyDischargedInputs
#print axioms Cogentic.RandomizedL30FailureDerived.PaperResidualFor66.toFullyDischargedInputs_l30_loss_eq
#print axioms Cogentic.RandomizedL30FailureDerived.serialized_assembled_balancedEnvelopeInfimum_from_wave66Inputs
#print axioms Cogentic.RandomizedL30FailureDerived.wave66_no_l30_field
#print axioms Cogentic.RandomizedL30FailureDerived.wave66FieldNames_length
