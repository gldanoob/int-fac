import Cogentic.RandomizedL34NoZeroFree

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# Wave 54: the dead `fiber` / `p_ge_four` fields of the L27 Hurwitz block

This file audits the L27 Hurwitz/waterhouse/class-number fields of the Wave-47
block `Cogentic.RandomizedL27ConductorTree.Wave47L27DefinedInputs` against the
L27 loss caps.  The audited fields are

```
conductorProduct, siegelLower, hurwitz, waterhouse_model, fiber,
central_trace, kappa_le, orderCount_dominates_raw, p_prime, p_ge_four, θ
```

(the first two live inside `residuals : OrderTreeResiduals`).

## What the loss actually reads

`J.loss` is

```
J.loss n = ((J.cofactor n).log2 : ℝ) * J.splitFail n
```

(`Cogentic.RandomizedPaperEndpointWave41.L27_1SupportInputs.loss`), a function of
the *parent* record `J : L27_1SupportInputs` only: no field of the Wave-47 block
occurs in its definition.  Likewise `toRatedLeaf.loss = J.loss`
(`toRatedLeaf_loss`), so the leaf carries the literal ECM deficit and no block
field is read there either.

## The ledger caps

The Wave-47 ledger cap is `Wave41L27Inputs.loss_le_exp_ledger`, whose proof is
`J.reduced_ledger_of_stage W.deuringLenstraCounts W.stageOneSuccess
W.curveBudget W.logFactorSubexp`.  Its only use of the Hurwitz data is through
`deuringSmoothOrderCount` (the first conjunct of `DeuringLenstraCounts`), proved
from

* `residuals` (`conductorProduct`, `siegelLower`, and the fundamental
  realization) through `siegelLower` and the reconstructed
  `classNumberInput`;
* `hurwitz`, `θ`, `θ_pos`, `kappa_le`, `central_trace` through
  `hurwitzClassLower` and `discScale`;
* `p_prime`, `waterhouse_model`, `orderCount_dominates_raw` through
  `deuringTraceCountLower`.

The second conjunct `hasseWindowCurveTotal` is never consumed by the cap, and
`fiber` / `p_ge_four` feed *only* that conjunct
(`fiber → jInvariantStrata → jInvariantCurveTotal → hasseWindowCurveTotal` and
`p_ge_four → hasseWindowCurveTotal`).  Moreover the parent record already
carries `J.curve_total_le`, which is definitionally `HasseWindowCurveTotal
J.p J.orderCount J.orderTop`.  Hence **`fiber` and `p_ge_four` are dead
decoration** for the L27 loss and its two ledger caps.

This file therefore defines `Wave54L27Inputs`, the Wave-47 block with exactly
those two fields removed, proves that its loss is literally `J.loss`
(`toRatedLeaf_loss`), rebuilds both caps from the retained fields
(`loss_le_exp_ledger`, `loss_le_exp_paper`), and builds `PaperResidualFor54`
directly on the Wave-50 L34 block, together with the Wave-54 endpoint
`serialized_assembled_balancedEnvelopeInfimum_from_wave54Inputs`.

For completeness we also record the stronger observation that the *parent*
record already stores `deuring_count`, `curve_total_le`, `stage_one`,
`curve_budget` and `logFactor_subexp`, so every fine-grained L27 block field is
redundant for the caps (`loss_le_exp_ledger_of_parent`, `ratedLeafOfParent`).

No `sorry`, `admit`, `axiom`, `native_decide`; no loss, probability, count or
class number is set to zero.
-/

noncomputable section

namespace Cogentic.RandomizedL27HurwitzDead

open Filter Real
open scoped BigOperators ENNReal Classical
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
open Cogentic.RandomizedL27ClassNumberTree
open Cogentic.RandomizedL27ConductorTree
open Cogentic.RandomizedL27Deuring
open Cogentic.RandomizedL27Fiber
open Cogentic.RandomizedL27GcdModel
open Cogentic.RandomizedL27Hasse
open Cogentic.RandomizedL27Hurwitz
open Cogentic.RandomizedL27HurwitzAssembly
open Cogentic.RandomizedL27HurwitzDefined
open Cogentic.RandomizedL27KillData
open Cogentic.RandomizedL27KillLaw
open Cogentic.RandomizedL27KillBudgetFinish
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
open Cogentic.RandomizedL30Younis
open Cogentic.RandomizedL34
open Cogentic.RandomizedL34Sub
open Cogentic.RandomizedL34Analytic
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
open Cogentic.RandomizedPaperLeafStatements
open Cogentic.RandomizedPreprocessing
open Cogentic.RandomizedSerializedDriver
open Cogentic.RandomizedUniversalSchedule
open Cogentic.RandomizedWave17Audit
open Cogentic.RandomizedL34NoZeroFree

universe u v

/-! ## 1. The Wave-54 L27 block: the Wave-47 block without `fiber` / `p_ge_four` -/

/-- **The Wave-54 L27 block.**  It is literally the Wave-47 block
`Cogentic.RandomizedL27ConductorTree.Wave47L27DefinedInputs` with the two dead
fields `fiber` and `p_ge_four` removed.

The removed fields fed only `hasseWindowCurveTotal` (the second, unused conjunct
of `DeuringLenstraCounts`), and the parent record already provides that conjunct
as `J.curve_total_le`.  Every other field of Wave 47 is retained verbatim. -/
structure Wave54L27Inputs (J : L27_1SupportInputs) where
  /-- The gcd-exit probability is the concrete singular-curve fraction. -/
  gcdFailCount : ∀ n, J.gcdFail n = singularCurveFraction J.p n
  /-- Number of curves in the no-factor event. -/
  noFac : ℕ → ℕ
  /-- The no-factor probability is the no-factor curve fraction. -/
  noFac_eq : ∀ n, 1 - J.success n =
    (noFac n : ℝ) / (singularCurveTotal J.p n : ℝ)
  /-- Every singular curve produces no factor. -/
  bad_le_noFac : ∀ n, singularCurveCount J.p n ≤ noFac n
  /-- The log-free full-kill point mass is contained in the success mass. -/
  fullKill : FullKillSupportMass J
  /-- The stage-one cutoff satisfies `e ≤ y`. -/
  cutoff : StageOneCutoffExpOne J.y
  /-- The corrected class-number residuals. -/
  residuals : OrderTreeResiduals
  /-- Nondegeneracy fraction `D(p,j) ≥ θp` on the central window. -/
  θ : ℝ
  /-- The nondegeneracy fraction is positive. -/
  θ_pos : 0 < θ
  /-- The Hasse-scale constant is below the Siegel constant at scale `√θ`. -/
  kappa_le : J.κ ≤ (classNumberFormulaConstant * residuals.siegel.l) * Real.sqrt θ
  /-- Smooth orders lie in the central trace window `t² ≤ (4 - θ)p`. -/
  central_trace : CentralTraceWindow J.p J.smooth θ
  /-- The target prime is prime. -/
  p_prime : ∀ n, (J.p n).Prime
  /-- The explicit finite raw equation-count form of Deuring/Waterhouse. -/
  waterhouse_model : ∀ n, WaterhouseWeightedModelCount (J.p n) (p_prime n)
    (hurwitzDefined residuals.classNumber residuals.effectiveWeight)
  /-- The abstract order count dominates the raw finite curve count. -/
  orderCount_dominates_raw : ∀ n j,
    rawCurveOrderCount J.p p_prime n j ≤ J.orderCount n j
  /-- The explicit curve-count and cofactor budget parameters. -/
  budget : L27BudgetSupportInputs J

namespace Wave54L27Inputs

variable {J : L27_1SupportInputs}

/-! ### 1.1 The class-number and Hurwitz half -/

/-- The definitional Hurwitz class number of the retained residual bundle. -/
noncomputable def hurwitz (W : Wave54L27Inputs J) : ℤ → ℝ :=
  hurwitzDefined W.residuals.classNumber W.residuals.effectiveWeight

/-- The Siegel constant `(1/(2π)) l` of the retained Siegel residual. -/
noncomputable def siegelConstant (W : Wave54L27Inputs J) : ℝ :=
  classNumberFormulaConstant * W.residuals.siegel.l

/-- The Siegel constant is positive. -/
theorem siegelConstant_pos (W : Wave54L27Inputs J) : 0 < W.siegelConstant :=
  mul_pos classNumberFormulaConstant_pos W.residuals.siegel.l_pos

/-- **`conductorProduct` is live (formula half).**  The reconstructed Dirichlet
formula is `R.dirichletFormula`, whose proof reads
`R.conductor.weight_pos` (`RandomizedL27HurwitzDefined` lines 536–571). -/
theorem residualDirichletFormula (W : Wave54L27Inputs J) :
    DirichletClassNumberFormula W.residuals.classNumber W.residuals.L1
      W.residuals.toHurwitzDefinedResiduals.effectiveWeight :=
  W.residuals.toHurwitzDefinedResiduals.dirichletFormula

/-- **`conductorProduct` is live (positivity half).**  The effective weight is
positive; the proof reads `R.conductor.geometric` and `R.conductor.weight_pos`
(`RandomizedL27HurwitzDefined.effectiveWeight_pos`). -/
theorem residualWeightPositive (W : Wave54L27Inputs J) :
    UnitWeightPositive W.residuals.toHurwitzDefinedResiduals.effectiveWeight :=
  W.residuals.toHurwitzDefinedResiduals.effectiveWeight_pos

/-- **`conductorProduct` is live (domination half).**  The Hurwitz class number
dominates the weighted order class number; the proof reads
`R.conductor.class_pos` through `OrderClassNumberNonneg` and
`R.conductor.geometric` through `OrderWeightPositive` of the effective weight. -/
theorem residualDominates (W : Wave54L27Inputs J) :
    HurwitzDominatesWeightedClassNumber W.hurwitz W.residuals.classNumber
      W.residuals.toHurwitzDefinedResiduals.effectiveWeight :=
  W.residuals.toHurwitzDefinedResiduals.dominates

/-- **`siegelLower` is live**: the Siegel residual, together with
`conductorProduct` (through the reconstructed class-number data), gives the
trace leaf. -/
theorem siegelLower (W : Wave54L27Inputs J) :
    HurwitzSiegelLowerTrace J.p W.hurwitz W.siegelConstant :=
  Cogentic.RandomizedL27ClassNumber.hurwitzSiegelLowerTrace_of_classNumberFormula
    (p := J.p) (fun n => J.p_pos n)
    W.residualDirichletFormula W.residualWeightPositive W.residualDominates
    W.residuals.siegel.l_pos W.residuals.siegel.l_one_lower

/-- **`central_trace` is live**: the central trace window gives the
discriminant scale. -/
theorem discScale (W : Wave54L27Inputs J) :
    HurwitzDiscriminantScale J.p J.smooth W.θ :=
  Cogentic.RandomizedL27Scale.hurwitzDiscriminantScale_of_centralTraceWindow
    W.central_trace

/-- **`p_prime`, `waterhouse_model`, `orderCount_dominates_raw` and `hurwitz` are
live**: the model count dominated by the order count gives the Deuring count at
the definitional Hurwitz class number. -/
theorem deuringTraceCountLower (W : Wave54L27Inputs J) :
    DeuringTraceCountLower J.p J.orderCount W.hurwitz :=
  Cogentic.RandomizedL27Waterhouse.deuringTraceCountLower_of_dominated_model
    W.p_prime
    (fun n => Cogentic.RandomizedL27Weighted.waterhouseWeighted_of_modelCount
      (W.waterhouse_model n))
    W.orderCount_dominates_raw

/-- The Deuring/Waterhouse trace formula, from the trace-class leaves. -/
theorem deuringTraceFormula (W : Wave54L27Inputs J) :
    DeuringTraceFormula J.p J.smooth J.orderCount W.hurwitz :=
  Cogentic.RandomizedL27Hurwitz.deuringTraceFormula_of_traceClasses
    (Cogentic.RandomizedL27TraceClass.deuringTraceClassLower_traceCountOfOrder_of_lower
      W.deuringTraceCountLower)
    (Cogentic.RandomizedL27TraceClass.orderCountContainsTraceClass_traceCountOfOrder
      J.p J.smooth J.orderCount)
    (fun _ _ hs =>
      Cogentic.RandomizedL27Hurwitz.frobeniusDisc_pos_of_scale
        (fun n => J.p_pos n) W.θ_pos W.discScale hs)

/-- **`θ`, `θ_pos`, `kappa_le`, `central_trace` and `siegelLower` are live**:
they give the Hurwitz class-number lower bound at the Hasse scale. -/
theorem hurwitzClassLower (W : Wave54L27Inputs J) :
    HurwitzClassLower J.p J.smooth W.hurwitz J.κ :=
  Cogentic.RandomizedL27Hurwitz.hurwitzClassLower_of_siegel_trace_scale
    (fun n => J.p_pos n) W.θ_pos W.siegelConstant_pos.le W.kappa_le
    W.siegelLower W.discScale

/-- **The per-order Deuring/Lenstra count** — the only Hurwitz ingredient read by
the L27 ledger cap. -/
theorem deuringSmoothOrderCount (W : Wave54L27Inputs J) :
    DeuringSmoothOrderCount J.p J.smooth J.orderCount J.κ :=
  Cogentic.RandomizedL27Deuring.deuringSmoothOrderCount_of_hurwitz
    W.deuringTraceFormula W.hurwitzClassLower

/-! ### 1.2 The kill-law half -/

/-- The explicit factorial scalar covers every smooth order. -/
theorem scalarCover (W : Wave54L27Inputs J) :
    ∀ n j, J.smooth n j = true →
      j ∣ Cogentic.RandomizedPaperEndpointWave44.factorialScalar J n :=
  Cogentic.RandomizedPaperEndpointWave44.smooth_order_dvd_factorialScalar J

/-- The killed point mass is contained in the success mass, from `fullKill`. -/
theorem success_ge_killed (W : Wave54L27Inputs J) :
    ∀ n,
      J.killedPointMass
        (fun n j => scalarKillCount
          (Cogentic.RandomizedPaperEndpointWave44.factorialScalar J n) j) n ≤
        J.success n * J.CT n := by
  intro n
  rw [J.killedPointMass_scalarCovers
    (Cogentic.RandomizedPaperEndpointWave44.factorialScalar J) W.scalarCover n]
  exact W.fullKill n

/-- **The stage-one success law**, from `fullKill` and `cutoff`. -/
theorem stageOneSuccess (W : Wave54L27Inputs J) :
    StageOneSuccess (smoothFraction J.smooth J.orderCount J.orderTop)
      J.y J.success :=
  J.stageOneSuccess_of_scalarCovers
    (Cogentic.RandomizedPaperEndpointWave44.factorialScalar J)
    W.scalarCover W.success_ge_killed W.cutoff

/-! ### 1.3 The two loss caps, unchanged -/

/-- **The L27.1 ledger cap `loss ≤ exp (-2H)`.**  The `DeuringLenstraCounts`
input is the proved `deuringSmoothOrderCount` together with the parent record's
`curve_total_le`; no `fiber` or `p_ge_four` is used. -/
theorem loss_le_exp_ledger (W : Wave54L27Inputs J) :
    ∀ᶠ n : ℕ in atTop, J.loss n ≤ Real.exp (-(2 : ℝ) * scale n) :=
  J.reduced_ledger_of_stage
    ⟨W.deuringSmoothOrderCount, J.curve_total_le⟩
    W.stageOneSuccess W.budget.curveBudget W.budget.logFactorSubexp

/-- **The manuscript-rate cap `loss ≤ exp (-(cRate/2) · rate)`.** -/
theorem loss_le_exp_paper (W : Wave54L27Inputs J) :
    ∀ᶠ n : ℕ in atTop,
      J.loss n ≤ Real.exp (-((J.cRate / 2) * J.rate n)) :=
  J.reduced_paper_of_stage
    ⟨W.deuringSmoothOrderCount, J.curve_total_le⟩
    W.stageOneSuccess W.budget.curveBudget W.budget.logFactorSubexp

/-! ### 1.4 The literal `RatedLeaf` -/

/-- **The Wave-54 L27 leaf.**  Its loss is the literal ECM deficit `J.loss`, so
it is definitionally the Wave-47 leaf loss. -/
noncomputable def toRatedLeaf (W : Wave54L27Inputs J) : RatedLeaf where
  loss := J.loss
  loss_nonneg := J.loss_nonneg
  rate := J.rate
  c := J.cRate / 2
  c_pos := by
    unfold L27_1SupportInputs.cRate
    linarith [J.κ_pos]
  paper := W.loss_le_exp_paper
  ledger := W.loss_le_exp_ledger

/-- **The loss is unchanged**: the Wave-54 leaf loss is literally `J.loss`. -/
theorem toRatedLeaf_loss (W : Wave54L27Inputs J) (n : ℕ) :
    W.toRatedLeaf.loss n = J.loss n := rfl

/-- The leaf loss is nonnegative. -/
theorem toRatedLeaf_loss_nonneg (W : Wave54L27Inputs J) (n : ℕ) :
    0 ≤ W.toRatedLeaf.loss n :=
  W.toRatedLeaf.loss_nonneg n

/-- **A genuine (nonzero) loss wherever the per-curve failure is nonzero**: the
cofactor has `log₂ ≥ 1`, so the deficit is not set to zero. -/
theorem toRatedLeaf_loss_pos (W : Wave54L27Inputs J) {n : ℕ}
    (h : 0 < J.splitFail n) : 0 < W.toRatedLeaf.loss n := by
  rw [W.toRatedLeaf_loss n]
  have hdef : J.loss n = ((J.cofactor n).log2 : ℝ) * J.splitFail n := rfl
  rw [hdef]
  have h1 : (1 : ℝ) ≤ ((J.cofactor n).log2 : ℝ) := by
    exact_mod_cast Cogentic.RandomizedL27_1Sub.one_le_log2_of_two_le
      (J.cofactor_ge_two n)
  exact mul_pos (lt_of_lt_of_le zero_lt_one h1) h

/-- The ledger slot of the Wave-54 leaf. -/
theorem slot (W : Wave54L27Inputs J) :
    ∀ᶠ n : ℕ in atTop,
      W.toRatedLeaf.loss n ≤ Real.exp (-(2 : ℝ) * scale n) :=
  W.toRatedLeaf.slot

/-! ### 1.5 Comparison with the Wave-47 block -/

/-- **Forget the two dead fields**: every Wave-47 block restricts to a Wave-54
block by dropping `fiber` and `p_ge_four` only. -/
noncomputable def ofWave47
    (W : Cogentic.RandomizedL27ConductorTree.Wave47L27DefinedInputs J) :
    Wave54L27Inputs J where
  gcdFailCount := W.gcdFailCount
  noFac := W.noFac
  noFac_eq := W.noFac_eq
  bad_le_noFac := W.bad_le_noFac
  fullKill := W.fullKill
  cutoff := W.cutoff
  residuals := W.residuals
  θ := W.θ
  θ_pos := W.θ_pos
  kappa_le := W.kappa_le
  central_trace := W.central_trace
  p_prime := W.p_prime
  waterhouse_model := W.waterhouse_model
  orderCount_dominates_raw := W.orderCount_dominates_raw
  budget := W.budget

/-- **The Wave-54 leaf loss is the Wave-47 leaf loss**, definitionally. -/
theorem ofWave47_toRatedLeaf_loss
    (W : Cogentic.RandomizedL27ConductorTree.Wave47L27DefinedInputs J) (n : ℕ) :
    (ofWave47 W).toRatedLeaf.loss n =
      (W.toWave45L27DefinedInputs.toWave41L27Inputs.toRatedLeaf).loss n := rfl

/-- **The ledger cap is unchanged by dropping `fiber` and `p_ge_four`.**
Both caps are stated on the same `J.loss`. -/
theorem ofWave47_loss_le_exp_ledger
    (W : Cogentic.RandomizedL27ConductorTree.Wave47L27DefinedInputs J) :
    ∀ᶠ n : ℕ in atTop, J.loss n ≤ Real.exp (-(2 : ℝ) * scale n) :=
  (ofWave47 W).loss_le_exp_ledger

/-- **The manuscript-rate cap is unchanged by dropping the two dead fields.** -/
theorem ofWave47_loss_le_exp_paper
    (W : Cogentic.RandomizedL27ConductorTree.Wave47L27DefinedInputs J) :
    ∀ᶠ n : ℕ in atTop,
      J.loss n ≤ Real.exp (-((J.cRate / 2) * J.rate n)) :=
  (ofWave47 W).loss_le_exp_paper

end Wave54L27Inputs

/-! ## 2. The parent record already carries the caps

The parent `L27_1SupportInputs` stores `deuring_count : DeuringSmoothOrderCount`,
`curve_total_le : HasseWindowCurveTotal`, `stage_one : StageOneSuccess`,
`curve_budget : CurveBudget` and `logFactor_subexp : LogFactorSubexp` as fields.
Hence the two loss caps and the leaf need **no** fine-grained L27 block at all;
this is the strongest form of the dead-decoration statement. -/

/-- **Both L27 loss caps from the parent record alone**, with no Wave-47/54
block. -/
theorem loss_caps_of_parent (J : L27_1SupportInputs) :
    (∀ᶠ n : ℕ in atTop, J.loss n ≤ Real.exp (-(2 : ℝ) * scale n)) ∧
      (∀ᶠ n : ℕ in atTop,
        J.loss n ≤ Real.exp (-((J.cRate / 2) * J.rate n))) :=
  ⟨J.reduced_ledger_of_stage ⟨J.deuring_count, J.curve_total_le⟩ J.stage_one
      J.curve_budget J.logFactor_subexp,
   J.reduced_paper_of_stage ⟨J.deuring_count, J.curve_total_le⟩ J.stage_one
      J.curve_budget J.logFactor_subexp⟩

/-- The ledger cap from the parent record alone. -/
theorem loss_le_exp_ledger_of_parent (J : L27_1SupportInputs) :
    ∀ᶠ n : ℕ in atTop, J.loss n ≤ Real.exp (-(2 : ℝ) * scale n) :=
  (loss_caps_of_parent J).1

/-- **`fiber` and `p_ge_four` are dead**: the `≤ 4p` Hasse-window total is
already the parent field `J.curve_total_le`, definitionally
`HasseWindowCurveTotal J.p J.orderCount J.orderTop`. -/
theorem hasseWindowCurveTotal_of_parent (J : L27_1SupportInputs) :
    HasseWindowCurveTotal J.p J.orderCount J.orderTop :=
  J.curve_total_le

/-- **The full `DeuringLenstraCounts` bundle from the per-order count and the
parent total**, with no `fiber` and no `p_ge_four`. -/
theorem deuringLenstraCounts_of_smoothCount (J : L27_1SupportInputs)
    (h : DeuringSmoothOrderCount J.p J.smooth J.orderCount J.κ) :
    J.DeuringLenstraCounts :=
  ⟨h, J.curve_total_le⟩

/-- The manuscript-rate cap from the parent record alone. -/
theorem loss_le_exp_paper_of_parent (J : L27_1SupportInputs) :
    ∀ᶠ n : ℕ in atTop,
      J.loss n ≤ Real.exp (-((J.cRate / 2) * J.rate n)) :=
  (loss_caps_of_parent J).2

/-- **The L27 leaf from the parent record alone.**  Its loss is `J.loss`. -/
noncomputable def ratedLeafOfParent (J : L27_1SupportInputs) : RatedLeaf where
  loss := J.loss
  loss_nonneg := J.loss_nonneg
  rate := J.rate
  c := J.cRate / 2
  c_pos := by
    unfold L27_1SupportInputs.cRate
    linarith [J.κ_pos]
  paper := loss_le_exp_paper_of_parent J
  ledger := loss_le_exp_ledger_of_parent J

/-- The parent-only leaf loss is the literal ECM deficit. -/
theorem ratedLeafOfParent_loss (J : L27_1SupportInputs) (n : ℕ) :
    (ratedLeafOfParent J).loss n = J.loss n := rfl

/-! ## 3. The Wave-54 ledger and record, built on Wave 50 -/

/-- **The Wave-54 ledger.**  It is the fully discharged ledger at the honest
Wave-50 L34 block and the Wave-54 L27 leaf. -/
noncomputable def wave54Slots {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_core : Wave54L27Inputs l27_data)
    (l30 : Wave31L30Inputs) (l34 : Wave50L34Inputs K ι N χ)
    (p1 : SubexpPrepassInput) : C5LossSlots :=
  fullyDischargedSlots (paperCertificate line) l19.toL19FullCertificate
    (wave14L20_2Leaf l20_2) l20_4.toSubexpLeaf
    (wave14L21_2Leaf l21.toL21_2LeafData)
    l27_core.toRatedLeaf
    l30.toWave26L30Inputs.toSubexpLeaf (l34.ratedLeaf line)
    (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget)
    (wave14P1Leaf p1)

/-- **The Wave-54 ledger, term by term.**  The L27 slot is the Wave-54 leaf
loss `J.loss`; no slot is dropped. -/
theorem wave54Slots_total_eq {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_core : Wave54L27Inputs l27_data)
    (l30 : Wave31L30Inputs) (l34 : Wave50L34Inputs K ι N χ)
    (p1 : SubexpPrepassInput) (n : ℕ) :
    (wave54Slots line l19 l20_2 l20_4 l21 l27_data l27_core l30 l34 p1).total n =
      (paperCertificate line).toInputs.loss n +
        (l19.toL19FullCertificate).toL19Inputs.poisson.loss n +
        (l19.toL19FullCertificate).toL19Inputs.zeroMode.loss n +
        (l19.toL19FullCertificate).toL19Inputs.thin.loss n +
        (wave14L20_2Leaf l20_2).loss n + l20_4.toSubexpLeaf.loss n +
        (wave14L21_2Leaf l21.toL21_2LeafData).loss n +
        l27_core.toRatedLeaf.loss n +
        l30.toWave26L30Inputs.toSubexpLeaf.loss n +
        (l34.ratedLeaf line).loss n +
        (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget).loss n +
        (wave14P1Leaf p1).loss n := by
  simpa only [wave54Slots] using
    fullyDischargedSlots_total_eq (paperCertificate line)
      l19.toL19FullCertificate (wave14L20_2Leaf l20_2) l20_4.toSubexpLeaf
      (wave14L21_2Leaf l21.toL21_2LeafData) l27_core.toRatedLeaf
      l30.toWave26L30Inputs.toSubexpLeaf (l34.ratedLeaf line)
      (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget)
      (wave14P1Leaf p1) n

/-- **The Wave-54 L27 slot is literally `J.loss`.** -/
theorem wave54Slots_l27_loss_eq {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_core : Wave54L27Inputs l27_data)
    (l30 : Wave31L30Inputs) (l34 : Wave50L34Inputs K ι N χ)
    (p1 : SubexpPrepassInput) (n : ℕ) :
    l27_core.toRatedLeaf.loss n = l27_data.loss n := rfl

/-- **Dropping the two dead fields does not change a single ledger term.**
For every Wave-47 block `W`, the Wave-54 ledger at `ofWave47 W` has the same
total as the Wave-50 ledger at `W`. -/
theorem wave54Slots_eq_wave50Slots {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (W : Cogentic.RandomizedL27ConductorTree.Wave47L27DefinedInputs l27_data)
    (l30 : Wave31L30Inputs) (l34 : Wave50L34Inputs K ι N χ)
    (p1 : SubexpPrepassInput) (n : ℕ) :
    (wave54Slots line l19 l20_2 l20_4 l21 l27_data
        (Wave54L27Inputs.ofWave47 W) l30 l34 p1).total n =
      (wave50Slots line l19 l20_2 l20_4 l21 l27_data W l30 l34 p1).total n := by
  rw [wave54Slots_total_eq, wave50Slots_total_eq]
  rfl

/-- **The Wave-54 combined residual record.**

It is the Wave-50 record with the L27 block replaced by `Wave54L27Inputs`, i.e.
with `fiber` and `p_ge_four` removed.  Everything else — including the Wave-50
L34 block and the C5 adapters — is verbatim. -/
structure PaperResidualFor54 (line : DirichletLZerosOnLine)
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
  /-- **The Wave-54 L27 block: Wave 47 without `fiber` / `p_ge_four`.** -/
  l27_core : Wave54L27Inputs l27_data
  /-- L30 with the sharp count derived. -/
  l30 : Wave31L30Inputs
  /-- **L34 on the Wave-50 block**, with the factorization-free construction. -/
  l34 : Wave50L34Inputs K ι N χ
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
  /-- Adapter: the concrete C5 loss is dominated by the Wave-54 ledger. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave54Slots line l19 l20_2 l20_4 l21 l27_data l27_core
        l30 l34 p1).total n

namespace PaperResidualFor54

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **`PaperResidualFor54 → FullyDischargedInputs` directly.**  The L27 leaf is
the Wave-54 leaf (loss `J.loss`); the L34 leaf is the Wave-50 leaf. -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor54 line K ι N χ E D) : FullyDischargedInputs E D where
  l18_4 := paperCertificate line
  l19 := I.l19.toL19FullCertificate
  l20_2 := wave14L20_2Leaf I.l20_2
  l20_4 := I.l20_4.toSubexpLeaf
  l21_2 := wave14L21_2Leaf I.l21.toL21_2LeafData
  l27_1 := I.l27_core.toRatedLeaf
  l30 := I.l30.toWave26L30Inputs.toSubexpLeaf
  l34 := I.l34.ratedLeaf line
  l4_l25_l36 := wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget
  p1 := wave14P1Leaf I.p1
  c1 := I.c1
  c2 := I.c2
  c3 := I.c3
  c4 := I.c4
  concrete := I.concrete
  concrete_eq := I.concrete_eq
  c5 := I.c5Data.toC5
  loss_le := by
    intro n hN
    simpa only [wave54Slots] using I.loss_le n hN

/-- The direct transport keeps the Wave-54 L27 leaf. -/
theorem toFullyDischargedInputs_l27
    (I : PaperResidualFor54 line K ι N χ E D) :
    I.toFullyDischargedInputs.l27_1 = I.l27_core.toRatedLeaf := rfl

/-- The direct transport keeps the Wave-50 L34 leaf. -/
theorem toFullyDischargedInputs_l34
    (I : PaperResidualFor54 line K ι N χ E D) :
    I.toFullyDischargedInputs.l34 = I.l34.ratedLeaf line := rfl

/-- **The L27 loss of the record is exactly the parent ECM deficit.** -/
theorem l27_loss_eq (I : PaperResidualFor54 line K ι N χ E D) (n : ℕ) :
    I.l27_core.toRatedLeaf.loss n = I.l27_data.loss n := rfl

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor54 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

/-- The honest class-number residual is still `OrderTreeResiduals`. -/
def l27_residuals (I : PaperResidualFor54 line K ι N χ E D) :
    OrderTreeResiduals :=
  I.l27_core.residuals

/-- The conductor residual is still the genuine order-conductor statement. -/
theorem l27_residuals_conductor
    (I : PaperResidualFor54 line K ι N χ E D) :
    ConductorProductResidual I.l27_core.residuals.classNumber
      I.l27_core.residuals.weight I.l27_core.residuals.L1 :=
  I.l27_core.residuals.conductor

/-- **Every Wave-50 record restricts to a Wave-54 record**, with the same
ledger total. -/
noncomputable def ofPaperResidualFor50
    (I : Cogentic.RandomizedL34NoZeroFree.PaperResidualFor50 line K ι N χ E D) :
    PaperResidualFor54 line K ι N χ E D where
  l19 := I.l19
  l20_2 := I.l20_2
  l20_4 := I.l20_4
  l21 := I.l21
  l27_data := I.l27_data
  l27_core := Wave54L27Inputs.ofWave47 I.l27_finish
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
    rw [wave54Slots_eq_wave50Slots]
    exact I.loss_le n hN

/-- The restriction keeps the L27 parent data. -/
theorem ofPaperResidualFor50_l27_data
    (I : Cogentic.RandomizedL34NoZeroFree.PaperResidualFor50 line K ι N χ E D) :
    (ofPaperResidualFor50 I).l27_data = I.l27_data := rfl

end PaperResidualFor54

/-! ## 4. The Wave-54 endpoint -/

/-- **The schedule-indexed form of the Wave-54 record.** -/
abbrev PaperResidualFor54Schedule (line : DirichletLZerosOnLine)
    (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i))
    (E : ∀ _s n, 3 ≤ n → HardEpochData n) (D : ℝ)
    (s : BalancedRationalSchedule) :=
  PaperResidualFor54 line K ι N χ (E s) D

/-- **Wave-54 paper endpoint.**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`,
every balanced-schedule epoch family `E` carrying a `PaperResidualFor54` record,
the kernel driver outputs a permutation of `n.primeFactorsList` with expected
serialized bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

The L27 block is the Wave-47 block without the two dead fields `fiber` and
`p_ge_four`; the L34 block is the factorization-free Wave-50 block. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave54Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor54 line K ι N χ (E s) D) →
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

/-- The field names of the Wave-54 L27 block: the Wave-45/47 list without
`fiber` and `p_ge_four`. -/
def wave54L27FieldNames : List String :=
  ["gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
   "residuals", "θ", "θ_pos", "kappa_le", "central_trace", "p_prime",
   "waterhouse_model", "orderCount_dominates_raw", "budget"]

theorem wave54L27FieldNames_length : wave54L27FieldNames.length = 15 := rfl

/-- **The exact field list is the Wave-45/47 list filtered by the two dead
fields.** -/
theorem wave54L27FieldNames_eq_filter :
    wave54L27FieldNames =
      (Cogentic.RandomizedL27HurwitzDefined.wave45DefinedL27FieldNames.filter
        (fun s => decide (s ≠ "fiber" ∧ s ≠ "p_ge_four"))) := by
  rw [Cogentic.RandomizedL27HurwitzDefined.wave45DefinedL27FieldNames]
  decide

/-- **The two fields removed from the Wave-47 block.** -/
def wave54DeadFieldNames : List String := ["fiber", "p_ge_four"]

theorem wave54DeadFieldNames_exact :
    wave54DeadFieldNames = ["fiber", "p_ge_four"] := rfl

theorem wave54DeadFieldNames_length : wave54DeadFieldNames.length = 2 := rfl

/-- **Neither dead field survives in the Wave-54 block.** -/
theorem wave54_no_dead_fields :
    wave54L27FieldNames.all
      (fun s => decide (s ≠ "fiber" ∧ s ≠ "p_ge_four")) = true := by
  decide

/-- **The audited live fields are all present.** -/
theorem wave54_live_fields_present :
    wave54L27FieldNames.contains "residuals" = true ∧
      wave54L27FieldNames.contains "θ" = true ∧
      wave54L27FieldNames.contains "θ_pos" = true ∧
      wave54L27FieldNames.contains "kappa_le" = true ∧
      wave54L27FieldNames.contains "central_trace" = true ∧
      wave54L27FieldNames.contains "p_prime" = true ∧
      wave54L27FieldNames.contains "waterhouse_model" = true ∧
      wave54L27FieldNames.contains "orderCount_dominates_raw" = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

/-- The exact residual list of the Wave-54 record: the Wave-47 list without
`fiber` and `p_ge_four`. -/
def wave54RemainingFieldNames : List String :=
  Cogentic.RandomizedL27ConductorTree.wave47RemainingFieldNames.filter
    (fun s => decide (s ≠ "fiber" ∧ s ≠ "p_ge_four"))

theorem wave54RemainingFieldNames_length :
    wave54RemainingFieldNames.length = 33 := by
  rw [wave54RemainingFieldNames,
    Cogentic.RandomizedL27ConductorTree.wave47RemainingFieldNames_exact]
  decide

/-- **The removed entries are exactly `fiber` and `p_ge_four`.** -/
theorem wave54RemainingFieldNames_eq_wave47_filter :
    wave54RemainingFieldNames =
      Cogentic.RandomizedL27ConductorTree.wave47RemainingFieldNames.filter
        (fun s => decide (s ≠ "fiber" ∧ s ≠ "p_ge_four")) := rfl

/-- **`fiber` is gone from the Wave-54 residual list.** -/
theorem wave54_no_fiber_residual :
    wave54RemainingFieldNames.contains "fiber" = false := by
  rw [wave54RemainingFieldNames,
    Cogentic.RandomizedL27ConductorTree.wave47RemainingFieldNames_exact]
  decide

/-- **`p_ge_four` is gone from the Wave-54 residual list.** -/
theorem wave54_no_p_ge_four_residual :
    wave54RemainingFieldNames.contains "p_ge_four" = false := by
  rw [wave54RemainingFieldNames,
    Cogentic.RandomizedL27ConductorTree.wave47RemainingFieldNames_exact]
  decide

/-- **Every Wave-47 residual other than the two dead fields survives.** -/
theorem wave54_contains_wave47_except_dead :
    (Cogentic.RandomizedL27ConductorTree.wave47RemainingFieldNames.filter
        (fun s => decide (s ≠ "fiber" ∧ s ≠ "p_ge_four"))).all
      (fun s => wave54RemainingFieldNames.contains s) = true := by
  rw [Cogentic.RandomizedL27ConductorTree.wave47RemainingFieldNames_exact]
  decide

/-- **The live audited residuals survive**: the conductor product and Siegel
lower bound are still genuine residual entries. -/
theorem wave54_live_residuals :
    wave54RemainingFieldNames.contains "conductorProduct" = true ∧
      wave54RemainingFieldNames.contains "siegelLower" = true ∧
      wave54RemainingFieldNames.contains "θ" = true ∧
      wave54RemainingFieldNames.contains "kappa_le" = true ∧
      wave54RemainingFieldNames.contains "central_trace" = true ∧
      wave54RemainingFieldNames.contains "p_prime" = true ∧
      wave54RemainingFieldNames.contains "waterhouse_model" = true ∧
      wave54RemainingFieldNames.contains "orderCount_dominates_raw" = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

/-- **The recorded fields of `PaperResidualFor54` itself.** -/
def wave54FieldNames : List String :=
  ["l19", "l20_2", "l20_4", "l21", "l27_data", "l27_core",
   "l30", "l34", "p1", "c1", "c2", "c3", "c4", "concrete", "concrete_eq",
   "c5Data", "loss_le"]

theorem wave54FieldNames_length : wave54FieldNames.length = 17 := rfl

/-- The record has no `fiber` field of its own. -/
theorem wave54_no_fiber_field :
    wave54FieldNames.contains "fiber" = false := by
  decide

end Cogentic.RandomizedL27HurwitzDead

/-! ## Axiom audit -/

#print axioms Cogentic.RandomizedL27HurwitzDead.Wave54L27Inputs.residualDirichletFormula
#print axioms Cogentic.RandomizedL27HurwitzDead.Wave54L27Inputs.residualWeightPositive
#print axioms Cogentic.RandomizedL27HurwitzDead.Wave54L27Inputs.residualDominates
#print axioms Cogentic.RandomizedL27HurwitzDead.Wave54L27Inputs.siegelLower
#print axioms Cogentic.RandomizedL27HurwitzDead.Wave54L27Inputs.discScale
#print axioms Cogentic.RandomizedL27HurwitzDead.Wave54L27Inputs.deuringTraceCountLower
#print axioms Cogentic.RandomizedL27HurwitzDead.Wave54L27Inputs.hurwitzClassLower
#print axioms Cogentic.RandomizedL27HurwitzDead.Wave54L27Inputs.deuringSmoothOrderCount
#print axioms Cogentic.RandomizedL27HurwitzDead.Wave54L27Inputs.stageOneSuccess
#print axioms Cogentic.RandomizedL27HurwitzDead.Wave54L27Inputs.loss_le_exp_ledger
#print axioms Cogentic.RandomizedL27HurwitzDead.Wave54L27Inputs.loss_le_exp_paper
#print axioms Cogentic.RandomizedL27HurwitzDead.Wave54L27Inputs.toRatedLeaf
#print axioms Cogentic.RandomizedL27HurwitzDead.Wave54L27Inputs.toRatedLeaf_loss
#print axioms Cogentic.RandomizedL27HurwitzDead.Wave54L27Inputs.toRatedLeaf_loss_pos
#print axioms Cogentic.RandomizedL27HurwitzDead.Wave54L27Inputs.ofWave47
#print axioms Cogentic.RandomizedL27HurwitzDead.Wave54L27Inputs.ofWave47_toRatedLeaf_loss
#print axioms Cogentic.RandomizedL27HurwitzDead.loss_caps_of_parent
#print axioms Cogentic.RandomizedL27HurwitzDead.hasseWindowCurveTotal_of_parent
#print axioms Cogentic.RandomizedL27HurwitzDead.deuringLenstraCounts_of_smoothCount
#print axioms Cogentic.RandomizedL27HurwitzDead.ratedLeafOfParent
#print axioms Cogentic.RandomizedL27HurwitzDead.wave54Slots
#print axioms Cogentic.RandomizedL27HurwitzDead.wave54Slots_total_eq
#print axioms Cogentic.RandomizedL27HurwitzDead.wave54Slots_eq_wave50Slots
#print axioms Cogentic.RandomizedL27HurwitzDead.PaperResidualFor54.toFullyDischargedInputs
#print axioms Cogentic.RandomizedL27HurwitzDead.PaperResidualFor54.ofPaperResidualFor50
#print axioms Cogentic.RandomizedL27HurwitzDead.serialized_assembled_balancedEnvelopeInfimum_from_wave54Inputs
#print axioms Cogentic.RandomizedL27HurwitzDead.wave54L27FieldNames_eq_filter
#print axioms Cogentic.RandomizedL27HurwitzDead.wave54RemainingFieldNames_length
#print axioms Cogentic.RandomizedL27HurwitzDead.wave54_no_dead_fields
