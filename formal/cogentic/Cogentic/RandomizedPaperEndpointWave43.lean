import Cogentic.RandomizedPaperEndpointWave42
import Cogentic.RandomizedL27HurwitzAssembly

/-!
# Wave 43: the Wave-42 endpoint with the Hurwitz block decomposed

Wave 42 still carried the L27.1 elliptic residual as the two opaque entries
`waterhouseTrace` and `hurwitzClassNumber`: the concrete Waterhouse block and the
Hurwitz class-number function were inputs of the record, with the Siegel lower
bound and the discriminant scale as separate fields.

`Cogentic.RandomizedL27HurwitzAssembly` shows that the whole Hurwitz block is
*derived* from a smaller, genuinely classical bundle:

* `classInput : DirichletClassNumberInput hurwitz L1` — the imaginary quadratic
  order class-number formula, positivity of the unit weight and the class
  number, and domination of the weighted class number by the Hurwitz class
  number;
* a uniform positive lower bound `l ≤ L(1, χ_D)` (`l`, `l_pos`,
  `l_one_lower`);
* the nondegeneracy fraction `θ` (`θ`, `θ_pos`) and the Hasse-scale inequality
  `κ ≤ (1/(2π) · l) √θ` (`kappa_le`);
* the central trace window `central_trace`;
* the explicit finite weighted Waterhouse identity `waterhouse_model` and the
  raw-model domination `orderCount_dominates_raw`;
* the `j`-line fibre input `fiber`;
* the small-prime prepass `p_ge_four`.

This file replaces the Wave-42 L27 block by a block with exactly those fields,
together with the scalar-cover kill-law data, the explicit budget arithmetic and
the parent record's `HasseSupport`.  It then *proves* the Wave-41 block
(`Wave41L27Inputs`) from it: the Siegel lower bound, the Deuring/Lenstra counts,
the discriminant scale, the stratification, the Waterhouse identity, the
stage-one success law, both budget fields and the `RatedLeaf` are theorems, not
fields.

The resulting record `PaperResidualFor43` transports to `PaperResidualFor42`,
and yields the endpoint
`serialized_assembled_balancedEnvelopeInfimum_from_wave43Inputs`.

## What moves in the residual list

The Wave-42 entries

* `hurwitzClassNumber`,
* `siegelLower`,
* `waterhouseTrace`

are no longer opaque.  They are replaced by the explicit assembly components
`hurwitz`, `L1`, `classInput`, `l`, `l_pos`, `l_one_lower`, `θ`, `θ_pos`,
`kappa_le`, `central_trace`, `p_prime`, `waterhouse_model`,
`orderCount_dominates_raw`, `fiber`, `p_ge_four`.  The Siegel lower bound is
derived from `classInput` and `l`, so it is not a residual entry.

No `sorry`, `admit`, `axiom`, `native_decide`, and no loss, probability, count,
class number or error is set to zero.
-/

set_option linter.unusedVariables false

noncomputable section

namespace Cogentic.RandomizedPaperEndpointWave43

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
open Cogentic.RandomizedL27Deuring
open Cogentic.RandomizedL27Fiber
open Cogentic.RandomizedL27GcdModel
open Cogentic.RandomizedL27Hasse
open Cogentic.RandomizedL27Hurwitz
open Cogentic.RandomizedL27HurwitzAssembly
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
open Cogentic.RandomizedL34ChebReduction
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
open Cogentic.RandomizedPaperLeafStatements
open Cogentic.RandomizedPreprocessing
open Cogentic.RandomizedSerializedDriver
open Cogentic.RandomizedUniversalSchedule
open Cogentic.RandomizedWave17Audit

universe u v

/-! ## 1. The decomposed L27 block -/

/-- **The Wave-43 L27 block.**  It is the Wave-41 L27 block with the two opaque
Waterhouse entries replaced by the assembly data of
`Cogentic.RandomizedL27HurwitzAssembly`:

* the class-number input `classInput` and the explicit `L`-lower bound
  (`l`, `l_pos`, `l_one_lower`);
* the nondegeneracy fraction `θ` and the Hasse-scale inequality `kappa_le`;
* the central trace window `central_trace`;
* the target being prime, the finite weighted Waterhouse model, and the raw
  order-count domination;
* the `j`-line fibre input `fiber`;
* the small-prime prepass `p_ge_four`.

The scalar-cover kill-law data and the budget arithmetic are retained.  Because
the parent record is Hasse-free, the budget is the support-record mirror
`L27BudgetSupportInputs` of `L27BudgetArithmeticInputs`: it has exactly the same
eight components (`β`, `β_nonneg`, `L`, `L_ge_one`, `y_eq`, `psi_lower`,
`curves_lower`, `cofactor_log_subexp`) and derives the same `CurveBudget` and
`LogFactorSubexp` theorems (see `Cogentic.RandomizedPaperEndpointWave41`).  The
elliptic support statement `HasseSupport` stays in the parent record
`L27_1SupportInputs`; it is not duplicated here.  In particular there is no
`HasseBound`, no `waterhouseTrace`, no `hurwitzClassNumber` and no
`siegelLower` field. -/
structure Wave43L27Inputs (J : L27_1SupportInputs) where
  /-- The paper's singular-curve probability is exactly `1/p`. -/
  gcdFail_eq : ∀ n, J.gcdFail n = 1 / (J.p n : ℝ)
  /-- The no-factor curve count at the singular-curve scale. -/
  noFactorData : PaperNoFactorCurveCount J.p (fun n => 1 - J.success n)
  /-- The stage-one scalar.  On a curve of order `j` it kills `gcd j M` points. -/
  scalarM : ℕ → ℕ
  /-- The killed-point mass is contained in the success mass. -/
  success_ge_killed : ∀ n,
    J.killedPointMass (fun n j => scalarKillCount (scalarM n) j) n ≤
      J.success n * J.CT n
  /-- Every stage-one-smooth order divides the stage-one scalar. -/
  scalarCover : ∀ n j, J.smooth n j = true → j ∣ scalarM n
  /-- The stage-one cutoff satisfies `e ≤ y`. -/
  cutoff : StageOneCutoffExpOne J.y
  /-- The Hurwitz class number `H(-D)`. -/
  hurwitz : ℤ → ℝ
  /-- The quadratic `L`-value `L(1, χ_D)`. -/
  L1 : ℤ → ℝ
  /-- The Dirichlet class-number formula and the arithmetic positivity data. -/
  classInput : DirichletClassNumberInput hurwitz L1
  /-- The uniform lower bound for `L(1, χ_D)`. -/
  l : ℝ
  /-- The `L`-lower bound is positive. -/
  l_pos : 0 < l
  /-- `l` is a lower bound for the quadratic `L`-value on Frobenius
  discriminants. -/
  l_one_lower : ∀ D : ℤ, IsFrobeniusDiscriminant D → l ≤ L1 D
  /-- Nondegeneracy fraction `D(p,j) ≥ θp` on the central window. -/
  θ : ℝ
  /-- The nondegeneracy fraction is positive. -/
  θ_pos : 0 < θ
  /-- The Hasse-scale constant is below the Siegel constant `(1/(2π)) l` at
  scale `√θ`. -/
  kappa_le : J.κ ≤ (classNumberFormulaConstant * l) * Real.sqrt θ
  /-- Smooth orders lie in the central trace window `t² ≤ (4 - θ)p`. -/
  central_trace : CentralTraceWindow J.p J.smooth θ
  /-- The target prime is prime, so the curve model is over a field. -/
  p_prime : ∀ n, (J.p n).Prime
  /-- The explicit finite raw equation-count form of Deuring/Waterhouse. -/
  waterhouse_model : ∀ n,
    WaterhouseWeightedModelCount (J.p n) (p_prime n) hurwitz
  /-- The abstract order count dominates the raw finite curve count. -/
  orderCount_dominates_raw : ∀ n j,
    rawCurveOrderCount J.p p_prime n j ≤ J.orderCount n j
  /-- The `j`-line fibre count. -/
  fiber : JLineFiberInput J.p J.orderCount J.orderTop
  /-- The target prime exceeds the two removed small primes. -/
  p_ge_four : ∀ n, 4 ≤ J.p n
  /-- The explicit curve-count and cofactor budget parameters. -/
  budget : L27BudgetSupportInputs J

namespace Wave43L27Inputs

variable {J : L27_1SupportInputs}

/-! ## 2. The class-number and `L`-value components -/

/-- The lower half of the class-number formula carried by the block. -/
theorem hurwitzFormulaLower (W : Wave43L27Inputs J) :
    HurwitzClassNumberFormulaLower W.hurwitz W.L1 classNumberFormulaConstant :=
  W.classInput.hurwitzFormulaLower

/-- The quadratic `L`-value is positive on Frobenius discriminants. -/
theorem L1_pos (W : Wave43L27Inputs J) :
    ∀ E : ℤ, IsFrobeniusDiscriminant E → 0 < W.L1 E :=
  W.classInput.L1_pos

/-- **The `L`-lower bound is the absence of an exceptional `L(1, χ)` sequence.** -/
theorem noExceptional (W : Wave43L27Inputs J) :
    NoExceptionalLOneSequence W.L1 := by
  have hDL : DirichletLOneInput W.L1 := ⟨W.l, W.l_pos, W.l_one_lower⟩
  exact (dirichletLOneInput_iff_noExceptionalSequence W.L1_pos).mp hDL

/-- The quadratic `L`-value has an explicit uniform positive lower bound. -/
theorem exists_l_one_lower (W : Wave43L27Inputs J) :
    ∃ l : ℝ, DirichletLOneLower W.L1 l :=
  ⟨W.l, W.l_pos, W.l_one_lower⟩

/-- **The Hurwitz class number is positive on Frobenius discriminants.**  It
dominates the positive weighted class number. -/
theorem hurwitz_pos (W : Wave43L27Inputs J) {E : ℤ}
    (hE : IsFrobeniusDiscriminant E) : 0 < W.hurwitz E := by
  have hclass : 0 < W.classInput.classNumber E :=
    W.classInput.classNumber_pos E hE
  have hweight : 0 < W.classInput.weight E :=
    W.classInput.weight_pos E hE
  have hdom : W.classInput.classNumber E / W.classInput.weight E ≤ W.hurwitz E :=
    W.classInput.hurwitz_dominates E hE
  exact lt_of_lt_of_le (div_pos hclass hweight) hdom

/-! ## 3. The Siegel and Deuring fields -/

/-- **The Siegel trace leaf** is derived from the class-number formula and the
uniform `L`-lower bound; it is not a field of the block. -/
theorem siegelLower (W : Wave43L27Inputs J) :
    HurwitzSiegelLowerTrace J.p W.hurwitz (classNumberFormulaConstant * W.l) :=
  hurwitzSiegelLowerTrace_of_classNumberFormula (p := J.p)
    (fun n => J.p_pos n) W.classInput.formula W.classInput.weight_pos
    W.classInput.hurwitz_dominates W.l_pos W.l_one_lower

/-- **The one-sided order-model Deuring/Waterhouse count.** -/
theorem deuringTraceCountLower (W : Wave43L27Inputs J) :
    DeuringTraceCountLower J.p J.orderCount W.hurwitz :=
  deuringTraceCountLower_of_dominated_model W.p_prime
    (fun n => waterhouseWeighted_of_modelCount (W.waterhouse_model n))
    W.orderCount_dominates_raw

/-- The canonical trace fibre attached to the order model. -/
def traceCount (_W : Wave43L27Inputs J) : ℕ → ℤ → ℕ :=
  traceCountOfOrder J.p J.orderCount

/-- **The trace-class form of the Deuring count.** -/
theorem traceClassLower (W : Wave43L27Inputs J) :
    DeuringTraceClassLower J.p W.traceCount W.hurwitz :=
  deuringTraceClassLower_traceCountOfOrder_of_lower W.deuringTraceCountLower

/-- **The order-count containment** of the canonical trace fibre. -/
theorem orderCountContainsTrace (W : Wave43L27Inputs J) :
    OrderCountContainsTraceClass J.p J.smooth J.orderCount W.traceCount :=
  orderCountContainsTraceClass_traceCountOfOrder J.p J.smooth J.orderCount

/-- The trace fibre is nonzero at every positive Frobenius discriminant. -/
theorem orderCount_trace_pos (W : Wave43L27Inputs J) {n : ℕ} {t : ℤ}
    (ht : 0 < traceDisc (J.p n) t) :
    0 < J.orderCount n (traceOrder (J.p n) t) := by
  have hdisc : IsFrobeniusDiscriminant (traceDisc (J.p n) t) :=
    ⟨J.p n, J.p_pos n, t, ht, rfl⟩
  have hh : 0 < W.hurwitz (traceDisc (J.p n) t) := W.hurwitz_pos hdisc
  have hle : W.hurwitz (traceDisc (J.p n) t) ≤
      (J.orderCount n (traceOrder (J.p n) t) : ℝ) :=
    W.deuringTraceCountLower n t ht
  have hposR : (0 : ℝ) < (J.orderCount n (traceOrder (J.p n) t) : ℝ) :=
    lt_of_lt_of_le hh hle
  exact_mod_cast hposR

/-- The canonical trace count is nonzero at every positive Frobenius
discriminant. -/
theorem traceCount_pos (W : Wave43L27Inputs J) {n : ℕ} {t : ℤ}
    (ht : 0 < traceDisc (J.p n) t) : 0 < W.traceCount n t :=
  W.orderCount_trace_pos ht

/-! ## 4. The geometric fields -/

/-- The discriminant scale is derived from the central trace window. -/
theorem discScale (W : Wave43L27Inputs J) :
    HurwitzDiscriminantScale J.p J.smooth W.θ :=
  hurwitzDiscriminantScale_of_centralTraceWindow W.central_trace

/-- The `j`-line stratification is derived from the fibre input. -/
theorem jInvariantStrata (W : Wave43L27Inputs J) :
    JInvariantStratification J.p J.orderCount J.orderTop :=
  jInvariantStratification_of_fiberInput W.fiber

/-- The Siegel constant `(1/(2π)) l` is positive. -/
theorem siegelConstant_pos (W : Wave43L27Inputs J) :
    0 < classNumberFormulaConstant * W.l :=
  mul_pos classNumberFormulaConstant_pos W.l_pos

/-! ## 5. The assembled Waterhouse block -/

/-- **The concrete Waterhouse block** of the parent record, assembled from the
explicit components.  The Siegel lower bound is the derived `siegelLower`, the
weighted Waterhouse identity is the model identity, and the discriminant scale
and stratification are derived from `central_trace` and `fiber`. -/
def toWaterhouseSupport (W : Wave43L27Inputs J) :
    L27WaterhouseSupportInputs J where
  hurwitz := W.hurwitz
  c := classNumberFormulaConstant * W.l
  θ := W.θ
  c_pos := W.siegelConstant_pos
  θ_pos := W.θ_pos
  kappa_le := W.kappa_le
  siegel_lower := W.siegelLower
  disc_scale := W.discScale
  p_prime := W.p_prime
  waterhouse := fun n => waterhouseWeighted_of_modelCount (W.waterhouse_model n)
  orderCount_dominates_raw := W.orderCount_dominates_raw
  j_invariant_strata := W.jInvariantStrata
  p_ge_four := W.p_ge_four

/-- The assembled block has the same Hurwitz class number. -/
theorem toWaterhouseSupport_hurwitz (W : Wave43L27Inputs J) :
    W.toWaterhouseSupport.hurwitz = W.hurwitz := rfl

/-- The assembled Siegel constant is `(1/(2π)) l`. -/
theorem toWaterhouseSupport_c (W : Wave43L27Inputs J) :
    W.toWaterhouseSupport.c = classNumberFormulaConstant * W.l := rfl

/-! ## 6. The kill law and the budget -/

/-- Smooth orders are positive, from the parent's support statement. -/
theorem smooth_order_pos (W : Wave43L27Inputs J) :
    ∀ n j, J.smooth n j = true → 0 < j :=
  fun n j hs => J.smooth_order_pos hs

/-- **The stage-one success law**, derived from the scalar cover. -/
theorem stageOneSuccess (W : Wave43L27Inputs J) :
    StageOneSuccess (smoothFraction J.smooth J.orderCount J.orderTop) J.y J.success :=
  J.stageOneSuccess_of_scalarCovers W.scalarM W.scalarCover W.success_ge_killed
    W.cutoff

/-- **The Deuring/Lenstra counts**, derived from the concrete Waterhouse data. -/
theorem deuringLenstraCounts (W : Wave43L27Inputs J) :
    J.DeuringLenstraCounts :=
  W.toWaterhouseSupport.deuringLenstraCounts

/-- The curve budget, derived from the explicit parameter selection. -/
theorem curveBudget (W : Wave43L27Inputs J) :
    CurveBudget J.p J.y J.psi J.curves J.κ J.η :=
  W.budget.curveBudget

/-- The `log₂` multiplier, derived from the cofactor `o (scale)` bound. -/
theorem logFactorSubexp (W : Wave43L27Inputs J) :
    LogFactorSubexp J.cofactor :=
  W.budget.logFactorSubexp

/-- **The elliptic support residual lives in the parent record.** -/
theorem hasseSupport (W : Wave43L27Inputs J) :
    HasseSupport J.orderCount J.orderTop :=
  J.hasseSupport

/-! ## 7. Reassembly of the Wave-41 block -/

/-- **The assembled Wave-41 L27 block.**  Every field is either one of the
explicit components or the derived `toWaterhouseSupport`; the budget is the
parent budget bundle. -/
noncomputable def toWave41L27Inputs (W : Wave43L27Inputs J) :
    Wave41L27Inputs J where
  gcdFail_eq := W.gcdFail_eq
  noFactorData := W.noFactorData
  scalarM := W.scalarM
  success_ge_killed := W.success_ge_killed
  scalarCover := W.scalarCover
  cutoff := W.cutoff
  waterhouse := W.toWaterhouseSupport
  budget := W.budget

/-- The transport keeps the assembled Waterhouse block. -/
theorem toWave41L27Inputs_waterhouse (W : Wave43L27Inputs J) :
    W.toWave41L27Inputs.waterhouse = W.toWaterhouseSupport := rfl

/-- The transport keeps the kill-law data. -/
theorem toWave41L27Inputs_scalarM (W : Wave43L27Inputs J) :
    W.toWave41L27Inputs.scalarM = W.scalarM := rfl

/-- The transport keeps the budget. -/
theorem toWave41L27Inputs_budget (W : Wave43L27Inputs J) :
    W.toWave41L27Inputs.budget = W.budget := rfl

/-- **The L27.1 ledger cap**, through the Wave-41 block. -/
theorem loss_le_exp_ledger (W : Wave43L27Inputs J) :
    ∀ᶠ n : ℕ in atTop, J.loss n ≤ Real.exp (-(2 : ℝ) * scale n) :=
  W.toWave41L27Inputs.loss_le_exp_ledger

/-- **The manuscript-rate cap**, through the Wave-41 block. -/
theorem loss_le_exp_paper (W : Wave43L27Inputs J) :
    ∀ᶠ n : ℕ in atTop,
      J.loss n ≤ Real.exp (-((J.cRate / 2) * J.rate n)) :=
  W.toWave41L27Inputs.loss_le_exp_paper

/-- The L27.1 `RatedLeaf`. -/
noncomputable def toRatedLeaf (W : Wave43L27Inputs J) : RatedLeaf :=
  W.toWave41L27Inputs.toRatedLeaf

/-- The loss of the leaf is the literal ECM deficit. -/
theorem toRatedLeaf_loss (W : Wave43L27Inputs J) (n : ℕ) :
    W.toRatedLeaf.loss n = J.loss n := rfl

/-- The `C5` slot `exp (-2H)`. -/
theorem slot (W : Wave43L27Inputs J) :
    ∀ᶠ n : ℕ in atTop,
      W.toRatedLeaf.loss n ≤ Real.exp (-(2 : ℝ) * scale n) :=
  W.toRatedLeaf.slot

/-- The two final L27.1 loss caps. -/
theorem reduction (W : Wave43L27Inputs J) :
    J.DeuringLenstraCounts ∧
      (∀ᶠ n : ℕ in atTop, J.loss n ≤ Real.exp (-(2 : ℝ) * scale n)) ∧
      (∀ᶠ n : ℕ in atTop,
        J.loss n ≤ Real.exp (-((J.cRate / 2) * J.rate n))) :=
  W.toWave41L27Inputs.reduction

end Wave43L27Inputs

/-! ## 8. The Wave-43 ledger, record and endpoint -/

/-- **The Wave-43 ledger.**  It is the Wave-42 ledger at the reassembled Wave-41
block. -/
noncomputable def wave43Slots {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_finish : Wave43L27Inputs l27_data)
    (l30 : Wave31L30Inputs) (l34 : Wave39L34CanonicalInputs K ι N χ)
    (p1 : SubexpPrepassInput) : C5LossSlots :=
  wave42Slots line l19 l20_2 l20_4 l21 l27_data l27_finish.toWave41L27Inputs
    l30 l34 p1

/-- The Wave-43 ledger is definitionally the Wave-42 ledger at the reassembled
L27 block. -/
theorem wave43Slots_eq_wave42Slots {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_finish : Wave43L27Inputs l27_data)
    (l30 : Wave31L30Inputs) (l34 : Wave39L34CanonicalInputs K ι N χ)
    (p1 : SubexpPrepassInput) :
    wave43Slots line l19 l20_2 l20_4 l21 l27_data l27_finish l30 l34 p1 =
      wave42Slots line l19 l20_2 l20_4 l21 l27_data
        l27_finish.toWave41L27Inputs l30 l34 p1 := rfl

/-- **The Wave-43 combined residual record.**  It is the Wave-42 record with the
L27 finish block replaced by the decomposed `Wave43L27Inputs`.  All other fields
are copied verbatim. -/
structure PaperResidualFor43 (line : DirichletLZerosOnLine)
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
  /-- The L21.2 analytic input: Riemann hypothesis plus the central short
  interval count. -/
  l21 : Wave27L21Inputs
  /-- **The parent L27.1 ECM data without Hasse**: every `L27_1Inputs` field
  except `hasse`, with `hasseSupport` in its place. -/
  l27_data : L27_1SupportInputs
  /-- **The decomposed L27 block**: scalar-cover kill law, class-number formula,
  explicit `L`-lower bound, central window, Waterhouse model, fibre, budget. -/
  l27_finish : Wave43L27Inputs l27_data
  /-- **L30 with the sharp count derived** from the Buchstab estimate and the
  odd-half parity fraction. -/
  l30 : Wave31L30Inputs
  /-- **L34 at the canonical Chebotarev count**. -/
  l34 : Wave39L34CanonicalInputs K ι N χ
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
  /-- Adapter: the concrete C5 loss is dominated by the Wave-43 ledger. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave43Slots line l19 l20_2 l20_4 l21 l27_data l27_finish
        l30 l34 p1).total n

namespace PaperResidualFor43

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **`PaperResidualFor43 → PaperResidualFor42`**, by reassembling the Wave-41
L27 block. -/
noncomputable def toPaperResidualFor42
    (I : PaperResidualFor43 line K ι N χ E D) :
    PaperResidualFor42 line K ι N χ E D where
  l19 := I.l19
  l20_2 := I.l20_2
  l20_4 := I.l20_4
  l21 := I.l21
  l27_data := I.l27_data
  l27_finish := I.l27_finish.toWave41L27Inputs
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
    simpa only [wave43Slots] using I.loss_le n hN

/-- **`PaperResidualFor43 → FullyDischargedInputs`**, through the Wave-42
record. -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor43 line K ι N χ E D) : FullyDischargedInputs E D :=
  I.toPaperResidualFor42.toFullyDischargedInputs

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor43 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

/-! ### L27: the decomposed block on the record -/

/-- The L27 loss of the Wave-43 record is exactly the actual ECM loss. -/
theorem l27_loss (I : PaperResidualFor43 line K ι N χ E D) (n : ℕ) :
    I.l27_finish.toRatedLeaf.loss n = I.l27_data.loss n := rfl

/-- **The class-number input is an explicit component of the block.** -/
def l27_classInput (I : PaperResidualFor43 line K ι N χ E D) :
    DirichletClassNumberInput I.l27_finish.hurwitz I.l27_finish.L1 :=
  I.l27_finish.classInput

/-- **The `L`-lower bound is an explicit component of the block.** -/
theorem l27_L_lower (I : PaperResidualFor43 line K ι N χ E D) :
    0 < I.l27_finish.l ∧
      ∀ D' : ℤ, IsFrobeniusDiscriminant D' →
        I.l27_finish.l ≤ I.l27_finish.L1 D' :=
  ⟨I.l27_finish.l_pos, I.l27_finish.l_one_lower⟩

/-- **The Waterhouse model is an explicit component of the block.** -/
theorem l27_waterhouse_model (I : PaperResidualFor43 line K ι N χ E D) :
    ∀ n, WaterhouseWeightedModelCount (I.l27_data.p n)
      (I.l27_finish.p_prime n) I.l27_finish.hurwitz :=
  I.l27_finish.waterhouse_model

/-- **The raw order-count domination is an explicit component of the block.** -/
theorem l27_orderCount_dominates_raw
    (I : PaperResidualFor43 line K ι N χ E D) :
    ∀ n j, rawCurveOrderCount I.l27_data.p I.l27_finish.p_prime n j ≤
      I.l27_data.orderCount n j :=
  I.l27_finish.orderCount_dominates_raw

/-- **The `j`-line fibre input is an explicit component of the block.** -/
theorem l27_fiber (I : PaperResidualFor43 line K ι N χ E D) :
    JLineFiberInput I.l27_data.p I.l27_data.orderCount I.l27_data.orderTop :=
  I.l27_finish.fiber

/-- **The central trace window is an explicit component of the block.** -/
theorem l27_central_trace (I : PaperResidualFor43 line K ι N χ E D) :
    CentralTraceWindow I.l27_data.p I.l27_data.smooth I.l27_finish.θ :=
  I.l27_finish.central_trace

/-- **The Siegel lower bound is derived**, not a field of the Wave-43 block. -/
theorem l27_siegel_derived (I : PaperResidualFor43 line K ι N χ E D) :
    HurwitzSiegelLowerTrace I.l27_data.p I.l27_finish.hurwitz
      (classNumberFormulaConstant * I.l27_finish.l) :=
  I.l27_finish.siegelLower

/-- **The Deuring/Lenstra counts are derived**, not stored in the block. -/
theorem l27_deuring (I : PaperResidualFor43 line K ι N χ E D) :
    I.l27_data.DeuringLenstraCounts :=
  I.l27_finish.deuringLenstraCounts

/-- **The L27 curve budget is derived**, not stored in the block. -/
theorem l27_curveBudget (I : PaperResidualFor43 line K ι N χ E D) :
    CurveBudget I.l27_data.p I.l27_data.y I.l27_data.psi I.l27_data.curves
      I.l27_data.κ I.l27_data.η :=
  I.l27_finish.curveBudget

/-- **The L27 `log₂` multiplier is derived**, not stored in the block. -/
theorem l27_logFactorSubexp (I : PaperResidualFor43 line K ι N χ E D) :
    LogFactorSubexp I.l27_data.cofactor :=
  I.l27_finish.logFactorSubexp

/-- **The stage-one success law is derived**, from the scalar cover. -/
theorem l27_stageOne (I : PaperResidualFor43 line K ι N χ E D) :
    StageOneSuccess
      (smoothFraction I.l27_data.smooth I.l27_data.orderCount I.l27_data.orderTop)
      I.l27_data.y I.l27_data.success :=
  I.l27_finish.stageOneSuccess

/-- **Support, not Hasse, is the L27 elliptic residual of the record.** -/
theorem l27_hasseSupport (I : PaperResidualFor43 line K ι N χ E D) :
    HasseSupport I.l27_data.orderCount I.l27_data.orderTop :=
  I.l27_finish.hasseSupport

/-- The two final L27.1 loss caps of the record. -/
theorem l27_reduction (I : PaperResidualFor43 line K ι N χ E D) :
    I.l27_data.DeuringLenstraCounts ∧
      (∀ᶠ n : ℕ in atTop,
        I.l27_data.loss n ≤ Real.exp (-(2 : ℝ) * scale n)) ∧
      (∀ᶠ n : ℕ in atTop,
        I.l27_data.loss n ≤
          Real.exp (-((I.l27_data.cRate / 2) * I.l27_data.rate n))) :=
  I.l27_finish.reduction

/-- **The complete remaining L27 assembly input of the record.**  The class
number input itself is the `def` `l27_classInput`; here we list its four
propositional components together with the explicit `L`-lower bound, the
nondegeneracy fraction and Hasse-scale inequality, the central window, the raw
Waterhouse model, the model domination, the fibre input, the prime bound, the
kill-law data, the support statement and the budget. -/
theorem l27_remaining (I : PaperResidualFor43 line K ι N χ E D) :
    HurwitzClassNumberFormulaLower I.l27_finish.hurwitz I.l27_finish.L1
        classNumberFormulaConstant ∧
      UnitWeightPositive I.l27_finish.classInput.weight ∧
      OrderClassNumberPositive I.l27_finish.classInput.classNumber ∧
      HurwitzDominatesWeightedClassNumber I.l27_finish.hurwitz
        I.l27_finish.classInput.classNumber I.l27_finish.classInput.weight ∧
      0 < I.l27_finish.l ∧
      (∀ D' : ℤ, IsFrobeniusDiscriminant D' →
        I.l27_finish.l ≤ I.l27_finish.L1 D') ∧
      0 < I.l27_finish.θ ∧
      (I.l27_data.κ ≤
        (classNumberFormulaConstant * I.l27_finish.l) *
          Real.sqrt I.l27_finish.θ) ∧
      CentralTraceWindow I.l27_data.p I.l27_data.smooth I.l27_finish.θ ∧
      (∀ n, (I.l27_data.p n).Prime) ∧
      (∀ n, WaterhouseWeightedModelCount (I.l27_data.p n)
        (I.l27_finish.p_prime n) I.l27_finish.hurwitz) ∧
      (∀ n j, rawCurveOrderCount I.l27_data.p I.l27_finish.p_prime n j ≤
        I.l27_data.orderCount n j) ∧
      JLineFiberInput I.l27_data.p I.l27_data.orderCount I.l27_data.orderTop ∧
      (∀ n, 4 ≤ I.l27_data.p n) ∧
      (∀ n,
        I.l27_data.killedPointMass
          (fun n j => scalarKillCount (I.l27_finish.scalarM n) j) n ≤
          I.l27_data.success n * I.l27_data.CT n) ∧
      (∀ n j, I.l27_data.smooth n j = true → j ∣ I.l27_finish.scalarM n) ∧
      HasseSupport I.l27_data.orderCount I.l27_data.orderTop ∧
      CurveBudget I.l27_data.p I.l27_data.y I.l27_data.psi
        I.l27_data.curves I.l27_data.κ I.l27_data.η :=
  ⟨I.l27_finish.classInput.hurwitzFormulaLower,
    I.l27_finish.classInput.weight_pos,
    I.l27_finish.classInput.classNumber_pos,
    I.l27_finish.classInput.hurwitz_dominates,
    I.l27_finish.l_pos,
    I.l27_finish.l_one_lower,
    I.l27_finish.θ_pos,
    I.l27_finish.kappa_le,
    I.l27_finish.central_trace,
    I.l27_finish.p_prime,
    I.l27_finish.waterhouse_model,
    I.l27_finish.orderCount_dominates_raw,
    I.l27_finish.fiber,
    I.l27_finish.p_ge_four,
    I.l27_finish.success_ge_killed,
    I.l27_finish.scalarCover,
    I.l27_data.hasseSupport,
    I.l27_finish.curveBudget⟩

/-! ### L34 and L30: unchanged from Wave 42 -/

/-- The L34 canonical count is the main term. -/
theorem l34_count_canonical (I : PaperResidualFor43 line K ι N χ E D) :
    I.l34.count = mainOf I.l34.liX I.l34.liBeta0 := rfl

/-- The Chebotarev residual is derived. -/
theorem l34_cheb_derived (I : PaperResidualFor43 line K ι N χ E D) :
    ChebotarevResidualInput I.l34.C I.l34.cZ (cutoff I.l34.T) I.l34.degree
      I.l34.count I.l34.liX I.l34.liBeta0 :=
  I.l34.cheb

/-- The L34 loss is exactly the actual probe miss. -/
theorem l34_loss_eq (I : PaperResidualFor43 line K ι N χ E D) (n : ℕ) :
    (I.l34.ratedLeaf line).loss n = I.l34.actualMiss n :=
  I.l34.ratedLeaf_loss_eq line n

/-- **The complete remaining L30 analytic input** is the Buchstab large-prime
estimate together with the odd-half parity fraction. -/
theorem l30_remaining (I : PaperResidualFor43 line K ι N χ E D) :
    BuchstabLargePrimeShortIntervalLower I.l30.counts.c I.l30.counts.p
        I.l30.counts.ε ∧
      CentralOddHalfParity I.l30.counts.θ I.l30.counts.p I.l30.counts.ε :=
  ⟨I.l30.counts.hbuchstab, I.l30.counts.hparity⟩

/-- **The complete remaining L21.2 analytic input** is the Riemann hypothesis
and the central short count. -/
theorem l21_remaining (I : PaperResidualFor43 line K ι N χ E D) :
    RiemannZetaZerosOnLine ∧
      ShortIntervalSmoothCountLower elementaryX elementaryC elementaryX :=
  ⟨I.l21.zetaRH, I.l21.localCount⟩

end PaperResidualFor43

/-! ## 9. Schedule form and the K/E-generic endpoint -/

/-- **The schedule-indexed form of the Wave-43 record.** -/
abbrev PaperResidualFor43Schedule (line : DirichletLZerosOnLine)
    (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i))
    (E : ∀ _s n, 3 ≤ n → HardEpochData n) (D : ℝ)
    (s : BalancedRationalSchedule) :=
  PaperResidualFor43 line K ι N χ (E s) D

/-- **Wave-43 paper endpoint.**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`,
every explicit abelian factorization, and every balanced-schedule epoch family
`E` carrying a `PaperResidualFor43 line K ι N χ (E s) D` record, the kernel
driver outputs a permutation of `n.primeFactorsList` with expected serialized
bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

The L27 block of the record is the decomposed `Wave43L27Inputs`: the
class-number formula, the explicit `L`-lower bound, the central window, the
Waterhouse model and the fibre input replace `hurwitzClassNumber` and
`waterhouseTrace`; the Siegel lower bound, the Deuring/Lenstra counts, the
stage-one law, both budget fields and the `RatedLeaf` are derived. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave43Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor43 line K ι N χ (E s) D) →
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
    serialized_assembled_balancedEnvelopeInfimum_from_wave42Inputs line
  refine ⟨k, sound, ?_⟩
  intro K instK instNF ι instF instDec N instN χ E hI
  exact hmain K ι N χ E fun s D hvalid =>
    (hI s D hvalid).toPaperResidualFor42

/-! ## 10. Residual accounting -/

/-- The field names of `Wave43L27Inputs`, in declaration order: the six
kill-law entries, the fifteen assembly components, and the budget. -/
def wave43L27FieldNames : List String :=
  ["gcdFail_eq", "noFactorData", "scalarM", "success_ge_killed",
   "scalarCover", "cutoff", "hurwitz", "L1", "classInput", "l", "l_pos",
   "l_one_lower", "θ", "θ_pos", "kappa_le", "central_trace", "p_prime",
   "waterhouse_model", "orderCount_dominates_raw", "fiber", "p_ge_four",
   "budget"]

theorem wave43L27FieldNames_length : wave43L27FieldNames.length = 22 := rfl

/-- The fifteen assembly components of the block, in declaration order. -/
def wave43AssemblyFieldNames : List String :=
  ["hurwitz", "L1", "classInput", "l", "l_pos", "l_one_lower", "θ", "θ_pos",
   "kappa_le", "central_trace", "p_prime", "waterhouse_model",
   "orderCount_dominates_raw", "fiber", "p_ge_four"]

theorem wave43AssemblyFieldNames_length : wave43AssemblyFieldNames.length = 15 := rfl

/-- The six explicit kill-law entries. -/
def wave43KillLawFieldNames : List String :=
  ["gcdFail_eq", "noFactorData", "scalarM", "success_ge_killed",
   "scalarCover", "cutoff"]

theorem wave43KillLawFieldNames_length : wave43KillLawFieldNames.length = 6 := rfl

/-- **The block is exactly the kill-law data, the assembly components and the
budget.** -/
theorem wave43L27FieldNames_exact :
    wave43L27FieldNames =
      wave43KillLawFieldNames ++ wave43AssemblyFieldNames ++ ["budget"] := rfl

/-- **The three Wave-42 opaque entries that are decomposed.** -/
def wave43ReplacedNames : List String :=
  ["hurwitzClassNumber", "siegelLower", "waterhouseTrace"]

theorem wave43ReplacedNames_length : wave43ReplacedNames.length = 3 := rfl

/-- The field names of `PaperResidualFor43`; there is no `l18_4` field. -/
def wave43FieldNames : List String :=
  ["l19", "l20_2", "l20_4", "l21", "l27_data", "l27_finish",
   "l30", "l34", "p1", "c1", "c2", "c3", "c4", "concrete", "concrete_eq",
   "c5Data", "loss_le"]

theorem wave43FieldNames_length : wave43FieldNames.length = 17 := rfl

/-- The record carries no L18.4 hypothesis; the certificate is constructed from
the GRH input `line`. -/
theorem wave43_no_l18_4 :
    wave43FieldNames.all (fun s => decide (s ≠ "l18_4")) = true := by
  decide

/-- **The exact Wave-43 residual list.**

Relative to Wave 42, the three entries `hurwitzClassNumber`, `siegelLower` and
`waterhouseTrace` are gone.  `hurwitzClassNumber` and `waterhouseTrace` are
replaced by their assembly components; `siegelLower` is derived from
`classInput` and the explicit `L`-lower bound.  Every other entry is unchanged:
`hasseSupport`, the Wave-31 Buchstab/parity, the Wave-27 `{RH, count}` input,
the scalar-cover kill law, the budget arithmetic, the factorization and the
Wave-38 range arithmetic. -/
def wave43RemainingFieldNames : List String :=
  ["zetaRH", "localCount", "hbuchstab", "hparity",
   "hurwitz", "L1", "classInput", "l", "l_pos", "l_one_lower", "θ", "θ_pos",
   "kappa_le", "central_trace", "p_prime", "waterhouse_model",
   "orderCount_dominates_raw", "fiber", "p_ge_four",
   "hasseSupport",
   "gcdFail_eq", "noFactorData", "scalarM", "success_ge_killed",
   "scalarCover", "cutoff", "budgetArithmetic",
   "factorization", "cZ_pos", "rangeArithmetic",
   "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"]

theorem wave43RemainingFieldNames_exact :
    wave43RemainingFieldNames =
      ["zetaRH", "localCount", "hbuchstab", "hparity",
       "hurwitz", "L1", "classInput", "l", "l_pos", "l_one_lower", "θ", "θ_pos",
       "kappa_le", "central_trace", "p_prime", "waterhouse_model",
       "orderCount_dominates_raw", "fiber", "p_ge_four",
       "hasseSupport",
       "gcdFail_eq", "noFactorData", "scalarM", "success_ge_killed",
       "scalarCover", "cutoff", "budgetArithmetic",
       "factorization", "cZ_pos", "rangeArithmetic",
       "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"] :=
  rfl

theorem wave43RemainingFieldNames_length :
    wave43RemainingFieldNames.length = 39 := rfl

/-- **`waterhouseTrace` is no longer a residual entry.** -/
theorem wave43_no_waterhouseTrace_residual :
    wave43RemainingFieldNames.all (fun s => decide (s ≠ "waterhouseTrace")) = true := by
  decide

/-- **`hurwitzClassNumber` is no longer a residual entry.** -/
theorem wave43_no_hurwitzClassNumber_residual :
    wave43RemainingFieldNames.all
      (fun s => decide (s ≠ "hurwitzClassNumber")) = true := by
  decide

/-- **`siegelLower` is no longer a residual entry**; it is derived. -/
theorem wave43_no_siegelLower_residual :
    wave43RemainingFieldNames.all (fun s => decide (s ≠ "siegelLower")) = true := by
  decide

/-- Every decomposed assembly component is present. -/
theorem wave43_assembly_components_residual :
    wave43RemainingFieldNames.contains "classInput" = true ∧
      wave43RemainingFieldNames.contains "l" = true ∧
      wave43RemainingFieldNames.contains "l_pos" = true ∧
      wave43RemainingFieldNames.contains "l_one_lower" = true ∧
      wave43RemainingFieldNames.contains "θ" = true ∧
      wave43RemainingFieldNames.contains "θ_pos" = true ∧
      wave43RemainingFieldNames.contains "kappa_le" = true ∧
      wave43RemainingFieldNames.contains "central_trace" = true ∧
      wave43RemainingFieldNames.contains "p_prime" = true ∧
      wave43RemainingFieldNames.contains "waterhouse_model" = true ∧
      wave43RemainingFieldNames.contains "orderCount_dominates_raw" = true ∧
      wave43RemainingFieldNames.contains "fiber" = true ∧
      wave43RemainingFieldNames.contains "p_ge_four" = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Every Wave-42 residual entry other than the three decomposed ones remains
in the Wave-43 list.** -/
theorem wave43_contains_wave42_except_replaced :
    (wave42RemainingFieldNames.filter
        (fun s => decide (s ≠ "hurwitzClassNumber" ∧ s ≠ "siegelLower" ∧
          s ≠ "waterhouseTrace"))).all
      (fun s => wave43RemainingFieldNames.contains s) = true := by
  decide

/-- **The Wave-43 list is not obtained by leaving the three opaque names in
place.** -/
theorem wave43_removes_exactly :
    wave42RemainingFieldNames.all
        (fun s => decide (s ≠ "hurwitzClassNumber" ∧ s ≠ "siegelLower" ∧
          s ≠ "waterhouseTrace")) = false ∧
      wave43RemainingFieldNames.all
        (fun s => decide (s ≠ "hurwitzClassNumber" ∧ s ≠ "siegelLower" ∧
          s ≠ "waterhouseTrace")) = true := by
  decide

/-- The support replacement is present. -/
theorem wave43_hasseSupport_residual :
    wave43RemainingFieldNames.contains "hasseSupport" = true := by
  decide

/-- The remaining Chebotarev positivity constant is present. -/
theorem wave43_cZ_pos_residual :
    wave43RemainingFieldNames.contains "cZ_pos" = true := by
  decide

/-- The Wave-31 Buchstab/parity and Wave-27 `{RH, count}` entries remain. -/
theorem wave43_l30_l21_residual :
    wave43RemainingFieldNames.contains "hbuchstab" = true ∧
      wave43RemainingFieldNames.contains "hparity" = true ∧
      wave43RemainingFieldNames.contains "zetaRH" = true ∧
      wave43RemainingFieldNames.contains "localCount" = true :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- The Wave-35 factorization and Wave-38 range arithmetic remain. -/
theorem wave43_L34_residual :
    wave43RemainingFieldNames.contains "factorization" = true ∧
      wave43RemainingFieldNames.contains "rangeArithmetic" = true :=
  ⟨by decide, by decide⟩

/-- The scalar-cover kill-law entries are still explicit. -/
theorem wave43_kill_law_entries :
    wave43RemainingFieldNames.contains "gcdFail_eq" = true ∧
      wave43RemainingFieldNames.contains "noFactorData" = true ∧
      wave43RemainingFieldNames.contains "scalarM" = true ∧
      wave43RemainingFieldNames.contains "success_ge_killed" = true ∧
      wave43RemainingFieldNames.contains "scalarCover" = true ∧
      wave43RemainingFieldNames.contains "cutoff" = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The budget bundle is the replacement residual entry. -/
theorem wave43_budgetArithmetic_residual :
    wave43RemainingFieldNames.contains "budgetArithmetic" = true := by
  decide

/-- **None of the derived L27 entries is a block field.** -/
theorem wave43_no_derived_l27_fields :
    wave43L27FieldNames.all (fun s => decide (s ≠ "siegel_lower")) = true ∧
      wave43L27FieldNames.all (fun s => decide (s ≠ "deuringLenstraCounts")) = true ∧
      wave43L27FieldNames.all (fun s => decide (s ≠ "curveBudget")) = true ∧
      wave43L27FieldNames.all (fun s => decide (s ≠ "logFactorSubexp")) = true ∧
      wave43L27FieldNames.all (fun s => decide (s ≠ "stageOneSuccess")) = true ∧
      wave43L27FieldNames.all (fun s => decide (s ≠ "waterhouseTrace")) = true ∧
      wave43L27FieldNames.all (fun s => decide (s ≠ "hurwitzClassNumber")) = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## 11. Axiom audit -/

#print axioms Wave43L27Inputs.hurwitzFormulaLower
#print axioms Wave43L27Inputs.L1_pos
#print axioms Wave43L27Inputs.noExceptional
#print axioms Wave43L27Inputs.hurwitz_pos
#print axioms Wave43L27Inputs.siegelLower
#print axioms Wave43L27Inputs.deuringTraceCountLower
#print axioms Wave43L27Inputs.traceClassLower
#print axioms Wave43L27Inputs.orderCountContainsTrace
#print axioms Wave43L27Inputs.orderCount_trace_pos
#print axioms Wave43L27Inputs.discScale
#print axioms Wave43L27Inputs.jInvariantStrata
#print axioms Wave43L27Inputs.toWaterhouseSupport
#print axioms Wave43L27Inputs.stageOneSuccess
#print axioms Wave43L27Inputs.deuringLenstraCounts
#print axioms Wave43L27Inputs.curveBudget
#print axioms Wave43L27Inputs.logFactorSubexp
#print axioms Wave43L27Inputs.toWave41L27Inputs
#print axioms Wave43L27Inputs.toRatedLeaf
#print axioms Wave43L27Inputs.reduction
#print axioms wave43Slots
#print axioms wave43Slots_eq_wave42Slots
#print axioms PaperResidualFor43.toPaperResidualFor42
#print axioms PaperResidualFor43.toFullyDischargedInputs
#print axioms PaperResidualFor43.nonempty_fullyDischargedInputs
#print axioms PaperResidualFor43.l27_classInput
#print axioms PaperResidualFor43.l27_L_lower
#print axioms PaperResidualFor43.l27_waterhouse_model
#print axioms PaperResidualFor43.l27_orderCount_dominates_raw
#print axioms PaperResidualFor43.l27_fiber
#print axioms PaperResidualFor43.l27_central_trace
#print axioms PaperResidualFor43.l27_siegel_derived
#print axioms PaperResidualFor43.l27_remaining
#print axioms serialized_assembled_balancedEnvelopeInfimum_from_wave43Inputs
#print axioms wave43RemainingFieldNames_exact
#print axioms wave43_removes_exactly
#print axioms wave43_contains_wave42_except_replaced

end Cogentic.RandomizedPaperEndpointWave43
