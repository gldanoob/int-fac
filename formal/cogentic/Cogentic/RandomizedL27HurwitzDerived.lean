import Cogentic.RandomizedPaperEndpointWave58
import Cogentic.RandomizedL27KappaBudget

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# Wave 60: the L27 Hurwitz block with its scalar fields derived

Wave 58 (`Cogentic.RandomizedPaperEndpointWave58`) still carried the L27 block
`Wave58L27Inputs` with four scalar/geometric fields assumed independently:

* `θ` and `θ_pos` — a positive nondegeneracy fraction;
* `kappa_le` — the Hasse-scale Siegel bound `κ ≤ (c · l) √θ`;
* `hasseSupport` — the support form of Hasse's theorem inside the L27 core.

This file constructs a Wave-60 block in which exactly these fields are derived,
and records precisely what remains.

## What is derived

1. **`θ` and `θ_pos`.**  We do not choose an arbitrary `θ`.  Following
   `Cogentic.RandomizedL27KappaBudget.kappa_le_iff_sq_div_le`, the *exact*
   scalar content of the Siegel field is `(κ/(c·l))² ≤ θ`.  We therefore define

   `θ := (κ / (classNumberFormulaConstant * l))²`.

   Then `θ > 0` (`wave60Theta_pos`) and the Siegel field holds by construction
   (`wave60KappaLe`).  No bound is weakened: the squared form is equivalent to
   `kappa_le` for positive constants.

2. **`hasseSupport`.**  The L27 core is rebuilt without the `hasseSupport`
   field.  In its place we store the classical Hasse interval
   `HasseBound p orderCount` together with `p_prime`.  The support statement is
   then derived by `hasseSupport_of_hasseBound`, using `orderTop_spec` and
   `p ≥ 2` from primality.  Thus the construction never assumes
   `HasseSupport`; it assumes the Hasse interval (the classical theorem) and
   derives support.

## What remains

The smallest genuine inputs of the Wave-60 block are:

* `central_trace : CentralTraceWindow p smooth θ` for the derived `θ` — the
  geometric nondegeneracy of stage-one-smooth traces.  Hasse alone does not
  imply it (`hasseBound_not_imply_hurwitzDiscriminantScale` in
  `Cogentic.RandomizedL27Scale`), so it is kept explicitly.
* `p_prime : ∀ n, (p n).Prime` — the target is a prime.
* `waterhouse_model` — the classical weighted Deuring/Waterhouse trace formula
  in the explicit finite model-count form.
* `orderCount_dominates_raw` — the abstract order count dominates the concrete
  raw curve count.
* `hasseBound : HasseBound p orderCount` — the classical Hasse interval, now
  the input from which `hasseSupport` is derived.

The remaining Wave-58 fields (the gcd/kill block, the order-Picard residual
bundle, the budget block) are passed through unchanged.

We prove that the L27 loss is literally the same `J.loss`, construct
`PaperResidualFor60 → FullyDischargedInputs`, and derive the Wave-60 endpoint
from the Wave-58 endpoint.

No `sorry`, `admit`, `axiom`, `native_decide`, zero count, zero class number or
zero loss is used.
-/

namespace Cogentic.RandomizedL27HurwitzDerived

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
open Cogentic.RandomizedL27KappaBudget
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
open Cogentic.RandomizedPaperEndpointWave58
open Cogentic.RandomizedPaperLeafStatements
open Cogentic.RandomizedPreprocessing
open Cogentic.RandomizedSerializedDriver
open Cogentic.RandomizedUniversalSchedule
open Cogentic.RandomizedWave17Audit
open Cogentic.RandomizedL34NoZeroFree
open Cogentic.RandomizedL30DeadFields
open Cogentic.RandomizedL27HurwitzDead

universe u v

noncomputable section

/-! ## 1. The derived scalar: `θ` from the exact Siegel bridge -/

/-- **The Wave-60 nondegeneracy fraction.**  It is the exact squared scalar
content of the Siegel field,
`(κ / (classNumberFormulaConstant · l))²`.  With this definition the Siegel
inequality `κ ≤ (c · l)√θ` is an identity, not a hypothesis. -/
noncomputable def wave60Theta (J : L27_1SupportInputs)
    (R : OrderPicTreeResiduals) : ℝ :=
  (J.κ / (classNumberFormulaConstant * R.siegel.l)) ^ 2

/-- The derived fraction is positive. -/
theorem wave60Theta_pos (J : L27_1SupportInputs) (R : OrderPicTreeResiduals) :
    0 < wave60Theta J R := by
  unfold wave60Theta
  exact sq_pos_of_ne_zero
    (div_ne_zero J.κ_pos.ne'
      (mul_ne_zero classNumberFormulaConstant_pos.ne' R.siegel.l_pos.ne'))

/-- The derived fraction is nonnegative. -/
theorem wave60Theta_nonneg (J : L27_1SupportInputs) (R : OrderPicTreeResiduals) :
    0 ≤ wave60Theta J R := (wave60Theta_pos J R).le

/-- **The Siegel field is derived.**  `κ ≤ (classNumberFormulaConstant · l)√θ`
holds for the defined `θ`, by the exact scalar bridge. -/
theorem wave60KappaLe (J : L27_1SupportInputs) (R : OrderPicTreeResiduals) :
    J.κ ≤ (classNumberFormulaConstant * R.siegel.l) * Real.sqrt (wave60Theta J R) := by
  have hc : 0 < classNumberFormulaConstant * R.siegel.l :=
    mul_pos classNumberFormulaConstant_pos R.siegel.l_pos
  refine kappa_le_of_sq_div_le hc J.κ_pos.le ?_
  exact le_refl _

/-- The derived `θ` satisfies the assembly's scalar identity in squared form. -/
theorem wave60Theta_sq (J : L27_1SupportInputs) (R : OrderPicTreeResiduals) :
    (J.κ / (classNumberFormulaConstant * R.siegel.l)) ^ 2 = wave60Theta J R := rfl

/-! ## 2. The L27 core with support derived from the Hasse interval -/

/-- **The Wave-60 L27 core.**  It is `L27_1SupportInputs` with the
`hasseSupport` field removed, replaced by the classical Hasse interval
`hasse : HasseBound p orderCount` and the primality of `p`.  All other fields
are verbatim. -/
structure L27_1HasseCore where
  /-- The target prime. -/
  p : ℕ → ℕ
  /-- Stage-one cutoff `y`. -/
  y : ℕ → ℝ
  /-- Stage-one power bound `w ≥ y`. -/
  w : ℕ → ℝ
  /-- Number of independent curves drawn at each node. -/
  curves : ℕ → ℕ
  /-- LP's `ψ₀`. -/
  psi : ℕ → ℝ
  /-- The abstract order count. -/
  orderCount : ℕ → ℕ → ℕ
  /-- An integer upper endpoint of the Hasse window. -/
  orderTop : ℕ → ℕ
  /-- The stage-one smoothness predicate. -/
  smooth : ℕ → ℕ → Bool
  /-- Per-curve success probability. -/
  success : ℕ → ℝ
  /-- The gcd-exit failure probability. -/
  gcdFail : ℕ → ℝ
  /-- Joint failure probability. -/
  jointFail : ℕ → ℝ
  /-- The current cofactor. -/
  cofactor : ℕ → ℕ
  /-- The Deuring constant. -/
  κ : ℝ
  /-- Headroom in the curve-count choice. -/
  η : ℝ
  /-- The target prime is positive. -/
  p_pos : ∀ n, 0 < p n
  /-- The stage-one cutoff exceeds one. -/
  y_gt_one : ∀ n, 1 < y n
  /-- The stage-one power bound dominates the cutoff. -/
  y_le_w : ∀ n, y n ≤ w n
  /-- `ψ₀` is a count. -/
  psi_nonneg : ∀ n, 0 ≤ psi n
  /-- The Deuring constant is positive. -/
  κ_pos : 0 < κ
  /-- The curve-count headroom is positive. -/
  η_pos : 0 < η
  /-- The cofactor has a nontrivial `log₂`. -/
  cofactor_ge_two : ∀ n, 2 ≤ cofactor n
  /-- The integer Hasse endpoint bounds the window. -/
  orderTop_spec : ∀ n, (p n : ℝ) + 1 + 2 * Real.sqrt (p n) ≤ (orderTop n : ℝ)
  /-- There is at least one curve. -/
  curveTotal_pos : ∀ n, 0 < curveTotal orderCount orderTop n
  /-- The Hasse window contains at most `4p` curves. -/
  curve_total_le : ∀ n, curveTotal orderCount orderTop n ≤ 4 * (p n : ℝ)
  /-- The target is a prime. -/
  p_prime : ∀ n, (p n).Prime
  /-- **The Hasse interval**, from which `HasseSupport` is derived. -/
  hasse : HasseBound p orderCount
  /-- A smooth order is actually realised. -/
  smooth_realized : ∀ n j, smooth n j = true → orderCount n j ≠ 0
  /-- A smooth order lies below the stage-one power bound. -/
  smooth_bound : ∀ n j, smooth n j = true → (j : ℝ) ≤ w n
  /-- `ψ₀` counts the smooth orders. -/
  psi_card : ∀ n, psi n ≤ smoothCount smooth orderTop n
  /-- The Deuring/Lenstra per-order count. -/
  deuring_count : ∀ n j, smooth n j = true →
    κ * Real.sqrt (p n) ≤ (orderCount n j : ℝ)
  /-- Stage-one success given a smooth order. -/
  stage_one : StageOneSuccess (smoothFraction smooth orderCount orderTop) y success
  /-- The success probability is at most one. -/
  success_le_one : ∀ n, success n ≤ 1
  /-- The gcd-exit bound. -/
  gcd_exit : GCDExitBound p gcdFail (fun n => 1 - success n)
  /-- Independence of the curve draws. -/
  independence : ∀ n, jointFail n = (1 - success n) ^ curves n
  /-- The paper's curve-count choice. -/
  curve_budget : CurveBudget p y psi curves κ η
  /-- The recursive `log₂` multiplier. -/
  logFactor_subexp : LogFactorSubexp cofactor

namespace L27_1HasseCore

variable (C : L27_1HasseCore)

/-- **The support form of Hasse, derived.**  It is not a field of the core; it
is proved from the Hasse interval, `orderTop_spec`, and primality. -/
theorem hasseSupport : HasseSupport C.orderCount C.orderTop :=
  hasseSupport_of_hasseBound C.hasse (fun n => (C.p_prime n).two_le) C.orderTop_spec

/-- **Rebuild `L27_1SupportInputs`** with the derived support proof. -/
def toSupport : L27_1SupportInputs where
  p := C.p
  y := C.y
  w := C.w
  curves := C.curves
  psi := C.psi
  orderCount := C.orderCount
  orderTop := C.orderTop
  smooth := C.smooth
  success := C.success
  gcdFail := C.gcdFail
  jointFail := C.jointFail
  cofactor := C.cofactor
  κ := C.κ
  η := C.η
  p_pos := C.p_pos
  y_gt_one := C.y_gt_one
  y_le_w := C.y_le_w
  psi_nonneg := C.psi_nonneg
  κ_pos := C.κ_pos
  η_pos := C.η_pos
  cofactor_ge_two := C.cofactor_ge_two
  orderTop_spec := C.orderTop_spec
  curveTotal_pos := C.curveTotal_pos
  curve_total_le := C.curve_total_le
  hasseSupport := C.hasseSupport
  smooth_realized := C.smooth_realized
  smooth_bound := C.smooth_bound
  psi_card := C.psi_card
  deuring_count := C.deuring_count
  stage_one := C.stage_one
  success_le_one := C.success_le_one
  gcd_exit := C.gcd_exit
  independence := C.independence
  curve_budget := C.curve_budget
  logFactor_subexp := C.logFactor_subexp

/-- The rebuilt support record has the original target. -/
theorem toSupport_p : C.toSupport.p = C.p := rfl

/-- The rebuilt support record has the original order count. -/
theorem toSupport_orderCount : C.toSupport.orderCount = C.orderCount := rfl

/-- The rebuilt support record has the derived support field. -/
theorem toSupport_hasseSupport :
    C.toSupport.hasseSupport = C.hasseSupport := rfl

/-- **The loss is the parent ECM deficit**, unchanged by the rebuild. -/
theorem toSupport_loss (n : ℕ) : C.toSupport.loss n =
    ((C.cofactor n).log2 : ℝ) * C.jointFail n := rfl

end L27_1HasseCore

/-! ## 3. The Wave-60 L27 block -/

/-- **The Wave-60 L27 block.**  It is the Wave-58 block with `θ`, `θ_pos` and
`kappa_le` removed (they are derived from `residuals` and `κ`), and with the
underlying support data `L27_1HasseCore` carrying `HasseBound` instead of
`HasseSupport`.  `central_trace` is stated at the derived fraction. -/
structure Wave60L27Inputs (C : L27_1HasseCore) where
  /-- The gcd-exit probability is the concrete singular-curve fraction. -/
  gcdFailCount : ∀ n, C.gcdFail n = singularCurveFraction C.p n
  /-- Number of curves in the no-factor event. -/
  noFac : ℕ → ℕ
  /-- The no-factor probability is the no-factor curve fraction. -/
  noFac_eq : ∀ n, 1 - C.success n =
    (noFac n : ℝ) / (singularCurveTotal C.p n : ℝ)
  /-- Every singular curve produces no factor. -/
  bad_le_noFac : ∀ n, singularCurveCount C.p n ≤ noFac n
  /-- The log-free full-kill point mass is contained in the success mass. -/
  fullKill : FullKillSupportMass C.toSupport
  /-- The stage-one cutoff satisfies `e ≤ y`. -/
  cutoff : StageOneCutoffExpOne C.y
  /-- The decomposed class-number residuals. -/
  residuals : OrderPicTreeResiduals
  /-- Smooth orders lie in the central trace window at the derived fraction. -/
  central_trace : CentralTraceWindow C.p C.smooth (wave60Theta C.toSupport residuals)
  /-- The explicit finite raw equation-count form of Deuring/Waterhouse. -/
  waterhouse_model : ∀ n, WaterhouseWeightedModelCount (C.p n) (C.p_prime n)
    (hurwitzDefined residuals.classNumber residuals.effectiveWeight)
  /-- The abstract order count dominates the raw finite curve count. -/
  orderCount_dominates_raw : ∀ n j,
    rawCurveOrderCount C.p C.p_prime n j ≤ C.orderCount n j
  /-- The explicit curve-count and cofactor budget parameters. -/
  budget : L27BudgetSupportInputs C.toSupport

namespace Wave60L27Inputs

variable {C : L27_1HasseCore}

/-- The underlying support record of the Wave-60 block. -/
def toSupport (W : Wave60L27Inputs C) : L27_1SupportInputs := C.toSupport

/-- **`θ` is derived**, not assumed. -/
noncomputable def theta (W : Wave60L27Inputs C) : ℝ :=
  wave60Theta C.toSupport W.residuals

/-- **`θ > 0` is proved**, not assumed. -/
theorem theta_pos (W : Wave60L27Inputs C) : 0 < W.theta :=
  wave60Theta_pos C.toSupport W.residuals

/-- **The Siegel field is derived**, not assumed. -/
theorem kappa_le (W : Wave60L27Inputs C) :
    C.κ ≤ (classNumberFormulaConstant * W.residuals.siegel.l) *
      Real.sqrt W.theta :=
  wave60KappaLe C.toSupport W.residuals

/-- **`hasseSupport` is derived**, not assumed. -/
theorem hasseSupport (W : Wave60L27Inputs C) :
    HasseSupport C.orderCount C.orderTop :=
  C.hasseSupport

/-- The support field of the rebuilt core is exactly the derived proof. -/
theorem toSupport_hasseSupport (W : Wave60L27Inputs C) :
    C.toSupport.hasseSupport = C.hasseSupport := rfl

/-- **Reassemble the Wave-58 block.**  The three scalar fields are supplied by
`theta`, `theta_pos` and `kappa_le`; every other field is copied. -/
noncomputable def toWave58L27Inputs (W : Wave60L27Inputs C) :
    Wave58L27Inputs C.toSupport where
  gcdFailCount := W.gcdFailCount
  noFac := W.noFac
  noFac_eq := W.noFac_eq
  bad_le_noFac := W.bad_le_noFac
  fullKill := W.fullKill
  cutoff := W.cutoff
  residuals := W.residuals
  θ := W.theta
  θ_pos := W.theta_pos
  kappa_le := W.kappa_le
  central_trace := W.central_trace
  p_prime := C.p_prime
  waterhouse_model := W.waterhouse_model
  orderCount_dominates_raw := W.orderCount_dominates_raw
  budget := W.budget

/-- The Wave-58 block uses the derived fraction. -/
theorem toWave58L27Inputs_theta (W : Wave60L27Inputs C) :
    W.toWave58L27Inputs.θ = W.theta := rfl

/-- The Wave-58 block uses the derived Siegel field. -/
theorem toWave58L27Inputs_kappa_le (W : Wave60L27Inputs C) :
    W.toWave58L27Inputs.kappa_le = W.kappa_le := rfl

/-- The Wave-58 block uses the derived support record. -/
theorem toWave58L27Inputs_support (W : Wave60L27Inputs C) :
    W.toWave58L27Inputs.toWave54L27Inputs.residuals = W.residuals.toOrderTreeResiduals :=
  rfl

/-- **The L27 loss is literally the parent ECM deficit `J.loss`.** -/
theorem toRatedLeaf_loss (W : Wave60L27Inputs C) (n : ℕ) :
    W.toWave58L27Inputs.toRatedLeaf.loss n = C.toSupport.loss n := rfl

/-- The loss is unchanged when written with the core's joint failure. -/
theorem toRatedLeaf_loss_eq (W : Wave60L27Inputs C) (n : ℕ) :
    W.toWave58L27Inputs.toRatedLeaf.loss n =
      ((C.cofactor n).log2 : ℝ) * C.jointFail n := rfl

/-- **The literal `RatedLeaf` of the Wave-60 block.** -/
noncomputable def toRatedLeaf (W : Wave60L27Inputs C) : RatedLeaf :=
  W.toWave58L27Inputs.toRatedLeaf

end Wave60L27Inputs

/-! ## 4. The Wave-60 ledger and combined record -/

/-- **The Wave-60 ledger.**  It is the Wave-58 ledger with the L27 slot supplied
by the Wave-60 block over the support record rebuilt with derived support. -/
noncomputable def wave60Slots (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_core : L27_1HasseCore)
    (l27_finish : Wave60L27Inputs l27_core)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) : C5LossSlots :=
  wave58Slots line l19 l20_2 l20_4 l21 l27_core.toSupport
    l27_finish.toWave58L27Inputs l30 l34 p1

/-- **The Wave-60 ledger total is exactly the Wave-58 ledger total** at the
rebuilt support record and the derived L27 block. -/
theorem wave60Slots_total_eq (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_core : L27_1HasseCore)
    (l27_finish : Wave60L27Inputs l27_core)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) (n : ℕ) :
    (wave60Slots line l19 l20_2 l20_4 l21 l27_core l27_finish l30 l34 p1).total n =
      (wave58Slots line l19 l20_2 l20_4 l21 l27_core.toSupport
        l27_finish.toWave58L27Inputs l30 l34 p1).total n := rfl

/-- **The Wave-60 L27 slot is literally the parent ECM deficit `J.loss`.** -/
theorem wave60Slots_l27_loss_eq {C : L27_1HasseCore}
    (l27_finish : Wave60L27Inputs C) (n : ℕ) :
    l27_finish.toRatedLeaf.loss n = C.toSupport.loss n := rfl

/-- **The Wave-60 combined residual record.**

It is the Wave-58 record with the L27 block replaced by the Wave-60 block and
the support record rebuilt with `hasseSupport` derived from `HasseBound`. -/
structure PaperResidualFor60 (line : DirichletLZerosOnLine)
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
  /-- **The L27 core with support derived from the Hasse interval.** -/
  l27_core : L27_1HasseCore
  /-- **L27 with the scalar fields derived.** -/
  l27_finish : Wave60L27Inputs l27_core
  /-- **L30 with only the H.3 failure data.** -/
  l30 : Wave52L30Inputs
  /-- **L34 specialised to the conductor-3 case.** -/
  l34 : Wave57L34Inputs line K ι N χ
  /-- P1: the explicit `exp (o(H))`-cost prepass. -/
  p1 : SubexpPrepassInput
  /-- C1: the public congruence check. -/
  c1 : C1Inputs E
  /-- C2: conditional hidden-sign uniformity. -/
  c2 : C2Inputs E
  /-- C3: the ideal/actual total-variation budget. -/
  c3 : C3Inputs E
  /-- C4: the expected public-work budget. -/
  c4 : C4Inputs E D
  /-- The concrete epoch family. -/
  concrete : ∀ n, 3 ≤ n → ConcreteEpochData n
  /-- Adapter to the ambient epoch. -/
  concrete_eq : ∀ n (hN : 3 ≤ n), E n hN = (concrete n hN).toHardEpochData
  /-- The C5 data. -/
  c5Data : Wave15C5Data concrete
  /-- Adapter: the C5 loss is dominated by the Wave-60 ledger. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave60Slots line l19 l20_2 l20_4 l21 l27_core l27_finish
        l30 l34 p1).total n

namespace PaperResidualFor60

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **Transport to the Wave-58 record.**  The support record is rebuilt with
the derived `hasseSupport`, and the L27 block is the Wave-58 block with the
derived `θ`, `θ_pos` and `kappa_le`. -/
noncomputable def toPaperResidualFor58
    (I : PaperResidualFor60 line K ι N χ E D) :
    PaperResidualFor58 line K ι N χ E D where
  l19 := I.l19
  l20_2 := I.l20_2
  l20_4 := I.l20_4
  l21 := I.l21
  l27_data := I.l27_core.toSupport
  l27_core := I.l27_finish.toWave58L27Inputs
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
  loss_le := I.loss_le

/-- The transported record uses the rebuilt support. -/
theorem toPaperResidualFor58_l27_data
    (I : PaperResidualFor60 line K ι N χ E D) :
    I.toPaperResidualFor58.l27_data = I.l27_core.toSupport := rfl

/-- The transported record uses the derived Wave-60 block. -/
theorem toPaperResidualFor58_l27_core
    (I : PaperResidualFor60 line K ι N χ E D) :
    I.toPaperResidualFor58.l27_core = I.l27_finish.toWave58L27Inputs := rfl

/-- **`PaperResidualFor60 → FullyDischargedInputs`.** -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor60 line K ι N χ E D) : FullyDischargedInputs E D :=
  I.toPaperResidualFor58.toFullyDischargedInputs

/-- The transport keeps the Wave-60 L27 leaf. -/
theorem toFullyDischargedInputs_l27
    (I : PaperResidualFor60 line K ι N χ E D) :
    I.toFullyDischargedInputs.l27_1 = I.l27_finish.toRatedLeaf := rfl

/-- **The L27 loss of the record is exactly the rebuilt parent ECM deficit.** -/
theorem l27_loss_eq (I : PaperResidualFor60 line K ι N χ E D) (n : ℕ) :
    I.l27_finish.toRatedLeaf.loss n = I.l27_core.toSupport.loss n := rfl

/-- **`hasseSupport` is derived in the record.** -/
theorem l27_hasseSupport (I : PaperResidualFor60 line K ι N χ E D) :
    HasseSupport I.l27_core.orderCount I.l27_core.orderTop :=
  I.l27_core.hasseSupport

/-- **`θ > 0` is derived in the record.** -/
theorem l27_theta_pos (I : PaperResidualFor60 line K ι N χ E D) :
    0 < I.l27_finish.theta :=
  I.l27_finish.theta_pos

/-- **The Siegel field is derived in the record.** -/
theorem l27_kappa_le (I : PaperResidualFor60 line K ι N χ E D) :
    I.l27_core.κ ≤ (classNumberFormulaConstant * I.l27_finish.residuals.siegel.l) *
      Real.sqrt I.l27_finish.theta :=
  I.l27_finish.kappa_le

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor60 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

end PaperResidualFor60

/-! ## 5. The Wave-60 endpoint -/

/-- **Wave-60 paper endpoint.**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`
and every balanced-schedule epoch family `E` carrying a `PaperResidualFor60`
record, the kernel driver outputs a permutation of `n.primeFactorsList` with
expected serialized bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

Relative to Wave 58, the L27 block derives `θ`, `θ_pos` and `kappa_le`, and
derives `hasseSupport` from the Hasse interval. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave60Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor60 line K ι N χ (E s) D) →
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
    serialized_assembled_balancedEnvelopeInfimum_from_wave58Inputs line
  refine ⟨k, sound, ?_⟩
  intro K instK instNF ι instF instDec N instN χ E hI
  exact hmain K ι N χ E fun s D hvalid => (hI s D hvalid).toPaperResidualFor58

/-! ## 6. Residual accounting -/

/-- The fields derived by the Wave-60 construction. -/
def wave60DerivedFieldNames : List String :=
  ["θ", "θ_pos", "kappa_le", "hasseSupport"]

theorem wave60DerivedFieldNames_length : wave60DerivedFieldNames.length = 4 := rfl

/-- **The exact Wave-60 residual list.**  It is the Wave-58 list with the three
derived scalar fields `θ`, `θ_pos`, `kappa_le` removed and `hasseSupport`
replaced by its new input `hasseBound`. -/
def wave60RemainingFieldNames : List String :=
  ["zetaRH", "localCount",
   "orderPicSurjective", "orderRelativePicIndex", "siegelLower",
   "central_trace", "p_prime", "waterhouse_model",
   "orderCount_dominates_raw", "hasseBound",
   "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
   "budgetArithmetic",
   "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"]

theorem wave60RemainingFieldNames_exact :
    wave60RemainingFieldNames =
      ["zetaRH", "localCount",
       "orderPicSurjective", "orderRelativePicIndex", "siegelLower",
       "central_trace", "p_prime", "waterhouse_model",
       "orderCount_dominates_raw", "hasseBound",
       "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
       "budgetArithmetic",
       "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"] := rfl

theorem wave60RemainingFieldNames_length :
    wave60RemainingFieldNames.length = 26 := by
  rw [wave60RemainingFieldNames_exact]
  decide

/-- **The Wave-60 list is the Wave-58 list with the derived fields removed and
`hasseSupport` replaced by `hasseBound`.** -/
theorem wave60RemainingFieldNames_eq_wave58 :
    wave60RemainingFieldNames =
      ((wave58RemainingFieldNames.filter
        (fun s => decide (s ≠ "θ" ∧ s ≠ "θ_pos" ∧ s ≠ "kappa_le"))).map
          (fun s => if s = "hasseSupport" then "hasseBound" else s)) := by
  rw [wave58RemainingFieldNames_exact]
  decide

/-- **The derived fields are absent from the residual list.** -/
theorem wave60_no_derived_residuals :
    wave60RemainingFieldNames.contains "θ" = false ∧
      wave60RemainingFieldNames.contains "θ_pos" = false ∧
      wave60RemainingFieldNames.contains "kappa_le" = false ∧
      wave60RemainingFieldNames.contains "hasseSupport" = false :=
  ⟨by rw [wave60RemainingFieldNames_exact]; decide,
   by rw [wave60RemainingFieldNames_exact]; decide,
   by rw [wave60RemainingFieldNames_exact]; decide,
   by rw [wave60RemainingFieldNames_exact]; decide⟩

/-- **The new input `hasseBound` is present.** -/
theorem wave60_hasseBound_residual :
    wave60RemainingFieldNames.contains "hasseBound" = true := by
  rw [wave60RemainingFieldNames_exact]
  decide

/-- **The four smallest genuine geometric inputs remain explicit.** -/
theorem wave60_genuine_inputs :
    wave60RemainingFieldNames.contains "central_trace" = true ∧
      wave60RemainingFieldNames.contains "p_prime" = true ∧
      wave60RemainingFieldNames.contains "waterhouse_model" = true ∧
      wave60RemainingFieldNames.contains "orderCount_dominates_raw" = true :=
  ⟨by rw [wave60RemainingFieldNames_exact]; decide,
   by rw [wave60RemainingFieldNames_exact]; decide,
   by rw [wave60RemainingFieldNames_exact]; decide,
   by rw [wave60RemainingFieldNames_exact]; decide⟩

end

/-! ## Axiom audit -/

#print axioms Cogentic.RandomizedL27HurwitzDerived.wave60Theta_pos
#print axioms Cogentic.RandomizedL27HurwitzDerived.wave60KappaLe
#print axioms Cogentic.RandomizedL27HurwitzDerived.L27_1HasseCore.hasseSupport
#print axioms Cogentic.RandomizedL27HurwitzDerived.L27_1HasseCore.toSupport
#print axioms Cogentic.RandomizedL27HurwitzDerived.Wave60L27Inputs.theta_pos
#print axioms Cogentic.RandomizedL27HurwitzDerived.Wave60L27Inputs.kappa_le
#print axioms Cogentic.RandomizedL27HurwitzDerived.Wave60L27Inputs.hasseSupport
#print axioms Cogentic.RandomizedL27HurwitzDerived.Wave60L27Inputs.toWave58L27Inputs
#print axioms Cogentic.RandomizedL27HurwitzDerived.Wave60L27Inputs.toRatedLeaf_loss
#print axioms Cogentic.RandomizedL27HurwitzDerived.wave60Slots_total_eq
#print axioms Cogentic.RandomizedL27HurwitzDerived.PaperResidualFor60.toPaperResidualFor58
#print axioms Cogentic.RandomizedL27HurwitzDerived.PaperResidualFor60.toFullyDischargedInputs
#print axioms Cogentic.RandomizedL27HurwitzDerived.serialized_assembled_balancedEnvelopeInfimum_from_wave60Inputs
#print axioms Cogentic.RandomizedL27HurwitzDerived.wave60RemainingFieldNames_eq_wave58

end Cogentic.RandomizedL27HurwitzDerived
