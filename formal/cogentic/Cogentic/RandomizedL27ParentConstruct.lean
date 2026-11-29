import Cogentic.RandomizedPaperEndpointWave58

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# Wave 65: constructing the L27 parent from the concrete L4/L27 block

`Cogentic.RandomizedPaperEndpointWave58` and its predecessors take the parent
record `L27_1SupportInputs` as a field of the combined residual record.  That
parent stores, among its many structural fields, the five analytic fields

```
deuring_count, curve_total_le, stage_one, curve_budget, logFactor_subexp
```

as independent hypotheses.  This file removes exactly those five fields from
the parent and *proves* them from the finer construction already present in the
project.

## What is constructed

The concrete L27 construction used here is the one isolated in

* `Cogentic.RandomizedL27Deuring` — the Hurwitz/Waterhouse split and the
  `j`-line stratification;
* `Cogentic.RandomizedL27StageOne` / `RandomizedL27KillLaw` — the stage-one
  scalar cover and the log-free full-kill mass;
* `Cogentic.RandomizedL27BudgetArithmetic` — the paper's explicit
  `y = exp t`, `ψ₀ = √p / exp (βt)`, `#curves = ⌈exp ((β+η)t) L⌉`, and
  `log (cofactor) = o (t)` parameter selection.

`Wave65L27Core` stores only the structural fields of the parent together with
these explicit residual data.  Then `Wave65L27Core.toParent` builds the full
`L27_1SupportInputs`, proving the five fields:

1. `deuring_count` — `deuringSmoothOrderCount_of_hurwitz` from the
   Waterhouse trace formula, the Siegel lower bound, and the discriminant
   scale (`Wave65L27Core.deuringSmoothOrderCount`).
2. `curve_total_le` — `hasseWindowCurveTotal_of_jInvariant` from the `2p + 8`
   `j`-line stratification and the small-prime prepass
   (`Wave65L27Core.hasseWindowCurveTotal`).
3. `stage_one` — the stage-one success law from the scalar cover and the
   log-free kill mass (`Wave65L27Core.stageOneSuccess`).
4. `curve_budget` — `curveBudget_of_parameters` from the explicit paper
   parameters (`Wave65L27Core.curveBudget`).
5. `logFactor_subexp` — `logFactorSubexp_of_cofactor_log` from
   `log (cofactor) = o (scale)` (`Wave65L27Core.logFactorSubexp`).

The remaining fields of `Wave65L27Core` are exactly the explicit residual data
used by the existing reductions; they are listed in
`wave65RemainingFieldNames`.  In particular, the five names above are *not*
fields of the core and are *not* in the residual list.

## The Wave-65 record

`PaperResidualFor65` is the Wave-58 combined record with the parent field
`l27_data` removed.  The parent is the derived definition
`PaperResidualFor65.l27_data I := I.l27_core.toParent`.  The L27 loss is still
the literal ECM deficit

```
J.loss n = ((J.cofactor n).log2 : ℝ) * J.splitFail n,
```

and `toFullyDischargedInputs` uses the parent-only leaf
`Cogentic.RandomizedL27HurwitzDead.ratedLeafOfParent`.  The Wave-65 endpoint is
derived from `serialized_assembled_balancedEnvelopeInfimum_from_fullyDischargedInputs`.

No `sorry`, `admit`, `axiom`, `native_decide`, zero count or zero loss is used.
-/

namespace Cogentic.RandomizedL27ParentConstruct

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

/-! ## 1. Raw point masses on the structural data

The stage-one proof needs the finite smooth/killed point masses.  They are the
same sums as `L27_1SupportInputs.smoothPointMass`, but stated directly on the
structural data so that the parent record can be built without circularity. -/

/-- Total point mass on stage-one-smooth curves. -/
def smoothPointMassRaw (smooth : ℕ → ℕ → Bool) (orderCount : ℕ → ℕ → ℕ)
    (orderTop : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (orderTop n + 1),
    if smooth n j then (j : ℝ) * (orderCount n j : ℝ) else 0

/-- Point mass killed by the stage-one scalar. -/
def killedPointMassRaw (smooth : ℕ → ℕ → Bool) (orderCount : ℕ → ℕ → ℕ)
    (orderTop : ℕ → ℕ) (pointKill : ℕ → ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (orderTop n + 1),
    if smooth n j then (pointKill n j : ℝ) * (orderCount n j : ℝ) else 0

/-- Smooth curve count is at most the smooth point mass, since smooth orders
are positive.  This is the raw form of
`L27_1SupportInputs.smoothCurves_le_pointMass`. -/
theorem smoothCurves_le_smoothPointMassRaw {smooth : ℕ → ℕ → Bool}
    {orderCount : ℕ → ℕ → ℕ} {orderTop : ℕ → ℕ}
    (hpos : ∀ n j, smooth n j = true → 0 < j) (n : ℕ) :
    smoothCurves smooth orderCount orderTop n ≤
      smoothPointMassRaw smooth orderCount orderTop n := by
  unfold smoothCurves smoothPointMassRaw
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : smooth n j = true
  · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hpos n j h
    have hc : (0 : ℝ) ≤ (orderCount n j : ℝ) := Nat.cast_nonneg _
    simp only [h, if_true]
    calc
      (orderCount n j : ℝ) = 1 * (orderCount n j : ℝ) := (one_mul _).symm
      _ ≤ (j : ℝ) * (orderCount n j : ℝ) :=
        mul_le_mul_of_nonneg_right hj1 hc
  · simp [h]

/-- Under the scalar cover the killed mass is the whole smooth point mass.
This is the raw form of `L27_1SupportInputs.killedPointMass_scalarCovers`. -/
theorem killedPointMassRaw_scalarCovers {smooth : ℕ → ℕ → Bool}
    {orderCount : ℕ → ℕ → ℕ} {orderTop : ℕ → ℕ} (M : ℕ → ℕ)
    (hcover : ∀ n j, smooth n j = true → j ∣ M n) (n : ℕ) :
    killedPointMassRaw smooth orderCount orderTop
        (fun n j => scalarKillCount (M n) j) n =
      smoothPointMassRaw smooth orderCount orderTop n := by
  unfold killedPointMassRaw smoothPointMassRaw
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : smooth n j = true
  · simp only [h, if_true]
    rw [scalarKillCount_eq_self_of_dvd (hcover n j h)]
  · simp [h]

/-- The log-free full-kill mass, derived from the scalar kill law. -/
theorem fullKillRaw_of_scalarCovers {smooth : ℕ → ℕ → Bool}
    {orderCount : ℕ → ℕ → ℕ} {orderTop : ℕ → ℕ} {success : ℕ → ℝ}
    (M : ℕ → ℕ)
    (hsuccess : ∀ n,
      killedPointMassRaw smooth orderCount orderTop
          (fun n j => scalarKillCount (M n) j) n ≤
        success n * curveTotal orderCount orderTop n)
    (hcover : ∀ n j, smooth n j = true → j ∣ M n) :
    ∀ n, smoothPointMassRaw smooth orderCount orderTop n ≤
      success n * curveTotal orderCount orderTop n := by
  intro n
  rw [← killedPointMassRaw_scalarCovers M hcover n]
  exact hsuccess n

/-- The stage-one success law from the log-free full-kill mass and the cutoff
`log y ≥ 1`.  This is the raw form of the chain used in
`Cogentic.RandomizedL27StageOne.stageOneSmoothMultiplicative_of_killsAll`. -/
theorem stageOneSuccess_of_fullKillRaw
    {y : ℕ → ℝ} {orderCount : ℕ → ℕ → ℕ} {orderTop : ℕ → ℕ}
    {smooth : ℕ → ℕ → Bool} {success : ℕ → ℝ}
    (hCT : ∀ n, 0 < curveTotal orderCount orderTop n)
    (hlog : ∀ n, 0 < Real.log (y n))
    (hfull : ∀ n, smoothPointMassRaw smooth orderCount orderTop n ≤
      success n * curveTotal orderCount orderTop n)
    (hcut : ∀ n, 1 ≤ Real.log (y n))
    (hpos : ∀ n j, smooth n j = true → 0 < j) :
    StageOneSuccess (smoothFraction smooth orderCount orderTop) y success := by
  intro n
  have hCTn : 0 < curveTotal orderCount orderTop n := hCT n
  have hlogpos : 0 < Real.log (y n) := hlog n
  have hSCnonneg : 0 ≤ smoothCurves smooth orderCount orderTop n := by
    unfold smoothCurves
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  have hSCle : smoothCurves smooth orderCount orderTop n ≤
      success n * curveTotal orderCount orderTop n :=
    (smoothCurves_le_smoothPointMassRaw hpos n).trans (hfull n)
  have hsuccess_nonneg : 0 ≤ success n := by
    have hmul : 0 ≤ success n * curveTotal orderCount orderTop n :=
      hSCnonneg.trans hSCle
    by_contra hneg
    push Not at hneg
    have hnegmul : success n * curveTotal orderCount orderTop n < 0 :=
      mul_neg_of_neg_of_pos hneg hCTn
    linarith
  have hCTle : curveTotal orderCount orderTop n ≤
      Real.log (y n) * curveTotal orderCount orderTop n := by
    calc
      curveTotal orderCount orderTop n =
          1 * curveTotal orderCount orderTop n := (one_mul _).symm
      _ ≤ Real.log (y n) * curveTotal orderCount orderTop n :=
        mul_le_mul_of_nonneg_right (hcut n) hCTn.le
  have hmult : smoothCurves smooth orderCount orderTop n ≤
      success n * Real.log (y n) * curveTotal orderCount orderTop n := by
    calc
      smoothCurves smooth orderCount orderTop n ≤
          success n * curveTotal orderCount orderTop n := hSCle
      _ ≤ success n * (Real.log (y n) * curveTotal orderCount orderTop n) :=
        mul_le_mul_of_nonneg_left hCTle hsuccess_nonneg
      _ = success n * Real.log (y n) * curveTotal orderCount orderTop n := by ring
  change (smoothCurves smooth orderCount orderTop n /
      curveTotal orderCount orderTop n) / Real.log (y n) ≤ success n
  rw [div_le_iff₀ hlogpos, div_le_iff₀ hCTn]
  exact hmult

/-! ## 2. The Wave-65 concrete L27 construction

The five analytic fields of the parent are absent.  The explicit residual data
are the Waterhouse block, the scalar kill data, and the paper budget
parameters. -/

/-- **The Wave-65 L27 core.**  It is `L27_1SupportInputs` with the five
analytic fields

`deuring_count`, `curve_total_le`, `stage_one`, `curve_budget`,
`logFactor_subexp`

removed.  In their place it stores the finer explicit construction data from
which they are proved in `toParent`.

Every remaining analytic entry is a single named paper-level statement already
isolated elsewhere in the project:

* the Waterhouse/Siegel/discriminant/stratification data of
  `Cogentic.RandomizedL27Waterhouse` and `Cogentic.RandomizedL27Deuring`;
* the stage-one scalar cover and kill mass of
  `Cogentic.RandomizedL27StageOne` / `RandomizedL27KillLaw`;
* the explicit curve-count and cofactor parameters of
  `Cogentic.RandomizedL27BudgetArithmetic`. -/
structure Wave65L27Core where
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
  /-- **The Hasse interval**, from which `hasseSupport` is derived. -/
  hasse : HasseBound p orderCount
  /-- A smooth order is actually realised. -/
  smooth_realized : ∀ n j, smooth n j = true → orderCount n j ≠ 0
  /-- A smooth order lies below the stage-one power bound. -/
  smooth_bound : ∀ n j, smooth n j = true → (j : ℝ) ≤ w n
  /-- `ψ₀` counts the smooth orders. -/
  psi_card : ∀ n, psi n ≤ smoothCount smooth orderTop n
  /-- The success probability is at most one. -/
  success_le_one : ∀ n, success n ≤ 1
  /-- The gcd-exit bound. -/
  gcd_exit : GCDExitBound p gcdFail (fun n => 1 - success n)
  /-- Independence of the curve draws. -/
  independence : ∀ n, jointFail n = (1 - success n) ^ curves n
  /- The explicit Waterhouse/Deuring data -/
  /-- The Hurwitz class number `H(-D)`. -/
  hurwitz : ℤ → ℝ
  /-- Siegel constant in `H(-D) ≥ c√D`. -/
  c : ℝ
  /-- Nondegeneracy fraction `D(p,j) ≥ θp` on smooth orders. -/
  θ : ℝ
  /-- The Siegel constant is positive. -/
  c_pos : 0 < c
  /-- The nondegeneracy fraction is positive. -/
  θ_pos : 0 < θ
  /-- The Hasse-scale constant is below the Siegel constant at scale `√θ`. -/
  kappa_le : κ ≤ c * Real.sqrt θ
  /-- Siegel's lower bound on Frobenius-trace discriminants. -/
  siegel_lower : HurwitzSiegelLowerTrace p hurwitz c
  /-- Smooth Frobenius discriminants retain a `θ`-fraction of the Hasse width. -/
  disc_scale : HurwitzDiscriminantScale p smooth θ
  /-- The target prime is prime, so the curve model is over a field. -/
  p_prime : ∀ n, (p n).Prime
  /-- The classical weighted Deuring/Waterhouse trace formula. -/
  waterhouse : ∀ n, WaterhouseWeighted (p n) (p_prime n) hurwitz
  /-- The abstract order count dominates the raw finite curve count. -/
  orderCount_dominates_raw : ∀ n j,
    rawCurveOrderCount p p_prime n j ≤ orderCount n j
  /-- The `j`-line stratification of the curves. -/
  j_invariant_strata : JInvariantStratification p orderCount orderTop
  /-- The target prime exceeds the two removed small primes. -/
  p_ge_four : ∀ n, 4 ≤ p n
  /- The explicit stage-one scalar cover -/
  /-- The stage-one scalar.  On a curve of order `j` it kills `gcd j M` points. -/
  scalarM : ℕ → ℕ
  /-- The killed-point mass is contained in the success mass. -/
  success_ge_killed : ∀ n,
    killedPointMassRaw smooth orderCount orderTop
        (fun n j => scalarKillCount (scalarM n) j) n ≤
      success n * curveTotal orderCount orderTop n
  /-- Every stage-one-smooth order divides the stage-one scalar. -/
  scalarCover : ∀ n j, smooth n j = true → j ∣ scalarM n
  /-- The stage-one cutoff satisfies `e ≤ y`. -/
  cutoff : StageOneCutoffExpOne y
  /- The explicit budget parameters -/
  /-- The paper's `1/(2c)`. -/
  β : ℝ
  /-- Positivity of the smoothness-loss exponent. -/
  β_nonneg : 0 ≤ β
  /-- The polynomial confidence allowance in the curve count. -/
  L : ℕ → ℝ
  /-- The confidence allowance is at least one eventually. -/
  L_ge_one : ∀ᶠ n : ℕ in atTop, 1 ≤ L n
  /-- The stage-one cutoff is `y = exp t`. -/
  y_eq : ∀ n, y n = paperY n
  /-- The L27.1 `p`-power/`Q` lower bound on the smooth-order count. -/
  psi_lower : ∀ n, paperPsi p β n ≤ psi n
  /-- The paper's curve-count selection. -/
  curves_lower : ∀ n, paperCurves β η L n ≤ curves n
  /-- The cofactor's logarithm is `o (scale)`. -/
  cofactor_log_subexp : CofactorLogSubexp cofactor

namespace Wave65L27Core

variable (C : Wave65L27Core)

/-! ### 2.1 The Hasse support, derived from the Hasse interval -/

/-- The support form of Hasse, derived from the Hasse interval, `orderTop_spec`,
and primality. -/
theorem hasseSupport : HasseSupport C.orderCount C.orderTop :=
  hasseSupport_of_hasseBound C.hasse (fun n => (C.p_prime n).two_le)
    C.orderTop_spec

/-- Smooth orders are positive. -/
theorem smooth_order_pos {n j : ℕ} (hs : C.smooth n j = true) : 0 < j :=
  C.hasseSupport.1 n j (C.smooth_realized n j hs)

/-! ### 2.2 `deuring_count`, from the Waterhouse/Hurwitz block -/

/-- The one-sided Deuring trace count, from the weighted formula and model
domination. -/
theorem deuringTraceCountLower :
    Cogentic.RandomizedL27TraceClass.DeuringTraceCountLower C.p C.orderCount
      C.hurwitz :=
  deuringTraceCountLower_of_dominated_model C.p_prime C.waterhouse
    C.orderCount_dominates_raw

/-- The Hurwitz class-number lower bound on smooth orders. -/
theorem hurwitzClassLower :
    HurwitzClassLower C.p C.smooth C.hurwitz C.κ :=
  hurwitzClassLower_of_siegel_trace_scale (fun n => C.p_pos n) C.θ_pos
    C.c_pos.le C.kappa_le C.siegel_lower C.disc_scale

/-- **Field 1: the per-order Deuring/Lenstra count**, constructed from the
Hurwitz/Waterhouse block and the `j`-line data. -/
theorem deuringSmoothOrderCount :
    DeuringSmoothOrderCount C.p C.smooth C.orderCount C.κ := by
  refine deuringSmoothOrderCount_of_hurwitz ?_ C.hurwitzClassLower
  refine deuringTraceFormula_of_traceClasses
    (deuringTraceClassLower_traceCountOfOrder_of_lower C.deuringTraceCountLower)
    (orderCountContainsTraceClass_traceCountOfOrder C.p C.smooth C.orderCount)
    ?_
  intro n j hs
  exact frobeniusDisc_pos_of_scale (fun n => C.p_pos n) C.θ_pos C.disc_scale hs

/-! ### 2.3 `curve_total_le`, from the `j`-line stratification -/

/-- The sharp `2p + 8` total curve count. -/
theorem jInvariantCurveTotal :
    JInvariantCurveTotal C.p C.orderCount C.orderTop :=
  jInvariantCurveTotal_of_stratification C.j_invariant_strata

/-- **Field 2: the paper's `≤ 4p` Hasse-window total**, constructed from the
`2p + 8` stratification and the small-prime prepass. -/
theorem hasseWindowCurveTotal :
    HasseWindowCurveTotal C.p C.orderCount C.orderTop :=
  hasseWindowCurveTotal_of_jInvariant C.jInvariantCurveTotal C.p_ge_four

/-! ### 2.4 `stage_one`, from the scalar cover and the kill mass -/

/-- The log-free full-kill mass, derived from the scalar cover. -/
theorem fullKill :
    ∀ n, smoothPointMassRaw C.smooth C.orderCount C.orderTop n ≤
      C.success n * curveTotal C.orderCount C.orderTop n :=
  fullKillRaw_of_scalarCovers C.scalarM C.success_ge_killed C.scalarCover

/-- **Field 3: the stage-one success law**, constructed from the scalar cover,
the kill mass, and the cutoff `e ≤ y`. -/
theorem stageOneSuccess :
    StageOneSuccess (smoothFraction C.smooth C.orderCount C.orderTop) C.y
      C.success :=
  stageOneSuccess_of_fullKillRaw C.curveTotal_pos
    (fun n => Real.log_pos (C.y_gt_one n)) C.fullKill
    (stageOneCutoffLogGeOne_of_expOne C.cutoff)
    (fun n j hs => C.smooth_order_pos hs)

/-! ### 2.5 `curve_budget` and `logFactor_subexp`, from the budget parameters -/

/-- **Field 4: the paper's curve-count choice**, constructed from the explicit
`y`, `ψ₀`, `#curves` parameters. -/
theorem curveBudget : CurveBudget C.p C.y C.psi C.curves C.κ C.η :=
  curveBudget_of_parameters C.κ_pos C.η_pos C.β_nonneg C.p_pos
    C.y_eq C.psi_lower C.curves_lower C.L_ge_one

/-- **Field 5: the `log₂` multiplier**, constructed from
`log (cofactor) = o (scale)`. -/
theorem logFactorSubexp : LogFactorSubexp C.cofactor :=
  logFactorSubexp_of_cofactor_log C.cofactor_ge_two C.cofactor_log_subexp

/-! ### 2.6 The constructed parent -/

/-- **The constructed `L27_1SupportInputs`.**  All five analytic fields are
proved; the remaining fields are the structural data of `C`. -/
def toParent : L27_1SupportInputs where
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
  curve_total_le := C.hasseWindowCurveTotal
  hasseSupport := C.hasseSupport
  smooth_realized := C.smooth_realized
  smooth_bound := C.smooth_bound
  psi_card := C.psi_card
  deuring_count := C.deuringSmoothOrderCount
  stage_one := C.stageOneSuccess
  success_le_one := C.success_le_one
  gcd_exit := C.gcd_exit
  independence := C.independence
  curve_budget := C.curveBudget
  logFactor_subexp := C.logFactorSubexp

/-- The constructed parent has the same target. -/
theorem toParent_p : C.toParent.p = C.p := rfl

/-- The constructed parent has the same order count. -/
theorem toParent_orderCount : C.toParent.orderCount = C.orderCount := rfl

/-- The constructed parent's `deuring_count` is the proved field. -/
theorem toParent_deuring_count :
    C.toParent.deuring_count = C.deuringSmoothOrderCount := rfl

/-- The constructed parent's `curve_total_le` is the proved field. -/
theorem toParent_curve_total_le :
    C.toParent.curve_total_le = C.hasseWindowCurveTotal := rfl

/-- The constructed parent's `stage_one` is the proved field. -/
theorem toParent_stage_one : C.toParent.stage_one = C.stageOneSuccess := rfl

/-- The constructed parent's `curve_budget` is the proved field. -/
theorem toParent_curve_budget : C.toParent.curve_budget = C.curveBudget := rfl

/-- The constructed parent's `logFactor_subexp` is the proved field. -/
theorem toParent_logFactor_subexp :
    C.toParent.logFactor_subexp = C.logFactorSubexp := rfl

/-- **The parent loss is the literal ECM deficit**: the factor reads only
`cofactor` and `jointFail`, both copied from the core. -/
theorem toParent_loss (n : ℕ) :
    C.toParent.loss n = ((C.cofactor n).log2 : ℝ) * C.jointFail n := rfl

/-- The parent-only `RatedLeaf`.  Its loss is literally `C.toParent.loss`. -/
def toRatedLeaf : RatedLeaf :=
  ratedLeafOfParent C.toParent

/-- The leaf loss is the constructed parent's ECM deficit. -/
theorem toRatedLeaf_loss (n : ℕ) : C.toRatedLeaf.loss n = C.toParent.loss n := rfl

/-- The leaf loss is the core's literal deficit. -/
theorem toRatedLeaf_loss_eq (n : ℕ) :
    C.toRatedLeaf.loss n = ((C.cofactor n).log2 : ℝ) * C.jointFail n := rfl

/-- The leaf's `C5` slot `exp (-2H)`. -/
theorem toRatedLeaf_slot :
    ∀ᶠ n : ℕ in atTop,
      C.toRatedLeaf.loss n ≤ Real.exp (-(2 : ℝ) * scale n) :=
  C.toRatedLeaf.slot

end Wave65L27Core

/-! ## 3. Residual accounting for the Wave-65 core

The five parent fields are proved, so they are absent from the core's residual
list.  The remaining entries are the structural data together with the explicit
Waterhouse, kill-law, and budget residuals. -/

/-- The five parent fields constructed by `Wave65L27Core.toParent`. -/
def wave65DerivedFieldNames : List String :=
  ["deuring_count", "curve_total_le", "stage_one", "curve_budget",
   "logFactor_subexp"]

theorem wave65DerivedFieldNames_length :
    wave65DerivedFieldNames.length = 5 := rfl

/-- **The exact residual list of the Wave-65 core.**  It contains the structural
fields and the explicit Waterhouse/kill/budget data; none of the five derived
fields occurs. -/
def wave65RemainingFieldNames : List String :=
  ["p", "y", "w", "curves", "psi", "orderCount", "orderTop", "smooth",
   "success", "gcdFail", "jointFail", "cofactor", "κ", "η",
   "p_pos", "y_gt_one", "y_le_w", "psi_nonneg", "κ_pos", "η_pos",
   "cofactor_ge_two", "orderTop_spec", "curveTotal_pos", "hasse",
   "smooth_realized", "smooth_bound", "psi_card", "success_le_one",
   "gcd_exit", "independence",
   "hurwitz", "c", "θ", "c_pos", "θ_pos", "kappa_le", "siegel_lower",
   "disc_scale", "p_prime", "waterhouse", "orderCount_dominates_raw",
   "j_invariant_strata", "p_ge_four",
   "scalarM", "success_ge_killed", "scalarCover", "cutoff",
   "β", "β_nonneg", "L", "L_ge_one", "y_eq", "psi_lower", "curves_lower",
   "cofactor_log_subexp"]

theorem wave65RemainingFieldNames_length :
    wave65RemainingFieldNames.length = 55 := rfl

/-- **None of the five constructed fields is a core residual.** -/
theorem wave65_no_derived_residuals :
    wave65RemainingFieldNames.all
      (fun s => decide (s ≠ "deuring_count" ∧ s ≠ "curve_total_le" ∧
        s ≠ "stage_one" ∧ s ≠ "curve_budget" ∧
        s ≠ "logFactor_subexp")) = true := by
  rw [wave65RemainingFieldNames]
  decide

/-- **The Waterhouse block remains explicit.** -/
theorem wave65_waterhouse_residuals :
    wave65RemainingFieldNames.contains "hurwitz" = true ∧
      wave65RemainingFieldNames.contains "siegel_lower" = true ∧
      wave65RemainingFieldNames.contains "disc_scale" = true ∧
      wave65RemainingFieldNames.contains "waterhouse" = true ∧
      wave65RemainingFieldNames.contains "j_invariant_strata" = true ∧
      wave65RemainingFieldNames.contains "p_ge_four" = true :=
  ⟨by rw [wave65RemainingFieldNames]; decide,
   by rw [wave65RemainingFieldNames]; decide,
   by rw [wave65RemainingFieldNames]; decide,
   by rw [wave65RemainingFieldNames]; decide,
   by rw [wave65RemainingFieldNames]; decide,
   by rw [wave65RemainingFieldNames]; decide⟩

/-- **The stage-one scalar data remains explicit.** -/
theorem wave65_stage_residuals :
    wave65RemainingFieldNames.contains "scalarM" = true ∧
      wave65RemainingFieldNames.contains "success_ge_killed" = true ∧
      wave65RemainingFieldNames.contains "scalarCover" = true ∧
      wave65RemainingFieldNames.contains "cutoff" = true :=
  ⟨by rw [wave65RemainingFieldNames]; decide,
   by rw [wave65RemainingFieldNames]; decide,
   by rw [wave65RemainingFieldNames]; decide,
   by rw [wave65RemainingFieldNames]; decide⟩

/-- **The budget parameters remain explicit.** -/
theorem wave65_budget_residuals :
    wave65RemainingFieldNames.contains "β" = true ∧
      wave65RemainingFieldNames.contains "L" = true ∧
      wave65RemainingFieldNames.contains "y_eq" = true ∧
      wave65RemainingFieldNames.contains "psi_lower" = true ∧
      wave65RemainingFieldNames.contains "curves_lower" = true ∧
      wave65RemainingFieldNames.contains "cofactor_log_subexp" = true :=
  ⟨by rw [wave65RemainingFieldNames]; decide,
   by rw [wave65RemainingFieldNames]; decide,
   by rw [wave65RemainingFieldNames]; decide,
   by rw [wave65RemainingFieldNames]; decide,
   by rw [wave65RemainingFieldNames]; decide,
   by rw [wave65RemainingFieldNames]; decide⟩

/-! ## 4. The Wave-65 ledger and combined record -/

/-- **The Wave-65 ledger.**  It is the fully discharged ledger at the parent
constructed by `Wave65L27Core.toParent`. -/
noncomputable def wave65Slots (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_core : Wave65L27Core)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) : C5LossSlots :=
  fullyDischargedSlots (paperCertificate line) l19.toL19FullCertificate
    (wave14L20_2Leaf l20_2) l20_4.toSubexpLeaf
    (wave14L21_2Leaf l21.toL21_2LeafData)
    l27_core.toRatedLeaf l30.toSubexpLeaf (l34.ratedLeaf line)
    (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget)
    (wave14P1Leaf p1)

/-- The Wave-65 ledger is the fully discharged ledger at the constructed leaf. -/
theorem wave65Slots_eq_fullyDischarged (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_core : Wave65L27Core)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) :
    wave65Slots line l19 l20_2 l20_4 l21 l27_core l30 l34 p1 =
      fullyDischargedSlots (paperCertificate line) l19.toL19FullCertificate
        (wave14L20_2Leaf l20_2) l20_4.toSubexpLeaf
        (wave14L21_2Leaf l21.toL21_2LeafData)
        l27_core.toRatedLeaf l30.toSubexpLeaf (l34.ratedLeaf line)
        (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget)
        (wave14P1Leaf p1) := rfl

/-- **The Wave-65 L27 slot is literally the parent ECM deficit.** -/
theorem wave65Slots_l27_loss_eq (l27_core : Wave65L27Core) (n : ℕ) :
    l27_core.toRatedLeaf.loss n = l27_core.toParent.loss n := rfl

/-- **The Wave-65 combined residual record.**

It is the Wave-58 record with the parent field `l27_data` removed.  The parent
is the derived definition `l27_data` below; the L27 block is the constructed
`Wave65L27Core`, and its loss is still `J.loss`. -/
structure PaperResidualFor65 (line : DirichletLZerosOnLine)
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
  /-- **The constructed L27 core: the parent is derived, not stored.** -/
  l27_core : Wave65L27Core
  /-- **L30 with only the H.3 failure data.** -/
  l30 : Wave52L30Inputs
  /-- **L34 specialised to the conductor-3 case, with `cheb` derived.** -/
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
  /-- Adapter: the concrete C5 loss is dominated by the Wave-65 ledger. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave65Slots line l19 l20_2 l20_4 l21 l27_core l30 l34 p1).total n

namespace PaperResidualFor65

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **The derived parent.**  This is a definition, not a field: the five
analytic fields are the proved fields of `Wave65L27Core.toParent`. -/
def l27_data (I : PaperResidualFor65 line K ι N χ E D) : L27_1SupportInputs :=
  I.l27_core.toParent

/-- The derived parent is the constructed one. -/
theorem l27_data_eq (I : PaperResidualFor65 line K ι N χ E D) :
    I.l27_data = I.l27_core.toParent := rfl

/-- **The L27 loss of the record is exactly the parent ECM deficit.** -/
theorem l27_loss_eq (I : PaperResidualFor65 line K ι N χ E D) (n : ℕ) :
    I.l27_core.toRatedLeaf.loss n = I.l27_data.loss n := rfl

/-- The L27 loss is the literal `log₂ (cofactor) · splitFail`. -/
theorem l27_loss_formula (I : PaperResidualFor65 line K ι N χ E D) (n : ℕ) :
    I.l27_data.loss n =
      ((I.l27_core.cofactor n).log2 : ℝ) * I.l27_core.jointFail n := rfl

/-- **The five analytic fields of the derived parent are proved, not assumed.** -/
theorem l27_constructed (I : PaperResidualFor65 line K ι N χ E D) :
    DeuringSmoothOrderCount I.l27_data.p I.l27_data.smooth
        I.l27_data.orderCount I.l27_data.κ ∧
      HasseWindowCurveTotal I.l27_data.p I.l27_data.orderCount
        I.l27_data.orderTop ∧
      StageOneSuccess (smoothFraction I.l27_data.smooth I.l27_data.orderCount
        I.l27_data.orderTop) I.l27_data.y I.l27_data.success ∧
      CurveBudget I.l27_data.p I.l27_data.y I.l27_data.psi
        I.l27_data.curves I.l27_data.κ I.l27_data.η ∧
      LogFactorSubexp I.l27_data.cofactor :=
  ⟨I.l27_core.deuringSmoothOrderCount, I.l27_core.hasseWindowCurveTotal,
    I.l27_core.stageOneSuccess, I.l27_core.curveBudget,
    I.l27_core.logFactorSubexp⟩

/-- **`PaperResidualFor65 → FullyDischargedInputs` directly.**  The L27 leaf is
the constructed parent leaf (loss `J.loss`); no parent record is a field. -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor65 line K ι N χ E D) : FullyDischargedInputs E D where
  l18_4 := paperCertificate line
  l19 := I.l19.toL19FullCertificate
  l20_2 := wave14L20_2Leaf I.l20_2
  l20_4 := I.l20_4.toSubexpLeaf
  l21_2 := wave14L21_2Leaf I.l21.toL21_2LeafData
  l27_1 := I.l27_core.toRatedLeaf
  l30 := I.l30.toSubexpLeaf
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
    simpa only [wave65Slots] using I.loss_le n hN

/-- The direct transport keeps the constructed Wave-65 L27 leaf. -/
theorem toFullyDischargedInputs_l27
    (I : PaperResidualFor65 line K ι N χ E D) :
    I.toFullyDischargedInputs.l27_1 = I.l27_core.toRatedLeaf := rfl

/-- **The transported L27 loss is still the derived parent's `J.loss`.** -/
theorem toFullyDischargedInputs_l27_loss
    (I : PaperResidualFor65 line K ι N χ E D) (n : ℕ) :
    I.toFullyDischargedInputs.l27_1.loss n = I.l27_data.loss n := rfl

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor65 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

/-- **The derived parent has no L27 residual among the five fields.** -/
theorem l27_no_derived_fields_in_core
    (I : PaperResidualFor65 line K ι N χ E D) :
    wave65RemainingFieldNames.all
      (fun s => decide (s ≠ "deuring_count" ∧ s ≠ "curve_total_le" ∧
        s ≠ "stage_one" ∧ s ≠ "curve_budget" ∧
        s ≠ "logFactor_subexp")) = true :=
  wave65_no_derived_residuals

end PaperResidualFor65

/-! ## 5. The Wave-65 endpoint -/

/-- **Wave-65 paper endpoint.**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`
and every balanced-schedule epoch family `E` carrying a `PaperResidualFor65`
record, the kernel driver outputs a permutation of `n.primeFactorsList` with
expected serialized bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

The L27 parent is constructed by `Wave65L27Core.toParent`; the five analytic
fields are proved from the explicit Waterhouse, kill-law, and budget data. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave65Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor65 line K ι N χ (E s) D) →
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

/-! ## Axiom audit -/

#print axioms smoothCurves_le_smoothPointMassRaw
#print axioms killedPointMassRaw_scalarCovers
#print axioms fullKillRaw_of_scalarCovers
#print axioms stageOneSuccess_of_fullKillRaw
#print axioms Wave65L27Core.hasseSupport
#print axioms Wave65L27Core.deuringSmoothOrderCount
#print axioms Wave65L27Core.hasseWindowCurveTotal
#print axioms Wave65L27Core.stageOneSuccess
#print axioms Wave65L27Core.curveBudget
#print axioms Wave65L27Core.logFactorSubexp
#print axioms Wave65L27Core.toParent
#print axioms Wave65L27Core.toParent_loss
#print axioms Wave65L27Core.toRatedLeaf
#print axioms wave65_no_derived_residuals
#print axioms PaperResidualFor65.l27_data
#print axioms PaperResidualFor65.l27_constructed
#print axioms PaperResidualFor65.toFullyDischargedInputs
#print axioms serialized_assembled_balancedEnvelopeInfimum_from_wave65Inputs

end

end Cogentic.RandomizedL27ParentConstruct
