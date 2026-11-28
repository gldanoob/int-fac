import Cogentic.RandomizedL27Hasse
import Cogentic.RandomizedL27KillBudgetFinish
import Cogentic.RandomizedL27BudgetArithmetic
import Cogentic.RandomizedL27TraceClass
import Cogentic.RandomizedL27Hurwitz

/-!
# Wave 41: the L27.1 block with Hasse reduced to support

The Wave-40 L27 block still consumed `L27_1Inputs.hasse`, the numerical Hasse
interval.  `Cogentic.RandomizedL27Hasse` shows that the L27.1 derivation only
ever uses two consequences of that interval:

* positivity of realised orders (`0 < j` when `orderCount n j ≠ 0`);
* the support bound `j ≤ orderTop n` for realised orders.

The bundled statement of these two facts is `HasseSupport orderCount orderTop`.
The concrete fiber model supplies it from `curveOrder_pos` and the stored order
bound, with no point-count theorem (`hasseSupport_of_actualFiberInput`).

This file makes that weakening structural.  It introduces

* `L27_1SupportInputs` — **all** fields of `L27_1Inputs` except `hasse`, with
  `hasseSupport` in its place.  In particular there is no `HasseBound`
  hypothesis anywhere in the record;
* `L27WaterhouseSupportInputs` and `L27BudgetSupportInputs` — the Wave-40
  Waterhouse and budget-arithmetic bundles over the Hasse-free record.  Their
  derived Deuring/Lenstra counts and curve/log budgets are re-proved from the
  raw lemmas (no Hasse is available);
* `Wave41L27Inputs` — the Wave-40 L27 block over `L27_1SupportInputs`, with the
  six explicit kill-law entries, the Waterhouse bundle, the budget bundle and
  `hasseSupport`.  `smooth_order_pos`, the stage-one success law, the
  Deuring/Lenstra counts, both budget fields and the L27.1 `RatedLeaf` are
  theorems, not fields;
* `PaperResidualFor41` — the Wave-39 record with the L27 data and finish block
  replaced by the Hasse-free versions, and the endpoint
  `serialized_assembled_balancedEnvelopeInfimum_from_wave41Inputs`.

Because `L27_1SupportInputs` genuinely lacks `hasse`, the transport to the
Wave-40 record is only available *conditionally*: `toPaperResidualFor40_of_hasse`
takes a `HasseBound` for the L27 data and reconstructs `L27_1Inputs`.  The
Wave-41 endpoint itself goes directly to `FullyDischargedInputs` and never uses
that conditional transport.

No `sorry`, `admit`, `axiom`, `native_decide`, and no loss, probability, count
or error is set to zero.
-/

set_option linter.unusedVariables false

noncomputable section

namespace Cogentic.RandomizedPaperEndpointWave41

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
open Cogentic.RandomizedL27Deuring
open Cogentic.RandomizedL27GcdModel
open Cogentic.RandomizedL27Hasse
open Cogentic.RandomizedL27Hurwitz
open Cogentic.RandomizedL27KillLaw
open Cogentic.RandomizedL27KillBudgetFinish
open Cogentic.RandomizedL27StageOne
open Cogentic.RandomizedL27StageOneFinish
open Cogentic.RandomizedL27TraceClass
open Cogentic.RandomizedL27Waterhouse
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
open Cogentic.RandomizedPaperLeafStatements
open Cogentic.RandomizedPreprocessing
open Cogentic.RandomizedSerializedDriver
open Cogentic.RandomizedUniversalSchedule
open Cogentic.RandomizedWave17Audit

universe u v

/-! ## 1. The L27 core record without `hasse` -/

/-- **The L27.1 data without `HasseBound`.**  Every field of `L27_1Inputs` is
kept verbatim except `hasse`, which is replaced by the genuinely weaker
`HasseSupport`.  No point-count theorem is assumed. -/
structure L27_1SupportInputs where
  /-- The target prime: the least eligible prime factor of the current
  cofactor. -/
  p : ℕ → ℕ
  /-- Stage-one cutoff `y`. -/
  y : ℕ → ℝ
  /-- Stage-one power bound `w ≥ y`. -/
  w : ℕ → ℝ
  /-- Number of independent curves drawn at each node. -/
  curves : ℕ → ℕ
  /-- LP's `ψ₀`: the number of stage-one smooth orders in the Hasse window. -/
  psi : ℕ → ℝ
  /-- Deuring/Lenstra count: the number of curves over `F_p` with exactly `j`
  points. -/
  orderCount : ℕ → ℕ → ℕ
  /-- An integer upper endpoint of the Hasse window. -/
  orderTop : ℕ → ℕ
  /-- The stage-one smoothness predicate on curve orders. -/
  smooth : ℕ → ℕ → Bool
  /-- Per-curve success probability. -/
  success : ℕ → ℝ
  /-- Probability of the bad gcd-exit event (singular curve, no factor). -/
  gcdFail : ℕ → ℝ
  /-- Joint failure probability of the `curves` independent draws. -/
  jointFail : ℕ → ℝ
  /-- The current cofactor whose prime factors are being split recursively. -/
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
  /-- **Support replaces Hasse's theorem.**  Every realised order is positive
  and lies in the integer window. -/
  hasseSupport : HasseSupport orderCount orderTop
  /-- A smooth order is actually realised by a curve. -/
  smooth_realized : ∀ n j, smooth n j = true → orderCount n j ≠ 0
  /-- A smooth order lies below the stage-one power bound. -/
  smooth_bound : ∀ n j, smooth n j = true → (j : ℝ) ≤ w n
  /-- `ψ₀` counts the smooth orders of the window. -/
  psi_card : ∀ n, psi n ≤ smoothCount smooth orderTop n
  /-- **Deuring/Lenstra count** (LP §7): each smooth order is realised by at
  least `κ√p` curves. -/
  deuring_count : ∀ n j, smooth n j = true →
    κ * Real.sqrt (p n) ≤ (orderCount n j : ℝ)
  /-- **Stage-one success given a smooth order** (LP §7). -/
  stage_one : StageOneSuccess (smoothFraction smooth orderCount orderTop) y success
  /-- The success probability is at most one. -/
  success_le_one : ∀ n, success n ≤ 1
  /-- **Curves over `Z/nZ`, gcd exits** (LP §7, Lemma 7.2). -/
  gcd_exit : GCDExitBound p gcdFail (fun n => 1 - success n)
  /-- Independence of the curve draws. -/
  independence : ∀ n, jointFail n = (1 - success n) ^ curves n
  /-- **Curve-count choice** (the paper's parameter selection). -/
  curve_budget : CurveBudget p y psi curves κ η
  /-- **L27.2 multiplier**: `log₂ (cofactor)` is subexponential. -/
  logFactor_subexp : LogFactorSubexp cofactor

namespace L27_1SupportInputs

variable (J : L27_1SupportInputs)

/-! ## 2. The numeric objects (verbatim copies of the `L27_1Inputs` ones) -/

/-- The smooth curve count. -/
def SC (n : ℕ) : ℝ := smoothCurves J.smooth J.orderCount J.orderTop n

/-- The total curve count. -/
def CT (n : ℕ) : ℝ := curveTotal J.orderCount J.orderTop n

/-- The smooth fraction. -/
def SF (n : ℕ) : ℝ := J.SC n / J.CT n

/-- The LP per-curve success exponent constant `κ/4`. -/
def cRate : ℝ := J.κ / 4

/-- LP's smooth density `ψ₀/(√p log y)`. -/
def D (n : ℕ) : ℝ := density J.p J.y J.psi n

/-- The full Thm 7.1 exponent at the paper's curve count. -/
def rate (n : ℕ) : ℝ := (J.curves n : ℝ) * J.D n

/-- The per-curve failure probability. -/
def curveFail (n : ℕ) : ℝ := 1 - J.success n

/-- The joint failure of the independent curve draws. -/
def splitFail (n : ℕ) : ℝ := J.jointFail n

/-- LP's constant `c₆ = exp (-cRate)`. -/
def c6 : ℝ := exp (-J.cRate)

/-- The L27.1/L27.2 deficit. -/
def loss (n : ℕ) : ℝ := ((J.cofactor n).log2 : ℝ) * J.splitFail n

/-! ## 3. Support consequences -/

/-- Support gives the smooth-order support bound. -/
theorem smooth_order_le_orderTop {n j : ℕ} (hs : J.smooth n j = true) :
    j ≤ J.orderTop n :=
  J.hasseSupport.2 n j (J.smooth_realized n j hs)

/-- Support gives positivity of smooth orders. -/
theorem smooth_order_pos {n j : ℕ} (hs : J.smooth n j = true) : 0 < j :=
  J.hasseSupport.1 n j (J.smooth_realized n j hs)

/-- No realised order lies above `orderTop`. -/
theorem orderCount_eq_zero_of_orderTop_lt {n j : ℕ} (hj : J.orderTop n < j) :
    J.orderCount n j = 0 :=
  orderCount_eq_zero_of_orderTop_lt_of_support J.hasseSupport hj

/-! ## 4. The elementary counting chain -/

theorem p_pos_real (n : ℕ) : (0 : ℝ) < (J.p n : ℝ) := by
  exact_mod_cast J.p_pos n

theorem sqrt_p_pos (n : ℕ) : 0 < Real.sqrt (J.p n) :=
  Real.sqrt_pos.mpr (J.p_pos_real n)

theorem log_y_pos (n : ℕ) : 0 < Real.log (J.y n) := Real.log_pos (J.y_gt_one n)

theorem cRate_pos : 0 < J.cRate := by
  unfold cRate
  linarith [J.κ_pos]

theorem D_nonneg (n : ℕ) : 0 ≤ J.D n := by
  unfold D density
  exact div_nonneg (J.psi_nonneg n)
    (mul_pos (J.sqrt_p_pos n) (J.log_y_pos n)).le

/-- Deuring's per-order count summed over the smooth orders. -/
theorem deuringSmoothCount (n : ℕ) :
    J.κ * Real.sqrt (J.p n) * J.psi n ≤ J.SC n := by
  simpa [SC] using
    smoothCurves_ge_of_pointwise (p := J.p) (psi := J.psi n) (κ := J.κ) (n := n)
      J.smooth J.orderCount J.orderTop J.κ_pos.le (fun j hj => J.deuring_count n j hj)
      (J.psi_card n)

/-- The smooth-fraction lower bound `κψ/(4√p) ≤ SF`. -/
theorem smoothFraction_lower (n : ℕ) :
    J.κ * J.psi n / (4 * Real.sqrt (J.p n)) ≤ J.SF n := by
  simpa [SF, SC, CT] using
    fraction_lower_of_counts (p := (J.p n : ℝ)) (psi := J.psi n) (κ := J.κ)
      (SC := J.SC n) (CT := J.CT n) J.κ_pos.le (J.psi_nonneg n) (J.p_pos_real n)
      (J.curveTotal_pos n) (J.curve_total_le n) (J.deuringSmoothCount n)

/-- The per-curve success lower bound `cRate * D ≤ success` from the Deuring
counts and the stage-one success law. -/
theorem cRate_mul_density_le_success (n : ℕ) :
    J.cRate * J.D n ≤ J.success n := by
  have hSF : J.SF n / Real.log (J.y n) ≤ J.success n := by
    simpa [SF, SC, CT, smoothFraction] using J.stage_one n
  simpa [cRate, D, density] using
    cRate_density_le_of_fraction (κ := J.κ) (psi := J.psi n) (p := (J.p n : ℝ))
      (y := J.y n) (SF := J.SF n) (success := J.success n)
      (J.p_pos_real n) (J.y_gt_one n) (J.smoothFraction_lower n) hSF

/-- The joint failure bound from the Deuring counts and the stage-one law. -/
theorem splitFail_le_exp_of_stage (n : ℕ) :
    J.splitFail n ≤ Real.exp (-(J.cRate * J.rate n)) := by
  have hd1 : J.cRate * J.D n ≤ 1 :=
    (J.cRate_mul_density_le_success n).trans (J.success_le_one n)
  have hs : J.cRate * J.D n ≤ J.success n := J.cRate_mul_density_le_success n
  have hjoint : (1 - J.success n) ^ J.curves n ≤
      Real.exp (-(((J.curves n : ℝ)) * (J.cRate * J.D n))) :=
    joint_failure_le_exp hd1 hs (J.success_le_one n)
  have hexp : Real.exp (-(((J.curves n : ℝ)) * (J.cRate * J.D n))) =
      Real.exp (-(J.cRate * J.rate n)) := by
    congr 1
    unfold rate D density
    ring
  calc
    J.splitFail n = (1 - J.success n) ^ J.curves n := J.independence n
    _ ≤ Real.exp (-(((J.curves n : ℝ)) * (J.cRate * J.D n))) := hjoint
    _ = Real.exp (-(J.cRate * J.rate n)) := hexp

/-- The joint failure is nonnegative. -/
theorem splitFail_nonneg (n : ℕ) : 0 ≤ J.splitFail n := by
  unfold splitFail
  rw [J.independence n]
  exact pow_nonneg (by linarith [J.success_le_one n]) _

/-- The L27.1 deficit is nonnegative. -/
theorem loss_nonneg (n : ℕ) : 0 ≤ J.loss n :=
  mul_nonneg (Nat.cast_nonneg _) (J.splitFail_nonneg n)

/-! ## 5. The L27.1 ledger and manuscript rate, without Hasse -/

/-- **The L27.1 ledger from support alone.** -/
theorem reduced_ledger (hbudget : CurveBudget J.p J.y J.psi J.curves J.κ J.η)
    (hlog : LogFactorSubexp J.cofactor) :
    ∀ᶠ n : ℕ in atTop, J.loss n ≤ Real.exp (-(2 : ℝ) * scale n) := by
  filter_upwards [hbudget, hlog (J.η / 2) (by linarith [J.η_pos]),
    scale_grows.eventually_ge_atTop 0] with n hb hl hs
  have hbudget' : (2 + J.η) * scale n ≤ J.cRate * J.rate n := by
    simpa [cRate, rate, D, density] using hb
  have h := loss_le_exp_of_budget (H := scale n) (E := J.cRate * J.rate n)
    (L := ((J.cofactor n).log2 : ℝ)) (fail := J.splitFail n) (η := J.η)
    hs J.η_pos hbudget' (J.splitFail_nonneg n) hl (J.splitFail_le_exp_of_stage n)
  simpa [loss] using h

/-- **The L27.1 manuscript rate from support alone.** -/
theorem reduced_paper (hbudget : CurveBudget J.p J.y J.psi J.curves J.κ J.η)
    (hlog : LogFactorSubexp J.cofactor) :
    ∀ᶠ n : ℕ in atTop, J.loss n ≤ Real.exp (-((J.cRate / 2) * J.rate n)) := by
  filter_upwards [hbudget, hlog (J.η / 2) (by linarith [J.η_pos]),
    scale_grows.eventually_ge_atTop 0] with n hb hl hs
  have hbudget' : (2 + J.η) * scale n ≤ J.cRate * J.rate n := by
    simpa [cRate, rate, D, density] using hb
  have h := loss_le_exp_half_of_budget (H := scale n) (E := J.cRate * J.rate n)
    (L := ((J.cofactor n).log2 : ℝ)) (fail := J.splitFail n) (η := J.η)
    hs hbudget' (J.splitFail_nonneg n) hl (J.splitFail_le_exp_of_stage n)
  have hgoal : Real.exp (-((J.cRate * J.rate n) / 2)) =
      Real.exp (-((J.cRate / 2) * J.rate n)) := by
    congr 1
    ring
  simpa [loss, hgoal] using h

/-! ## 6. Point masses and the stage-one law -/

/-- Total point mass on stage-one-smooth curves. -/
def smoothPointMass (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (J.orderTop n + 1),
    if J.smooth n j then (j : ℝ) * (J.orderCount n j : ℝ) else 0

/-- Point mass killed by the stage-one scalar. -/
def killedPointMass (pointKill : ℕ → ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (J.orderTop n + 1),
    if J.smooth n j then (pointKill n j : ℝ) * (J.orderCount n j : ℝ) else 0

/-- The conditional success on a smooth-order curve. -/
def conditionalSuccess (pointKill : ℕ → ℕ → ℕ) (n : ℕ) : ℝ :=
  if J.smoothPointMass n = 0 then 1
  else J.killedPointMass pointKill n / J.smoothPointMass n

theorem smoothPointMass_nonneg (n : ℕ) : 0 ≤ J.smoothPointMass n := by
  unfold smoothPointMass
  exact Finset.sum_nonneg fun j _ => by
    split_ifs with h <;> positivity

theorem killedPointMass_nonneg (pointKill : ℕ → ℕ → ℕ) (n : ℕ) :
    0 ≤ J.killedPointMass pointKill n := by
  unfold killedPointMass
  exact Finset.sum_nonneg fun j _ => by
    split_ifs with h <;> positivity

/-- The success probability is nonnegative, from the stage-one law. -/
theorem success_nonneg (n : ℕ) : 0 ≤ J.success n := by
  have hstage := J.stage_one n
  have hSF : 0 ≤ J.SF n := by
    unfold SF
    exact div_nonneg (by simpa [SC] using
      smoothCurves_nonneg J.smooth J.orderCount J.orderTop n) (J.curveTotal_pos n).le
  exact (div_nonneg hSF (J.log_y_pos n).le).trans hstage

/-- Smooth curve count is at most the smooth point mass. -/
theorem smoothCurves_le_pointMass (n : ℕ) : J.SC n ≤ J.smoothPointMass n := by
  unfold SC smoothCurves smoothPointMass
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : J.smooth n j = true
  · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by
      exact_mod_cast J.smooth_order_pos h
    have hc : (0 : ℝ) ≤ (J.orderCount n j : ℝ) := Nat.cast_nonneg _
    simp only [h, if_true]
    calc
      (J.orderCount n j : ℝ) = 1 * (J.orderCount n j : ℝ) := (one_mul _).symm
      _ ≤ (j : ℝ) * (J.orderCount n j : ℝ) :=
        mul_le_mul_of_nonneg_right hj1 hc
  · simp [h]

/-- The summed point-kill law. -/
theorem pointMass_le_killedMass_mul_log (pointKill : ℕ → ℕ → ℕ)
    (hkill : ∀ n j, J.smooth n j = true →
      (j : ℝ) ≤ (pointKill n j : ℝ) * Real.log (J.y n)) (n : ℕ) :
    J.smoothPointMass n ≤ J.killedPointMass pointKill n * Real.log (J.y n) := by
  unfold smoothPointMass killedPointMass
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : J.smooth n j = true
  · have hc : (0 : ℝ) ≤ (J.orderCount n j : ℝ) := Nat.cast_nonneg _
    simp only [h, if_true]
    calc
      (j : ℝ) * (J.orderCount n j : ℝ)
          ≤ ((pointKill n j : ℝ) * Real.log (J.y n)) * (J.orderCount n j : ℝ) :=
        mul_le_mul_of_nonneg_right (hkill n j h) hc
      _ = (pointKill n j : ℝ) * (J.orderCount n j : ℝ) *
            Real.log (J.y n) := by ring
  · simp [h]

/-- `StageOneConditionalLower` from the finite-sum kill law. -/
theorem stageOneConditionalLower_of_killMass (pointKill : ℕ → ℕ → ℕ)
    (hsuccess : ∀ n, J.killedPointMass pointKill n ≤ J.success n * J.CT n)
    (hkill : ∀ n, J.smoothPointMass n ≤
      J.killedPointMass pointKill n * Real.log (J.y n))
    (hlog : ∀ n, 1 ≤ Real.log (J.y n)) :
    StageOneConditionalLower (fun n => J.SC n / J.CT n) J.success
      (J.conditionalSuccess pointKill) J.y := by
  constructor
  · intro n
    have hCT : 0 < J.CT n := J.curveTotal_pos n
    have hSC : 0 ≤ J.SC n := by
      simpa [SC] using smoothCurves_nonneg J.smooth J.orderCount J.orderTop n
    have hP : 0 ≤ J.smoothPointMass n := J.smoothPointMass_nonneg n
    have hK : 0 ≤ J.killedPointMass pointKill n := J.killedPointMass_nonneg pointKill n
    have hSCP : J.SC n ≤ J.smoothPointMass n := J.smoothCurves_le_pointMass n
    have hKP : J.killedPointMass pointKill n ≤ J.success n * J.CT n := hsuccess n
    by_cases hP0 : J.smoothPointMass n = 0
    · have hSC0 : J.SC n = 0 := le_antisymm (by simpa [hP0] using hSCP) hSC
      have hzero : J.SC n / J.CT n * J.conditionalSuccess pointKill n = 0 := by
        rw [hSC0]
        simp [conditionalSuccess, hP0]
      rw [hzero]
      exact J.success_nonneg n
    · have hPpos : 0 < J.smoothPointMass n := lt_of_le_of_ne hP (Ne.symm hP0)
      have hcond : J.conditionalSuccess pointKill n =
          J.killedPointMass pointKill n / J.smoothPointMass n := by
        unfold conditionalSuccess
        simp [hP0]
      rw [hcond]
      have hmain : (J.SC n / J.CT n) *
            (J.killedPointMass pointKill n / J.smoothPointMass n) ≤
          J.killedPointMass pointKill n / J.CT n := by
        rw [div_mul_div_comm]
        rw [div_le_div_iff₀ (mul_pos hCT hPpos) hCT]
        have hmul : J.SC n * J.killedPointMass pointKill n ≤
            J.smoothPointMass n * J.killedPointMass pointKill n :=
          mul_le_mul_of_nonneg_right hSCP hK
        calc
          (J.SC n * J.killedPointMass pointKill n) * J.CT n
              ≤ (J.smoothPointMass n * J.killedPointMass pointKill n) * J.CT n :=
            mul_le_mul_of_nonneg_right hmul hCT.le
          _ = J.killedPointMass pointKill n *
                (J.CT n * J.smoothPointMass n) := by ring
      have hKC : J.killedPointMass pointKill n / J.CT n ≤ J.success n := by
        rw [div_le_iff₀ hCT]
        exact hKP
      exact hmain.trans hKC
  · intro n
    have hP : 0 ≤ J.smoothPointMass n := J.smoothPointMass_nonneg n
    by_cases hP0 : J.smoothPointMass n = 0
    · have hcond : J.conditionalSuccess pointKill n = 1 := by
        unfold conditionalSuccess
        simp [hP0]
      rw [hcond]
      simpa using hlog n
    · have hPpos : 0 < J.smoothPointMass n := lt_of_le_of_ne hP (Ne.symm hP0)
      have hcond : J.conditionalSuccess pointKill n =
          J.killedPointMass pointKill n / J.smoothPointMass n := by
        unfold conditionalSuccess
        simp [hP0]
      rw [hcond]
      have hEq : (J.killedPointMass pointKill n / J.smoothPointMass n) *
            Real.log (J.y n) =
          (J.killedPointMass pointKill n * Real.log (J.y n)) /
            J.smoothPointMass n := by ring
      rw [hEq, one_le_div hPpos]
      exact hkill n

/-- Under the scalar cover the killed mass is the whole smooth point mass. -/
theorem killedPointMass_scalarCovers (M : ℕ → ℕ)
    (hcover : ∀ n j, J.smooth n j = true → j ∣ M n) (n : ℕ) :
    J.killedPointMass (fun n j => scalarKillCount (M n) j) n = J.smoothPointMass n := by
  unfold killedPointMass smoothPointMass
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : J.smooth n j = true
  · simp only [h, if_true]
    rw [scalarKillCount_eq_self_of_dvd (hcover n j h)]
  · simp [h]

/-- The scalar-cover mechanism gives the finite-sum kill law. -/
theorem scalarCovers_killMassLaw (M : ℕ → ℕ)
    (hcover : ∀ n j, J.smooth n j = true → j ∣ M n)
    (hlog : ∀ n, 1 ≤ Real.log (J.y n)) :
    ∀ n, J.smoothPointMass n ≤
      J.killedPointMass (fun n j => scalarKillCount (M n) j) n * Real.log (J.y n) := by
  intro n
  rw [J.killedPointMass_scalarCovers M hcover n]
  exact le_mul_of_one_le_right (J.smoothPointMass_nonneg n) (hlog n)

/-- The conditional bound gives the division-free stage-one bound. -/
theorem stageOneSmoothMultiplicative_of_conditional {condSuccess : ℕ → ℝ}
    (h : StageOneConditionalLower
      (fun n => J.SC n / J.CT n) J.success condSuccess J.y) :
    StageOneSmoothMultiplicative J.SC J.CT J.y J.success := by
  intro n
  have hCT : 0 < J.CT n := J.curveTotal_pos n
  have hlog : 0 < Real.log (J.y n) := J.log_y_pos n
  have hSC : 0 ≤ J.SC n := by
    simpa [SC] using smoothCurves_nonneg J.smooth J.orderCount J.orderTop n
  let sf : ℝ := J.SC n / J.CT n
  let c : ℝ := condSuccess n
  let L : ℝ := Real.log (J.y n)
  let T : ℝ := J.CT n
  have hsf : 0 ≤ sf := div_nonneg hSC hCT.le
  have hc : 0 ≤ c := by
    have hn := h.2 n
    change 1 ≤ c * L at hn
    by_contra hneg
    push Not at hneg
    nlinarith [hn, hlog, hneg]
  have hmain : sf * c ≤ J.success n := h.1 n
  have hcL : 1 ≤ c * L := h.2 n
  have hLCT : 0 ≤ L * T := mul_nonneg hlog.le hCT.le
  have hscale : sf * T ≤ sf * (c * L) * T := by
    calc
      sf * T = (sf * T) * 1 := by ring
      _ ≤ (sf * T) * (c * L) :=
        mul_le_mul_of_nonneg_left hcL (mul_nonneg hsf hCT.le)
      _ = sf * (c * L) * T := by ring
  have hstep : sf * (c * L) * T ≤ J.success n * L * T := by
    calc
      sf * (c * L) * T = (sf * c) * (L * T) := by ring
      _ ≤ J.success n * (L * T) :=
        mul_le_mul_of_nonneg_right hmain hLCT
      _ = J.success n * L * T := by ring
  calc
    J.SC n = sf * T := by
      dsimp [sf, T]
      field_simp [hCT.ne']
    _ ≤ sf * (c * L) * T := hscale
    _ ≤ J.success n * L * T := hstep
    _ = J.success n * Real.log (J.y n) * J.CT n := by dsimp [L, T]

/-- The division-free stage-one bound gives `StageOneSuccess`. -/
theorem stageOneSuccess_of_multiplicative
    (h : StageOneSmoothMultiplicative J.SC J.CT J.y J.success) :
    StageOneSuccess (smoothFraction J.smooth J.orderCount J.orderTop) J.y J.success := by
  intro n
  have hCT : 0 < J.CT n := J.curveTotal_pos n
  have hlog : 0 < Real.log (J.y n) := J.log_y_pos n
  have hn : J.SC n ≤ J.success n * Real.log (J.y n) * J.CT n := h n
  change (J.SC n / J.CT n) / Real.log (J.y n) ≤ J.success n
  rw [div_le_iff₀ hlog, div_le_iff₀ hCT]
  exact hn

/-- **The stage-one success law from the scalar cover**, with no Hasse input. -/
theorem stageOneSuccess_of_scalarCovers (M : ℕ → ℕ)
    (hcover : ∀ n j, J.smooth n j = true → j ∣ M n)
    (hsuccess : ∀ n,
      J.killedPointMass (fun n j => scalarKillCount (M n) j) n ≤ J.success n * J.CT n)
    (hcutoff : StageOneCutoffExpOne J.y) :
    StageOneSuccess (smoothFraction J.smooth J.orderCount J.orderTop) J.y J.success := by
  have hlog := stageOneCutoffLogGeOne_of_expOne hcutoff
  refine J.stageOneSuccess_of_multiplicative
    (J.stageOneSmoothMultiplicative_of_conditional
      (J.stageOneConditionalLower_of_killMass
        (fun n j => scalarKillCount (M n) j) hsuccess
        (J.scalarCovers_killMassLaw M hcover hlog) hlog))

/-! ## 8. The Deuring/Lenstra bundle over the Hasse-free record -/

/-- The two raw Deuring/Lenstra components for the Hasse-free record. -/
def DeuringLenstraCounts : Prop :=
  DeuringSmoothOrderCount J.p J.smooth J.orderCount J.κ ∧
    HasseWindowCurveTotal J.p J.orderCount J.orderTop

end L27_1SupportInputs

/-! ### The Waterhouse block over the Hasse-free record -/

/-- **The concrete Deuring/Waterhouse block** with the same fields as
`L27WaterhouseInputs`, but over `L27_1SupportInputs`.  No Hasse input is
available; the derived Deuring/Lenstra counts are re-proved from the raw
Waterhouse and stratification lemmas. -/
structure L27WaterhouseSupportInputs (J : L27_1SupportInputs) where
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
  kappa_le : J.κ ≤ c * Real.sqrt θ
  /-- Siegel's lower bound on Frobenius-trace discriminants. -/
  siegel_lower : HurwitzSiegelLowerTrace J.p hurwitz c
  /-- Smooth Frobenius discriminants retain a `θ`-fraction of the Hasse width. -/
  disc_scale : HurwitzDiscriminantScale J.p J.smooth θ
  /-- The target prime is prime, so the curve model is over a field. -/
  p_prime : ∀ n, (J.p n).Prime
  /-- The classical weighted Deuring/Waterhouse trace formula. -/
  waterhouse : ∀ n, WaterhouseWeighted (J.p n) (p_prime n) hurwitz
  /-- The abstract order count dominates the raw finite curve count. -/
  orderCount_dominates_raw : ∀ n j,
    rawCurveOrderCount J.p p_prime n j ≤ J.orderCount n j
  /-- The `j`-line stratification of the curves. -/
  j_invariant_strata : JInvariantStratification J.p J.orderCount J.orderTop
  /-- The target prime exceeds the two removed small primes. -/
  p_ge_four : ∀ n, 4 ≤ J.p n

namespace L27WaterhouseSupportInputs

variable {J : L27_1SupportInputs}

/-- The one-sided Deuring trace count, from the weighted formula and model
domination. -/
theorem deuringTraceCountLower (W : L27WaterhouseSupportInputs J) :
    DeuringTraceCountLower J.p J.orderCount W.hurwitz :=
  deuringTraceCountLower_of_dominated_model W.p_prime W.waterhouse
    W.orderCount_dominates_raw

/-- The Hurwitz class-number lower bound on smooth orders. -/
theorem hurwitzClassLower (W : L27WaterhouseSupportInputs J) :
    HurwitzClassLower J.p J.smooth W.hurwitz J.κ :=
  hurwitzClassLower_of_siegel_trace_scale (fun n => J.p_pos n) W.θ_pos
    W.c_pos.le W.kappa_le W.siegel_lower W.disc_scale

/-- The per-order Deuring/Lenstra bound. -/
theorem deuringSmoothOrderCount (W : L27WaterhouseSupportInputs J) :
    DeuringSmoothOrderCount J.p J.smooth J.orderCount J.κ := by
  refine deuringSmoothOrderCount_of_hurwitz ?_ W.hurwitzClassLower
  refine deuringTraceFormula_of_traceClasses
    (deuringTraceClassLower_traceCountOfOrder_of_lower W.deuringTraceCountLower)
    (orderCountContainsTraceClass_traceCountOfOrder J.p J.smooth J.orderCount)
    ?_
  intro n j hs
  exact frobeniusDisc_pos_of_scale (fun n => J.p_pos n) W.θ_pos W.disc_scale hs

/-- The `j`-line total curve count. -/
theorem jInvariantCurveTotal (W : L27WaterhouseSupportInputs J) :
    JInvariantCurveTotal J.p J.orderCount J.orderTop :=
  jInvariantCurveTotal_of_stratification W.j_invariant_strata

/-- The paper's `≤ 4p` total. -/
theorem hasseWindowCurveTotal (W : L27WaterhouseSupportInputs J) :
    HasseWindowCurveTotal J.p J.orderCount J.orderTop :=
  hasseWindowCurveTotal_of_jInvariant W.jInvariantCurveTotal W.p_ge_four

/-- **The bundled Deuring/Lenstra counts**, re-proved without Hasse. -/
theorem deuringLenstraCounts (W : L27WaterhouseSupportInputs J) :
    J.DeuringLenstraCounts :=
  ⟨W.deuringSmoothOrderCount, W.hasseWindowCurveTotal⟩

end L27WaterhouseSupportInputs

/-! ### The budget block over the Hasse-free record -/

/-- **The explicit budget parameters** with the same fields as
`L27BudgetArithmeticInputs`, but over `L27_1SupportInputs`. -/
structure L27BudgetSupportInputs (J : L27_1SupportInputs) where
  /-- The paper's `1/(2c)`. -/
  β : ℝ
  /-- Positivity of the smoothness-loss exponent. -/
  β_nonneg : 0 ≤ β
  /-- The polynomial confidence allowance in the curve count. -/
  L : ℕ → ℝ
  /-- The confidence allowance is at least one eventually. -/
  L_ge_one : ∀ᶠ n : ℕ in atTop, 1 ≤ L n
  /-- The stage-one cutoff is `y = exp t`. -/
  y_eq : ∀ n, J.y n = paperY n
  /-- The L27.1 `p`-power/`Q` lower bound on the smooth-order count. -/
  psi_lower : ∀ n, paperPsi J.p β n ≤ J.psi n
  /-- The paper's curve-count selection. -/
  curves_lower : ∀ n, paperCurves β J.η L n ≤ J.curves n
  /-- The cofactor's logarithm is `o (scale)`. -/
  cofactor_log_subexp : CofactorLogSubexp J.cofactor

namespace L27BudgetSupportInputs

variable {J : L27_1SupportInputs}

/-- The explicit paper budget implies `CurveBudget`. -/
theorem curveBudget (B : L27BudgetSupportInputs J) :
    CurveBudget J.p J.y J.psi J.curves J.κ J.η :=
  curveBudget_of_parameters J.κ_pos J.η_pos B.β_nonneg J.p_pos
    B.y_eq B.psi_lower B.curves_lower B.L_ge_one

/-- The cofactor `o (scale)` bound implies the `log₂` multiplier. -/
theorem logFactorSubexp (B : L27BudgetSupportInputs J) :
    LogFactorSubexp J.cofactor :=
  logFactorSubexp_of_cofactor_log J.cofactor_ge_two B.cofactor_log_subexp

end L27BudgetSupportInputs

namespace L27_1SupportInputs

/-! ## 9. The ledger from explicit Deuring and stage-one data -/

variable {J : L27_1SupportInputs}

/-- Deuring's summed count from the bundled raw components. -/
theorem deuringSmoothCount_of (h : J.DeuringLenstraCounts) (n : ℕ) :
    J.κ * Real.sqrt (J.p n) * J.psi n ≤ J.SC n := by
  simpa [SC] using
    smoothCurves_ge_of_pointwise (p := J.p) (psi := J.psi n) (κ := J.κ) (n := n)
      J.smooth J.orderCount J.orderTop J.κ_pos.le (fun j hj => h.1 n j hj)
      (J.psi_card n)

/-- The smooth-fraction lower bound from the bundled raw components. -/
theorem smoothFraction_lower_of (h : J.DeuringLenstraCounts) (n : ℕ) :
    J.κ * J.psi n / (4 * Real.sqrt (J.p n)) ≤ J.SF n := by
  simpa [SF, SC, CT] using
    fraction_lower_of_counts (p := (J.p n : ℝ)) (psi := J.psi n) (κ := J.κ)
      (SC := J.SC n) (CT := J.CT n) J.κ_pos.le (J.psi_nonneg n) (J.p_pos_real n)
      (J.curveTotal_pos n) (J.curve_total_le n) (J.deuringSmoothCount_of h n)

/-- The per-curve density bound from the Deuring components and stage one. -/
theorem cRate_mul_density_le_success_of_stage (h : J.DeuringLenstraCounts)
    (hstage : StageOneSuccess
      (smoothFraction J.smooth J.orderCount J.orderTop) J.y J.success) (n : ℕ) :
    J.cRate * J.D n ≤ J.success n := by
  have hSF : J.SF n / Real.log (J.y n) ≤ J.success n := by
    simpa [SF, SC, CT, smoothFraction] using hstage n
  simpa [cRate, D, density] using
    cRate_density_le_of_fraction (κ := J.κ) (psi := J.psi n) (p := (J.p n : ℝ))
      (y := J.y n) (SF := J.SF n) (success := J.success n)
      (J.p_pos_real n) (J.y_gt_one n) (J.smoothFraction_lower_of h n) hSF

/-- The joint failure bound from explicit Deuring and stage-one data. -/
theorem splitFail_le_exp_of_data (h : J.DeuringLenstraCounts)
    (hstage : StageOneSuccess
      (smoothFraction J.smooth J.orderCount J.orderTop) J.y J.success) (n : ℕ) :
    J.splitFail n ≤ Real.exp (-(J.cRate * J.rate n)) := by
  have hd1 : J.cRate * J.D n ≤ 1 :=
    (J.cRate_mul_density_le_success_of_stage h hstage n).trans (J.success_le_one n)
  have hs : J.cRate * J.D n ≤ J.success n :=
    J.cRate_mul_density_le_success_of_stage h hstage n
  have hjoint : (1 - J.success n) ^ J.curves n ≤
      Real.exp (-(((J.curves n : ℝ)) * (J.cRate * J.D n))) :=
    joint_failure_le_exp hd1 hs (J.success_le_one n)
  have hexp : Real.exp (-(((J.curves n : ℝ)) * (J.cRate * J.D n))) =
      Real.exp (-(J.cRate * J.rate n)) := by
    congr 1
    unfold rate D density
    ring
  calc
    J.splitFail n = (1 - J.success n) ^ J.curves n := J.independence n
    _ ≤ Real.exp (-(((J.curves n : ℝ)) * (J.cRate * J.D n))) := hjoint
    _ = Real.exp (-(J.cRate * J.rate n)) := hexp

/-- **The L27.1 ledger from explicit Deuring and stage-one data.** -/
theorem reduced_ledger_of_stage (h : J.DeuringLenstraCounts)
    (hstage : StageOneSuccess
      (smoothFraction J.smooth J.orderCount J.orderTop) J.y J.success)
    (hbudget : CurveBudget J.p J.y J.psi J.curves J.κ J.η)
    (hlog : LogFactorSubexp J.cofactor) :
    ∀ᶠ n : ℕ in atTop, J.loss n ≤ Real.exp (-(2 : ℝ) * scale n) := by
  filter_upwards [hbudget, hlog (J.η / 2) (by linarith [J.η_pos]),
    scale_grows.eventually_ge_atTop 0] with n hb hl hs
  have hbudget' : (2 + J.η) * scale n ≤ J.cRate * J.rate n := by
    simpa [cRate, rate, D, density] using hb
  have hres := loss_le_exp_of_budget (H := scale n) (E := J.cRate * J.rate n)
    (L := ((J.cofactor n).log2 : ℝ)) (fail := J.splitFail n) (η := J.η)
    hs J.η_pos hbudget' (J.splitFail_nonneg n) hl (J.splitFail_le_exp_of_data h hstage n)
  simpa [loss] using hres

/-- **The L27.1 manuscript rate from explicit Deuring and stage-one data.** -/
theorem reduced_paper_of_stage (h : J.DeuringLenstraCounts)
    (hstage : StageOneSuccess
      (smoothFraction J.smooth J.orderCount J.orderTop) J.y J.success)
    (hbudget : CurveBudget J.p J.y J.psi J.curves J.κ J.η)
    (hlog : LogFactorSubexp J.cofactor) :
    ∀ᶠ n : ℕ in atTop, J.loss n ≤ Real.exp (-((J.cRate / 2) * J.rate n)) := by
  filter_upwards [hbudget, hlog (J.η / 2) (by linarith [J.η_pos]),
    scale_grows.eventually_ge_atTop 0] with n hb hl hs
  have hbudget' : (2 + J.η) * scale n ≤ J.cRate * J.rate n := by
    simpa [cRate, rate, D, density] using hb
  have hres := loss_le_exp_half_of_budget (H := scale n) (E := J.cRate * J.rate n)
    (L := ((J.cofactor n).log2 : ℝ)) (fail := J.splitFail n) (η := J.η)
    hs hbudget' (J.splitFail_nonneg n) hl (J.splitFail_le_exp_of_data h hstage n)
  have hgoal : Real.exp (-((J.cRate * J.rate n) / 2)) =
      Real.exp (-((J.cRate / 2) * J.rate n)) := by
    congr 1
    ring
  simpa [loss, hgoal] using hres

end L27_1SupportInputs

/-! ## 10. The Wave-41 L27 block -/

/-- **The Wave-41 L27 block.**  Its fields are exactly the Wave-40 block's:
the six explicit kill-law entries, the concrete Waterhouse data, and the
explicit budget arithmetic.  The Hasse interval is not a field and is not used:
the weaker `hasseSupport` lives in the parent record `L27_1SupportInputs`, and
every derived L27.1 conclusion is re-proved from it. -/
structure Wave41L27Inputs (J : L27_1SupportInputs) where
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
  /-- The concrete Deuring/Waterhouse block. -/
  waterhouse : L27WaterhouseSupportInputs J
  /-- The explicit curve-count and cofactor budget parameters. -/
  budget : L27BudgetSupportInputs J

namespace Wave41L27Inputs

variable {J : L27_1SupportInputs}

/-- Smooth orders are positive, from the parent's support statement. -/
theorem smooth_order_pos (W : Wave41L27Inputs J) :
    ∀ n j, J.smooth n j = true → 0 < j :=
  fun n j hs => J.smooth_order_pos hs

/-- **The stage-one success law**, derived from the scalar cover. -/
theorem stageOneSuccess (W : Wave41L27Inputs J) :
    StageOneSuccess (smoothFraction J.smooth J.orderCount J.orderTop) J.y J.success :=
  J.stageOneSuccess_of_scalarCovers W.scalarM W.scalarCover W.success_ge_killed W.cutoff

/-- **The Deuring/Lenstra counts**, derived from the concrete Waterhouse data. -/
theorem deuringLenstraCounts (W : Wave41L27Inputs J) :
    J.DeuringLenstraCounts :=
  W.waterhouse.deuringLenstraCounts

/-- The curve budget, derived from the explicit parameter selection. -/
theorem curveBudget (W : Wave41L27Inputs J) :
    CurveBudget J.p J.y J.psi J.curves J.κ J.η :=
  W.budget.curveBudget

/-- The `log₂` multiplier, derived from the cofactor `o (scale)` bound. -/
theorem logFactorSubexp (W : Wave41L27Inputs J) :
    LogFactorSubexp J.cofactor :=
  W.budget.logFactorSubexp

/-- The L27.1 ledger cap, from support plus the block data. -/
theorem loss_le_exp_ledger (W : Wave41L27Inputs J) :
    ∀ᶠ n : ℕ in atTop, J.loss n ≤ Real.exp (-(2 : ℝ) * scale n) :=
  J.reduced_ledger_of_stage W.deuringLenstraCounts W.stageOneSuccess
    W.curveBudget W.logFactorSubexp

/-- The manuscript-rate cap, from support plus the block data. -/
theorem loss_le_exp_paper (W : Wave41L27Inputs J) :
    ∀ᶠ n : ℕ in atTop, J.loss n ≤ Real.exp (-((J.cRate / 2) * J.rate n)) :=
  J.reduced_paper_of_stage W.deuringLenstraCounts W.stageOneSuccess
    W.curveBudget W.logFactorSubexp

/-- **The L27.1 `RatedLeaf` of Wave 41.**  It is built directly from
`HasseSupport`, not from `HasseBound`. -/
noncomputable def toRatedLeaf (W : Wave41L27Inputs J) : RatedLeaf where
  loss := J.loss
  loss_nonneg := J.loss_nonneg
  rate := J.rate
  c := J.cRate / 2
  c_pos := by
    unfold L27_1SupportInputs.cRate
    linarith [J.κ_pos]
  paper := W.loss_le_exp_paper
  ledger := W.loss_le_exp_ledger

/-- The `C5` slot `exp (-2H)` of the Wave-41 leaf. -/
theorem slot (W : Wave41L27Inputs J) :
    ∀ᶠ n : ℕ in atTop,
      W.toRatedLeaf.loss n ≤ Real.exp (-(2 : ℝ) * scale n) :=
  W.toRatedLeaf.slot

/-- The loss of the Wave-41 leaf is the literal ECM deficit `J.loss`. -/
theorem toRatedLeaf_loss (W : Wave41L27Inputs J) (n : ℕ) :
    W.toRatedLeaf.loss n = J.loss n := rfl

/-- The two final L27.1 loss caps of the Wave-41 block. -/
theorem reduction (W : Wave41L27Inputs J) :
    J.DeuringLenstraCounts ∧
      (∀ᶠ n : ℕ in atTop, J.loss n ≤ Real.exp (-(2 : ℝ) * scale n)) ∧
      (∀ᶠ n : ℕ in atTop,
        J.loss n ≤ Real.exp (-((J.cRate / 2) * J.rate n))) :=
  ⟨W.deuringLenstraCounts, W.loss_le_exp_ledger, W.loss_le_exp_paper⟩

end Wave41L27Inputs

/-! ## 11. The Wave-41 ledger, record and endpoint -/

/-- **The Wave-41 ledger.**  It is the Wave-39 ledger with the L27.1 leaf built
from `HasseSupport` instead of `I.hasse`. -/
noncomputable def wave41Slots {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_finish : Wave41L27Inputs l27_data)
    (l30 : Wave31L30Inputs) (l34 : Wave39L34Inputs K ι N χ)
    (p1 : SubexpPrepassInput) : C5LossSlots :=
  fullyDischargedSlots (paperCertificate line) l19.toL19FullCertificate
    (wave14L20_2Leaf l20_2) l20_4.toSubexpLeaf
    (wave14L21_2Leaf l21.toL21_2LeafData)
    l27_finish.toRatedLeaf l30.toWave26L30Inputs.toSubexpLeaf
    (l34.ratedLeaf line) (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget)
    (wave14P1Leaf p1)

/-- The Wave-41 ledger is definitionally the fully discharged ledger at the
Wave-41 L27 leaf. -/
theorem wave41Slots_eq {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_finish : Wave41L27Inputs l27_data)
    (l30 : Wave31L30Inputs) (l34 : Wave39L34Inputs K ι N χ)
    (p1 : SubexpPrepassInput) :
    wave41Slots line l19 l20_2 l20_4 l21 l27_data l27_finish l30 l34 p1 =
      fullyDischargedSlots (paperCertificate line) l19.toL19FullCertificate
        (wave14L20_2Leaf l20_2) l20_4.toSubexpLeaf
        (wave14L21_2Leaf l21.toL21_2LeafData)
        l27_finish.toRatedLeaf l30.toWave26L30Inputs.toSubexpLeaf
        (l34.ratedLeaf line) (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget)
        (wave14P1Leaf p1) := rfl

/-- **The Wave-41 combined residual record.**  It is the Wave-39 record with the
L27 data replaced by `L27_1SupportInputs` (no `hasse`) and the L27 finish block
replaced by `Wave41L27Inputs`.  All other fields are copied verbatim. -/
structure PaperResidualFor41 (line : DirichletLZerosOnLine)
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
  /-- **The parent L27.1 ECM data without Hasse**: every `L27_1Inputs` field
  except `hasse`, with `hasseSupport` in its place. -/
  l27_data : L27_1SupportInputs
  /-- **The reduced L27 block**: kill law from the scalar cover, Waterhouse, the
  explicit budget arithmetic, and `hasseSupport` from the parent record. -/
  l27_finish : Wave41L27Inputs l27_data
  /-- L30 with the sharp count derived. -/
  l30 : Wave31L30Inputs
  /-- L34 with the critical line fixed and the `T⁶` range derived. -/
  l34 : Wave39L34Inputs K ι N χ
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
  /-- Adapter: the concrete C5 loss is dominated by the Wave-41 ledger. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave41Slots line l19 l20_2 l20_4 l21 l27_data l27_finish
        l30 l34 p1).total n

namespace PaperResidualFor41

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **`PaperResidualFor41 → FullyDischargedInputs` directly.**  The L27.1 leaf
is the Wave-41 `RatedLeaf`, built from `HasseSupport`; no `HasseBound` is used
anywhere on this path. -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor41 line K ι N χ E D) : FullyDischargedInputs E D where
  l18_4 := paperCertificate line
  l19 := I.l19.toL19FullCertificate
  l20_2 := wave14L20_2Leaf I.l20_2
  l20_4 := I.l20_4.toSubexpLeaf
  l21_2 := wave14L21_2Leaf I.l21.toL21_2LeafData
  l27_1 := I.l27_finish.toRatedLeaf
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
    simpa only [wave41Slots] using I.loss_le n hN

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor41 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

/-- The L27 loss of the Wave-41 record is exactly the actual ECM loss. -/
theorem l27_loss (I : PaperResidualFor41 line K ι N χ E D) (n : ℕ) :
    I.l27_finish.toRatedLeaf.loss n = I.l27_data.loss n :=
  rfl

/-- **The L27 Deuring/Lenstra counts are derived**, not stored in the block. -/
theorem l27_deuring (I : PaperResidualFor41 line K ι N χ E D) :
    I.l27_data.DeuringLenstraCounts :=
  I.l27_finish.deuringLenstraCounts

/-- **The L27 curve budget is derived**, not stored in the block. -/
theorem l27_curveBudget (I : PaperResidualFor41 line K ι N χ E D) :
    CurveBudget I.l27_data.p I.l27_data.y I.l27_data.psi I.l27_data.curves
      I.l27_data.κ I.l27_data.η :=
  I.l27_finish.curveBudget

/-- **The L27 `log₂` multiplier is derived**, not stored in the block. -/
theorem l27_logFactorSubexp (I : PaperResidualFor41 line K ι N χ E D) :
    LogFactorSubexp I.l27_data.cofactor :=
  I.l27_finish.logFactorSubexp

/-- **The stage-one success law is derived**, from the scalar cover. -/
theorem l27_stageOne (I : PaperResidualFor41 line K ι N χ E D) :
    StageOneSuccess
      (smoothFraction I.l27_data.smooth I.l27_data.orderCount I.l27_data.orderTop)
      I.l27_data.y I.l27_data.success :=
  I.l27_finish.stageOneSuccess

/-- **Support, not Hasse, is the L27 elliptic residual of the record.** -/
theorem l27_hasseSupport (I : PaperResidualFor41 line K ι N χ E D) :
    HasseSupport I.l27_data.orderCount I.l27_data.orderTop :=
  I.l27_data.hasseSupport

/-- The two final L27.1 loss caps of the record. -/
theorem l27_reduction (I : PaperResidualFor41 line K ι N χ E D) :
    I.l27_data.DeuringLenstraCounts ∧
      (∀ᶠ n : ℕ in atTop,
        I.l27_data.loss n ≤ Real.exp (-(2 : ℝ) * scale n)) ∧
      (∀ᶠ n : ℕ in atTop,
        I.l27_data.loss n ≤
          Real.exp (-((I.l27_data.cRate / 2) * I.l27_data.rate n))) :=
  I.l27_finish.reduction

/-- The complete remaining L27 analytic/arithmetic input of the record: the
Waterhouse formula, Siegel, the discriminant scale, the stratification, the
prime bound, the kill-law data, and the explicit budget parameters.  There is
no `hasse` entry; the only elliptic bound is `hasseSupport`. -/
theorem l27_remaining (I : PaperResidualFor41 line K ι N χ E D) :
    (∀ n, WaterhouseWeighted (I.l27_data.p n)
        (I.l27_finish.waterhouse.p_prime n) I.l27_finish.waterhouse.hurwitz) ∧
      HurwitzSiegelLowerTrace I.l27_data.p I.l27_finish.waterhouse.hurwitz
        I.l27_finish.waterhouse.c ∧
      (I.l27_data.κ ≤
        I.l27_finish.waterhouse.c * Real.sqrt I.l27_finish.waterhouse.θ) ∧
      HurwitzDiscriminantScale I.l27_data.p I.l27_data.smooth
        I.l27_finish.waterhouse.θ ∧
      JInvariantStratification I.l27_data.p I.l27_data.orderCount
        I.l27_data.orderTop ∧
      (∀ n, 4 ≤ I.l27_data.p n) ∧
      (∀ n,
        I.l27_data.killedPointMass
          (fun n j => scalarKillCount (I.l27_finish.scalarM n) j) n ≤
          I.l27_data.success n * I.l27_data.CT n) ∧
      (∀ n j, I.l27_data.smooth n j = true → j ∣ I.l27_finish.scalarM n) ∧
      HasseSupport I.l27_data.orderCount I.l27_data.orderTop :=
  ⟨I.l27_finish.waterhouse.waterhouse,
    I.l27_finish.waterhouse.siegel_lower,
    I.l27_finish.waterhouse.kappa_le,
    I.l27_finish.waterhouse.disc_scale,
    I.l27_finish.waterhouse.j_invariant_strata,
    I.l27_finish.waterhouse.p_ge_four,
    I.l27_finish.success_ge_killed,
    I.l27_finish.scalarCover,
    I.l27_data.hasseSupport⟩

end PaperResidualFor41

/-- **The schedule-indexed form of the Wave-41 record.** -/
abbrev PaperResidualFor41Schedule (line : DirichletLZerosOnLine)
    (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i))
    (E : ∀ _s n, 3 ≤ n → HardEpochData n) (D : ℝ)
    (s : BalancedRationalSchedule) :=
  PaperResidualFor41 line K ι N χ (E s) D

/-- **Wave-41 paper endpoint.**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`,
every explicit abelian factorization, and every balanced-schedule epoch family
`E` carrying a `PaperResidualFor41 line K ι N χ (E s) D` record, the kernel
driver outputs a permutation of `n.primeFactorsList` with expected serialized
bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

The L27 block of the record is the reduced `Wave41L27Inputs`: the L27 data has
no `HasseBound` field (only `HasseSupport`), the kill mass is the scalar-cover
theorem, the curve budget and the `log₂` multiplier are the budget-arithmetic
theorems, and the Hurwitz block is the concrete Waterhouse block. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave41Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor41 line K ι N χ (E s) D) →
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
  exact hmain E fun s D hvalid =>
    (hI s D hvalid).toFullyDischargedInputs

/-! ## 12. Residual accounting -/

/-- The fields of the Wave-41 L27 block: exactly the Wave-40 block.  In
particular there is no `hasse` field; the elliptic residual is the parent
record's `hasseSupport`. -/
def wave41L27FieldNames : List String :=
  ["gcdFail_eq", "noFactorData", "scalarM", "success_ge_killed",
   "scalarCover", "cutoff", "waterhouse", "budget"]

theorem wave41L27FieldNames_length : wave41L27FieldNames.length = 8 := rfl

/-- The fields of `L27_1SupportInputs`: every `L27_1Inputs` field except
`hasse`, plus `hasseSupport`. -/
def wave41CoreFieldNames : List String :=
  ["p", "y", "w", "curves", "psi", "orderCount", "orderTop", "smooth",
   "success", "gcdFail", "jointFail", "cofactor", "κ", "η",
   "p_pos", "y_gt_one", "y_le_w", "psi_nonneg", "κ_pos", "η_pos",
   "cofactor_ge_two", "orderTop_spec", "curveTotal_pos", "curve_total_le",
   "hasseSupport", "smooth_realized", "smooth_bound", "psi_card",
   "deuring_count", "stage_one", "success_le_one", "gcd_exit",
   "independence", "curve_budget", "logFactor_subexp"]

theorem wave41CoreFieldNames_length : wave41CoreFieldNames.length = 35 := rfl

/-- **The core record contains no `hasse` field.** -/
theorem wave41Core_no_hasse :
    wave41CoreFieldNames.all (fun s => decide (s ≠ "hasse")) = true := by
  decide

/-- **The core record does contain `hasseSupport`.** -/
theorem wave41Core_hasseSupport :
    wave41CoreFieldNames.contains "hasseSupport" = true := by
  decide

/-- The exact remaining residual list of the Wave-41 endpoint: the Wave-40 list
with `hasse` replaced by `hasseSupport`. -/
def wave41RemainingFieldNames : List String :=
  ["zetaRH", "localCount", "hbuchstab", "hparity",
   "hurwitzClassNumber", "siegelLower", "hasseSupport", "waterhouseTrace",
   "gcdFail_eq", "noFactorData", "scalarM", "success_ge_killed",
   "scalarCover", "cutoff", "budgetArithmetic",
   "factorization", "cheb", "rangeArithmetic",
   "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"]

theorem wave41RemainingFieldNames_exact :
    wave41RemainingFieldNames =
      ["zetaRH", "localCount", "hbuchstab", "hparity",
       "hurwitzClassNumber", "siegelLower", "hasseSupport", "waterhouseTrace",
       "gcdFail_eq", "noFactorData", "scalarM", "success_ge_killed",
       "scalarCover", "cutoff", "budgetArithmetic",
       "factorization", "cheb", "rangeArithmetic",
       "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"] :=
  rfl

theorem wave41RemainingFieldNames_length :
    wave41RemainingFieldNames.length = 27 := rfl

/-- **`hasse` is no longer a residual entry.** -/
theorem wave41_no_hasse_residual :
    wave41RemainingFieldNames.all (fun s => decide (s ≠ "hasse")) = true := by
  decide

/-- **`hasseSupport` is the replacement residual entry.** -/
theorem wave41_hasseSupport_residual :
    wave41RemainingFieldNames.contains "hasseSupport" = true := by
  decide

/-- The Wave-41 list is exactly the Wave-40 list with `hasse` renamed to
`hasseSupport`. -/
theorem wave41_remaining_eq_wave40_rename :
    wave41RemainingFieldNames =
      wave40RemainingFieldNames.map
        (fun s => if s = "hasse" then "hasseSupport" else s) := by
  decide

/-- All other Wave-40 residual entries are unchanged. -/
theorem wave41_contains_wave40_except_hasse :
    (wave40RemainingFieldNames.filter (fun s => decide (s ≠ "hasse"))).all
      (fun s => wave41RemainingFieldNames.contains s) = true := by
  decide

/-! ## Axiom audit -/

#print axioms L27_1SupportInputs.smooth_order_le_orderTop
#print axioms L27_1SupportInputs.reduced_ledger
#print axioms L27_1SupportInputs.reduced_paper
#print axioms L27_1SupportInputs.reduced_ledger_of_stage
#print axioms L27_1SupportInputs.reduced_paper_of_stage
#print axioms L27_1SupportInputs.stageOneSuccess_of_scalarCovers
#print axioms L27WaterhouseSupportInputs.deuringLenstraCounts
#print axioms L27BudgetSupportInputs.curveBudget
#print axioms Wave41L27Inputs.stageOneSuccess
#print axioms Wave41L27Inputs.toRatedLeaf
#print axioms Wave41L27Inputs.loss_le_exp_ledger
#print axioms Wave41L27Inputs.reduction
#print axioms wave41Slots
#print axioms PaperResidualFor41.toFullyDischargedInputs
#print axioms PaperResidualFor41.l27_remaining
#print axioms serialized_assembled_balancedEnvelopeInfimum_from_wave41Inputs
#print axioms wave41RemainingFieldNames_exact

end Cogentic.RandomizedPaperEndpointWave41
