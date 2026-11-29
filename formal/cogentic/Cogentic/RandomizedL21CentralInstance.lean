import Cogentic.RandomizedL21_2ConcreteLeaf
import Cogentic.RandomizedL21_2ShortIntervalTransfer
import Cogentic.RandomizedL21_2CentralBin
import Cogentic.RandomizedL30WindowSieve
import Cogentic.RandomizedL30WindowConstruct
import Cogentic.RandomizedL30SharpGlobalLower

set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

/-!
# L21.2: the concrete central short-interval instance and its exact reduction

The Wave-27 L21.2 residual is the *specific* elementary instance

```
ShortIntervalSmoothCountLower elementaryX elementaryC elementaryX .
```

This file determines its status.  The instance is not a consequence of the
existing global smooth-density or parity machinery, and it is not a
small-cutoff artefact of the elementary sequences: it is the paper's central
short-interval Dickman lower bound at the elementary scale.  We prove the exact
reduction to the general sharp short-interval statement and isolate the
smallest missing analytic lemma.

## The reduction

The L30 short-interval sieve (`RandomizedL30WindowSieve`) isolates

```
ShortIntervalSmoothLower η δ p ε ,
```

the statement that every interval `(a,b]` of length `≥ η p^{3/2}` in the top
half `(p² - p^{3/2}/2, p²]` contains at least `(1-δ)(b-a) ρ(u)` `y`-smooth
integers, where `y = exp ((1+ε) t_p)` and `u = 2 log p / ((1+ε) t_p)`.  The
sharp endpoint is `η = 0`, `δ = 0`: no length loss and the exact Dickman
exponent.  The prime-bin construction of `RandomizedL30SharpGlobalLower` only
reaches the family `δ > 0`; the endpoint `δ = 0` is the residual.

We show that the elementary instance follows from this sharp endpoint at the
single rescaled centre

```
P_n = √(X_n + √X_n) .
```

The top half at height `P_n² = X_n + √X_n` contains the literal L21.2 window
`(X_n - √X_n, X_n + √X_n)`.  The L30 cutoff at `P_n` is
`exp (t_{P_n})` with `t_{P_n} = √(log P_n · log log P_n)`, and
`t_{P_n} ≤ c √(U log U) = c T_X` is proved here.  Hence every
`exp (t_{P_n})`-smooth integer is `exp (c T_X)`-smooth, and the sharp interval
count transfers to the literal L21.2 smooth count.

The demand comparison `√X exp (-R) ≤ (b-a) ρ(u)` is reduced to the elementary
exponent budget

```
paperDensityU P 0 n * log (paperDensityU P 0 n) ≤ R,
```

where `R = repLog elementaryC elementaryX`.  This is the bookkeeping estimate
comparing the rescaled Dickman exponent with the paper's density-normalization
logarithm.  It uses only the definitions of `kOf`, `spacingOf`, `bOf` and the
explicit elementary scale.

## What remains

The reduction is stated for two explicit residuals.  The analytic one is the
sharp endpoint `δ = 0`, `η = 0` at the rescaled centre, recorded as
`ElementaryRescaledDickmanLower`, equivalently the general sharp endpoint
`SharpShortIntervalDickmanLower` over all paper growth scales.  The second is
the elementary exponent budget `ElementaryExponentBudget`, a purely
real-variable comparison between the rescaled Dickman exponent and `repLog`;
the file proves the lower half of this budget (`k log k ≥ u₀ log u₀ + 2 u₀`)
and keeps the remaining comparison explicit rather than hiding it.  We also
instantiate the established obstructions at the elementary scale: the L30
character-sum/insertion guard is false for every `K ≥ 0`
(`not_eventually_centralWindowSupply_elementary`), and the powers-of-two
construction is insufficient in the elementary paper regime.  The exponent gap
of `RandomizedL30WindowConstruct` rules out the explicit square family at the
`p²` window.

No `sorry`, `admit`, `axiom` or `native_decide` is used, the target is not
assumed, and no count, mass or error is set to zero.
-/

noncomputable section

namespace Cogentic.RandomizedL21CentralInstance

open Filter Real
open scoped BigOperators ENNReal Classical

open Cogentic.RandomizedL21_2
open Cogentic.RandomizedL21_2Sub
open Cogentic.RandomizedL21_2Density
open Cogentic.RandomizedL21_2LocalCount
open Cogentic.RandomizedL21_2PaperLocal
open Cogentic.RandomizedL21_2ShortIntervalTransfer
open Cogentic.RandomizedL21_2Tent
open Cogentic.RandomizedL21_2Elementary
open Cogentic.RandomizedL21_2ConcreteLeaf
open Cogentic.RandomizedL21_2CentralBin
open Cogentic.RandomizedL30SmoothDensity
open Cogentic.RandomizedL30Interval
open Cogentic.RandomizedL30Dickman
open Cogentic.RandomizedL30BuchstabSubInterval
open Cogentic.RandomizedL30WindowSieve
open Cogentic.RandomizedL30WindowConstruct
open Cogentic.RandomizedL30SharpGlobalLower

/-! ## 1. The concrete residual -/

/-- The concrete L21.2 central short-interval smooth count. -/
def ElementaryCentralSmoothCount : Prop :=
  ShortIntervalSmoothCountLower elementaryX elementaryC elementaryX

/-- The instance, unfolded into the literal smooth short interval. -/
theorem elementaryCentralSmoothCount_iff_window :
    ElementaryCentralSmoothCount ↔
      ∀ᶠ n : ℕ in atTop,
        Real.sqrt (elementaryX n) *
            Real.exp (-(repLog elementaryC elementaryX n)) ≤
          shortSmoothCount (elementaryX n)
            (smoothCutoff elementaryC elementaryX n) := by
  unfold ElementaryCentralSmoothCount ShortIntervalSmoothCountLower
  rfl

/-- The instance is exactly the local smooth count `LocalSmoothCountLower`. -/
theorem elementaryCentralSmoothCount_iff_localCount :
    ElementaryCentralSmoothCount ↔
      LocalSmoothCountLower elementaryX elementaryC elementaryX :=
  (localSmoothCountLower_iff_shortInterval
    (p := elementaryX) (c := elementaryC) (X := elementaryX)
    (Eventually.of_forall elementaryX_gt_one)).symm

/-- The instance is exactly the explicit finite-set count. -/
theorem elementaryCentralSmoothCount_iff_setCount :
    ElementaryCentralSmoothCount ↔
      LocalSetCountLower elementaryX elementaryC elementaryX :=
  elementaryCentralSmoothCount_iff_localCount.trans
    localSmoothCountLower_iff_setCount

/-- The instance in the `smoothCountNear` normalisation. -/
theorem elementaryCentralSmoothCount_iff_smoothCountNear :
    ElementaryCentralSmoothCount ↔
      ∀ᶠ n : ℕ in atTop,
        Real.sqrt (elementaryX n) *
            Real.exp (-(repLog elementaryC elementaryX n)) ≤
          smoothCountNear elementaryX elementaryC elementaryX n := by
  simpa [LocalSmoothCountLower, repLog] using
    elementaryCentralSmoothCount_iff_localCount

/-- The instance forces a strictly positive literal smooth count at every large
band. -/
theorem elementaryCentralSmoothCount_pos
    (h : ElementaryCentralSmoothCount) :
    ∀ᶠ n : ℕ in atTop,
      0 < shortSmoothCount (elementaryX n)
        (smoothCutoff elementaryC elementaryX n) := by
  filter_upwards [h] with n hn
  exact lt_of_lt_of_le
    (demand_pos (c := elementaryC)
      (lt_trans zero_lt_one (elementaryX_gt_one n))) hn

/-- The demand is strictly positive. -/
theorem elementaryDemand_pos (n : ℕ) :
    0 < Real.sqrt (elementaryX n) *
      Real.exp (-(repLog elementaryC elementaryX n)) :=
  demand_pos (c := elementaryC)
    (lt_trans zero_lt_one (elementaryX_gt_one n))

/-! ## 2. The elementary profile as a paper growth scale -/

theorem elementaryX_pos (n : ℕ) : 0 < elementaryX n :=
  lt_trans zero_lt_one (elementaryX_gt_one n)

theorem elementaryX_exp_bandLog (n : ℕ) :
    Real.exp (bandLog elementaryX n) = elementaryX n := by
  rw [show bandLog elementaryX n = Real.log (elementaryX n) from rfl]
  exact Real.exp_log (elementaryX_pos n)

theorem elementaryX_ge_sixteen (n : ℕ) : 16 ≤ elementaryX n := by
  have hU : 3 ≤ bandLog elementaryX n := by
    rw [bandLog_elementaryX]
    exact elementaryU_ge_three n
  have h16 : (16 : ℝ) ≤ Real.exp 3 := by
    have hlog16 : Real.log 16 < 3 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      push_cast
      nlinarith [Real.log_two_lt_d9]
    calc (16 : ℝ) = Real.exp (Real.log 16) :=
          (Real.exp_log (by norm_num : (0 : ℝ) < 16)).symm
      _ ≤ Real.exp 3 := le_of_lt (Real.exp_lt_exp.mpr hlog16)
  calc (16 : ℝ) ≤ Real.exp 3 := h16
    _ ≤ Real.exp (bandLog elementaryX n) := Real.exp_le_exp.mpr hU
    _ = elementaryX n := by
        change Real.exp (Real.log (elementaryX n)) = elementaryX n
        exact Real.exp_log (elementaryX_pos n)

/-- `elementaryX` is a paper density growth scale. -/
theorem elementaryX_paperDensityGrowth : PaperDensityGrowth elementaryX := by
  refine ⟨?_, ?_⟩
  · exact Eventually.of_forall elementaryX_ge_sixteen
  · have h : Tendsto (fun n => bandLog elementaryX n) atTop atTop := by
      simpa [bandLog_elementaryX] using elementaryU_grows
    exact h

/-! ## 3. The rescaled centre and the literal window -/

/-- The rescaled height `Y = X + √X`. -/
def elementaryRescaleY (n : ℕ) : ℝ :=
  elementaryX n + Real.sqrt (elementaryX n)

/-- The rescaled centre `P = √(X + √X)`, so `P² = X + √X`. -/
def elementaryRescaleP (n : ℕ) : ℝ :=
  Real.sqrt (elementaryRescaleY n)

/-- The lower endpoint of the literal L21.2 window. -/
def elementaryWindowA (n : ℕ) : ℝ :=
  elementaryX n - Real.sqrt (elementaryX n)

/-- The upper endpoint of a half-open interval lying strictly inside the
literal L21.2 window. -/
def elementaryWindowB (n : ℕ) : ℝ :=
  elementaryX n + Real.sqrt (elementaryX n) - 1

theorem elementaryRescaleY_pos (n : ℕ) : 0 < elementaryRescaleY n := by
  unfold elementaryRescaleY
  have hX := elementaryX_pos n
  have hs : 0 ≤ Real.sqrt (elementaryX n) := Real.sqrt_nonneg _
  linarith

theorem elementaryRescaleP_pos (n : ℕ) : 0 < elementaryRescaleP n :=
  Real.sqrt_pos.mpr (elementaryRescaleY_pos n)

theorem elementaryRescaleP_sq (n : ℕ) :
    elementaryRescaleP n ^ 2 = elementaryRescaleY n :=
  Real.sq_sqrt (le_of_lt (elementaryRescaleY_pos n))

theorem elementaryWindowA_nonneg (n : ℕ) : 0 ≤ elementaryWindowA n := by
  unfold elementaryWindowA
  have hX : 1 ≤ elementaryX n := le_of_lt (elementaryX_gt_one n)
  have hs : Real.sqrt (elementaryX n) ≤ elementaryX n := by
    calc Real.sqrt (elementaryX n) ≤ Real.sqrt (elementaryX n ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith [elementaryX_gt_one n]
      _ = elementaryX n := Real.sqrt_sq (le_of_lt (elementaryX_pos n))
  linarith

theorem elementaryWindowB_pos (n : ℕ) : 0 < elementaryWindowB n := by
  unfold elementaryWindowB
  have hX1 : 1 ≤ elementaryX n := le_of_lt (elementaryX_gt_one n)
  have hs1 : (1 : ℝ) ≤ Real.sqrt (elementaryX n) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hX1
  linarith

theorem elementaryWindowB_le_rescale (n : ℕ) :
    elementaryWindowB n ≤ elementaryRescaleY n := by
  unfold elementaryWindowB elementaryRescaleY
  linarith

theorem elementaryWindowA_lt_B (n : ℕ) :
    elementaryWindowA n < elementaryWindowB n := by
  unfold elementaryWindowA elementaryWindowB
  have hs1 : (1 : ℝ) ≤ Real.sqrt (elementaryX n) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (le_of_lt (elementaryX_gt_one n))
  linarith

/-- The L21.2 window lies in the top half at the rescaled scale `P`. -/
theorem elementaryWindow_top_half (n : ℕ) (hX : 256 ≤ elementaryX n) :
    elementaryRescaleP n ^ 2 -
        elementaryRescaleP n ^ ((3 : ℝ) / 2) / 2 ≤ elementaryWindowA n := by
  set X := elementaryX n with hXdef
  set Y := elementaryRescaleY n with hYdef
  set P := elementaryRescaleP n with hPdef
  have hXpos : 0 < X := elementaryX_pos n
  have hYpos : 0 < Y := elementaryRescaleY_pos n
  have hPpos : 0 < P := elementaryRescaleP_pos n
  have hP2 : P ^ 2 = Y := elementaryRescaleP_sq n
  have hYX : X ≤ Y := by
    rw [hXdef, hYdef]
    unfold elementaryRescaleY
    have : 0 ≤ Real.sqrt (elementaryX n) := Real.sqrt_nonneg _
    linarith
  have hsqrtX_le_P : Real.sqrt X ≤ P := by
    apply Real.sqrt_le_sqrt
    rw [hXdef]
    unfold elementaryRescaleY
    have : 0 ≤ Real.sqrt (elementaryX n) := Real.sqrt_nonneg _
    linarith
  have hprod : X * Real.sqrt X ≤ Y * P :=
    mul_le_mul hYX hsqrtX_le_P (Real.sqrt_nonneg X) (le_of_lt hYpos)
  have hP3 : 4 * Real.sqrt X ≤ P ^ ((3 : ℝ) / 2) := by
    have hpow : P ^ ((3 : ℝ) / 2) = P * Real.sqrt P := by
      rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num]
      rw [Real.rpow_add hPpos, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hpow]
    have hsq_left : (4 * Real.sqrt X) ^ 2 = 16 * X := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hXpos)]
      ring
    have hsq_right : (P * Real.sqrt P) ^ 2 = Y * P := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hPpos), hP2]
    have hnonneg : 0 ≤ 4 * Real.sqrt X := by positivity
    have hprod_nonneg : 0 ≤ P * Real.sqrt P := by positivity
    have h16 : 16 * X ≤ X * Real.sqrt X := by
      have hsqrt256 : Real.sqrt 256 = (16 : ℝ) := by
        rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hs16 : (16 : ℝ) ≤ Real.sqrt X := by
        rw [← hsqrt256]
        exact Real.sqrt_le_sqrt hX
      nlinarith [hXpos]
    have hsq_le : (4 * Real.sqrt X) ^ 2 ≤ (P * Real.sqrt P) ^ 2 := by
      rw [hsq_left, hsq_right]
      linarith
    exact (sq_le_sq₀ hnonneg hprod_nonneg).mp hsq_le
  have hA : elementaryWindowA n = X - Real.sqrt X := rfl
  rw [hA]
  calc
    P ^ 2 - P ^ ((3 : ℝ) / 2) / 2 = Y - P ^ ((3 : ℝ) / 2) / 2 := by rw [hP2]
    _ ≤ Y - 4 * Real.sqrt X / 2 := by linarith
    _ = X - Real.sqrt X := by
        rw [hYdef]
        unfold elementaryRescaleY
        ring

/-! ## 4. The cutoff comparison -/

theorem elementaryC_lt_one : elementaryC < 1 := by
  unfold elementaryC
  rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem elementaryC_sq : elementaryC ^ 2 = 1 / 2 := by
  unfold elementaryC
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt h2
  field_simp [hspos.ne']
  nlinarith [hs]

theorem elementaryC_log : Real.log elementaryC = -(1 / 2) * Real.log 2 := by
  unfold elementaryC
  rw [Real.log_div one_ne_zero (by positivity)]
  rw [Real.log_sqrt (by norm_num), Real.log_one]
  ring

theorem elementaryT_sq (n : ℕ) :
    paperRate elementaryX n ^ 2 =
      bandLog elementaryX n * Real.log (bandLog elementaryX n) := by
  unfold paperRate
  rw [bandLog_elementaryX]
  exact Real.sq_sqrt (mul_nonneg (by linarith [elementaryU_ge_three n])
    (Real.log_nonneg (by linarith [elementaryU_ge_three n])))

theorem elementaryT_pos' (n : ℕ) : 0 < paperRate elementaryX n :=
  elementaryT_pos n

/-- `T_X < U + 1`. -/
theorem elementaryT_lt_U_add_one (n : ℕ) :
    paperRate elementaryX n < bandLog elementaryX n + 1 := by
  rw [bandLog_elementaryX]
  have hU3 : 3 ≤ elementaryU n := elementaryU_ge_three n
  have hU0 : 0 < elementaryU n := by linarith
  have hlog0 : 0 < Real.log (elementaryU n) := Real.log_pos (by linarith)
  have hlogle : Real.log (elementaryU n) ≤ elementaryU n :=
    Real.log_le_self hU0.le
  have hsq : paperRate elementaryX n ^ 2 =
      elementaryU n * Real.log (elementaryU n) := by
    unfold paperRate
    rw [bandLog_elementaryX]
    exact Real.sq_sqrt (mul_nonneg hU0.le hlog0.le)
  have hlt : elementaryU n * Real.log (elementaryU n) <
      (elementaryU n + 1) ^ 2 := by
    nlinarith
  have hTnn : 0 ≤ paperRate elementaryX n := le_of_lt (elementaryT_pos n)
  calc
    paperRate elementaryX n = Real.sqrt (paperRate elementaryX n ^ 2) :=
      (Real.sqrt_sq hTnn).symm
    _ < Real.sqrt ((elementaryU n + 1) ^ 2) :=
      Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [hsq]; exact hlt)
    _ = elementaryU n + 1 := Real.sqrt_sq (by linarith)

theorem one_lt_rOf_elementary (n : ℕ) :
    1 < rOf elementaryX elementaryC n := by
  have hTpos : 0 < paperRate elementaryX n := elementaryT_pos n
  have hcpos : 0 < elementaryC := elementaryC_pos
  have hB : 0 < BOf elementaryC elementaryX n := by
    unfold BOf logCutoff
    exact mul_pos hcpos hTpos
  unfold rOf UOf
  rw [one_lt_div hB]
  have hcT : elementaryC * paperRate elementaryX n ≤ paperRate elementaryX n := by
    nlinarith [elementaryC_le_one, hTpos]
  have h := elementaryT_lt_U_add_one n
  unfold BOf logCutoff
  linarith

/-- `r = (U+1)/(cT) > 1/c`. -/
theorem inv_elementaryC_lt_rOf (n : ℕ) :
    1 / elementaryC < rOf elementaryX elementaryC n := by
  have hcpos : 0 < elementaryC := elementaryC_pos
  have hTpos : 0 < paperRate elementaryX n := elementaryT_pos n
  have hden : 0 < elementaryC * paperRate elementaryX n := mul_pos hcpos hTpos
  unfold rOf UOf BOf logCutoff
  rw [lt_div_iff₀ hden]
  have hT : paperRate elementaryX n < bandLog elementaryX n + 1 :=
    elementaryT_lt_U_add_one n
  rw [show (1 / elementaryC) * (elementaryC * paperRate elementaryX n) =
      paperRate elementaryX n by field_simp [hcpos.ne']]
  exact hT

theorem kOf_elementary_pos (n : ℕ) : 0 < kOf elementaryX elementaryC n := by
  have hr := one_lt_rOf_elementary n
  have hr0 : 0 < rOf elementaryX elementaryC n := lt_trans zero_lt_one hr
  have hl : 0 < Real.log (rOf elementaryX elementaryC n) := Real.log_pos hr
  have hfac : 0 < 1 + 2 / Real.log (rOf elementaryX elementaryC n) := by
    have : 0 < 2 / Real.log (rOf elementaryX elementaryC n) := div_pos (by norm_num) hl
    linarith
  unfold kOf
  exact mul_pos hr0 hfac

theorem kOf_elementary_gt_one (n : ℕ) : 1 < kOf elementaryX elementaryC n := by
  have hr := one_lt_rOf_elementary n
  have hr0 : 0 < rOf elementaryX elementaryC n := lt_trans zero_lt_one hr
  have hl : 0 < Real.log (rOf elementaryX elementaryC n) := Real.log_pos hr
  have hfac : 1 < 1 + 2 / Real.log (rOf elementaryX elementaryC n) := by
    have : 0 < 2 / Real.log (rOf elementaryX elementaryC n) := div_pos (by norm_num) hl
    linarith
  unfold kOf
  calc (1 : ℝ) = 1 * 1 := by ring
    _ < rOf elementaryX elementaryC n * 1 := by
        nlinarith [hr]
    _ < rOf elementaryX elementaryC n *
          (1 + 2 / Real.log (rOf elementaryX elementaryC n)) :=
        mul_lt_mul_of_pos_left hfac hr0

theorem kOf_elementary_ge_exp_one (n : ℕ) :
    Real.exp 1 ≤ kOf elementaryX elementaryC n := by
  have hr := inv_elementaryC_lt_rOf n
  have hc1 : 1 < 1 / elementaryC := by
    rw [one_lt_div elementaryC_pos]
    exact elementaryC_lt_one
  have hr1 : 1 < rOf elementaryX elementaryC n := lt_trans hc1 hr
  have hr0 : 0 < rOf elementaryX elementaryC n := lt_trans zero_lt_one hr1
  have hlogpos : 0 < Real.log (rOf elementaryX elementaryC n) := Real.log_pos hr1
  have hlog_le : Real.log (rOf elementaryX elementaryC n) ≤
      rOf elementaryX elementaryC n - 1 := Real.log_le_sub_one_of_pos hr0
  have hk_eq : kOf elementaryX elementaryC n =
      rOf elementaryX elementaryC n +
        2 * rOf elementaryX elementaryC n / Real.log (rOf elementaryX elementaryC n) := by
    unfold kOf
    field_simp [hlogpos.ne']
  have hterm : (2 : ℝ) ≤
      2 * rOf elementaryX elementaryC n / Real.log (rOf elementaryX elementaryC n) := by
    rw [le_div_iff₀ hlogpos]
    nlinarith [Real.log_le_self (le_of_lt hr0)]
  have hk_ge : rOf elementaryX elementaryC n + 2 ≤ kOf elementaryX elementaryC n := by
    rw [hk_eq]
    linarith
  have hthree : (3 : ℝ) ≤ rOf elementaryX elementaryC n + 2 := by linarith
  have he : Real.exp 1 < 3 := Real.exp_one_lt_three
  linarith

theorem logk_elementary_ge_one (n : ℕ) :
    (1 : ℝ) ≤ Real.log (kOf elementaryX elementaryC n) := by
  have hk := kOf_elementary_ge_exp_one n
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (kOf elementaryX elementaryC n) :=
        Real.log_le_log (Real.exp_pos 1) hk

theorem elementary_k_mul_spacing (n : ℕ) :
    kOf elementaryX elementaryC n * spacingOf elementaryX elementaryC n =
      (bandLog elementaryX n + Real.log 2 / 2) /
        Real.log (kOf elementaryX elementaryC n) := by
  have hk : kOf elementaryX elementaryC n ≠ 0 := (kOf_elementary_pos n).ne'
  have hlpos : 0 < Real.log (kOf elementaryX elementaryC n) :=
    lt_of_lt_of_le zero_lt_one (logk_elementary_ge_one n)
  have hmpos : 0 < mOf elementaryX elementaryC n := by
    unfold mOf UOf
    apply div_pos
    · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hU : 3 ≤ bandLog elementaryX n := by
        rw [bandLog_elementaryX]
        exact elementaryU_ge_three n
      linarith
    · exact kOf_elementary_pos n
  unfold spacingOf mOf
  simp only [UOf, bandLog_elementaryX]
  field_simp [hk, hlpos.ne', hmpos.ne']

theorem elementary_b_div_two_spacing (n : ℕ) :
    bOf elementaryX elementaryC n / (2 * spacingOf elementaryX elementaryC n) =
      (1 + Real.log (kOf elementaryX elementaryC n)) / 2 := by
  have hk : kOf elementaryX elementaryC n ≠ 0 := (kOf_elementary_pos n).ne'
  have hlpos : 0 < Real.log (kOf elementaryX elementaryC n) :=
    lt_of_lt_of_le zero_lt_one (logk_elementary_ge_one n)
  have hmpos : 0 < mOf elementaryX elementaryC n := by
    unfold mOf UOf
    apply div_pos
    · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hU : 3 ≤ bandLog elementaryX n := by
        rw [bandLog_elementaryX]
        exact elementaryU_ge_three n
      linarith
    · exact kOf_elementary_pos n
  have hspos : 0 < spacingOf elementaryX elementaryC n := by
    unfold spacingOf
    exact div_pos hmpos hlpos
  have hnum : elementaryU n + Real.log 2 / 2 ≠ 0 := by
    have hU3 : 3 ≤ elementaryU n := elementaryU_ge_three n
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have htwo : elementaryU n * 2 + Real.log 2 ≠ 0 := by
    have hU3 : 3 ≤ elementaryU n := elementaryU_ge_three n
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  unfold bOf spacingOf mOf
  simp only [UOf, bandLog_elementaryX]
  field_simp [hk, hlpos.ne', hmpos.ne', hspos.ne', hnum, htwo]
  ring

/-- A coarse upper bound for `log k`: `log k ≤ U + 9`. -/
theorem log_k_elementary_le (n : ℕ) (hU : 1000 ≤ bandLog elementaryX n) :
    Real.log (kOf elementaryX elementaryC n) ≤ bandLog elementaryX n + 9 := by
  set U := bandLog elementaryX n with hUdef
  set T := paperRate elementaryX n with hTdef
  set r := rOf elementaryX elementaryC n with hrdef
  set k := kOf elementaryX elementaryC n with hkdef
  have hr := inv_elementaryC_lt_rOf n
  have hc1 : 1 < 1 / elementaryC := by
    rw [one_lt_div elementaryC_pos]
    exact elementaryC_lt_one
  have hr1 : 1 < r := lt_trans hc1 hr
  have hr0 : 0 < r := lt_trans zero_lt_one hr1
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr1
  have hlogr_ge : (1 / 4 : ℝ) ≤ Real.log r := by
    have hc_log := elementaryC_log
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_inv : Real.log (1 / elementaryC) = -Real.log elementaryC := by
      rw [Real.log_div one_ne_zero elementaryC_pos.ne', Real.log_one]
      ring
    have h1 : Real.log (1 / elementaryC) ≤ Real.log r :=
      Real.log_le_log (by positivity) (le_of_lt hr)
    rw [hlog_inv, hc_log] at h1
    linarith
  have hlogr_le : Real.log r ≤ U + 1 := by
    have hTpos : 0 < T := elementaryT_pos n
    have hTge_one : 1 ≤ T := by
      have hU3 : 3 ≤ elementaryU n := elementaryU_ge_three n
      have hlogU_ge_one : 1 ≤ Real.log (elementaryU n) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (elementaryU n) :=
              Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
      have hsq : T ^ 2 = elementaryU n * Real.log (elementaryU n) := by
        simpa [← hTdef, bandLog_elementaryX] using elementaryT_sq n
      have hsq_ge : 1 ≤ T ^ 2 := by
        rw [hsq]
        nlinarith [hU3, hlogU_ge_one]
      nlinarith [hTpos, hsq_ge]
    have hlogT_nonneg : 0 ≤ Real.log T := Real.log_nonneg hTge_one
    have hlogU1 : Real.log (U + 1) ≤ U := by
      have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < U + 1)
      linarith
    have hrw : r = (U + 1) / (elementaryC * T) := rfl
    rw [hrw]
    have hnum : 0 < U + 1 := by linarith
    have hden : 0 < elementaryC * T := mul_pos elementaryC_pos (elementaryT_pos n)
    rw [Real.log_div hnum.ne' hden.ne', Real.log_mul elementaryC_pos.ne' (ne_of_gt (elementaryT_pos n))]
    have hneglogc : -Real.log elementaryC < 1 := by
      rw [elementaryC_log]
      nlinarith [Real.log_two_lt_d9]
    linarith
  have hlogfac : Real.log (1 + 2 / Real.log r) ≤ 8 := by
    have hy : 0 < 2 / Real.log r := div_pos (by norm_num) hlogr_pos
    have h1 : Real.log (1 + 2 / Real.log r) ≤ 2 / Real.log r := by
      have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 2 / Real.log r)
      linarith
    have h2 : 2 / Real.log r ≤ 8 := by
      rw [div_le_iff₀ hlogr_pos]
      nlinarith
    linarith
  have hstep : Real.log k = Real.log r + Real.log (1 + 2 / Real.log r) := by
    rw [hkdef]
    unfold kOf
    rw [Real.log_mul hr0.ne' (by positivity)]
  rw [hstep]
  linarith

theorem elementary_k_mul_spacing_ge_inv40 (n : ℕ) (hU : 1000 ≤ bandLog elementaryX n) :
    (1 / 40 : ℝ) ≤ kOf elementaryX elementaryC n * spacingOf elementaryX elementaryC n := by
  set U := bandLog elementaryX n with hUdef
  set k := kOf elementaryX elementaryC n with hkdef
  have hkpos : 0 < k := kOf_elementary_pos n
  have hlogk_ge : 1 ≤ Real.log k := logk_elementary_ge_one n
  have hlogk_pos : 0 < Real.log k := lt_of_lt_of_le zero_lt_one hlogk_ge
  have hlogk_le : Real.log k ≤ U + 9 := log_k_elementary_le n hU
  have hlogk_le' : Real.log k ≤ bandLog elementaryX n + 9 := by
    simpa [hUdef] using hlogk_le
  have hUbig : 1000 ≤ bandLog elementaryX n := by
    simpa [hUdef] using hU
  rw [elementary_k_mul_spacing n]
  rw [le_div_iff₀ hlogk_pos]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h1 : (1 / 40 : ℝ) * Real.log k ≤
      (1 / 40) * (bandLog elementaryX n + 9) :=
    mul_le_mul_of_nonneg_left hlogk_le' (by norm_num)
  have h2 : (1 / 40 : ℝ) * (bandLog elementaryX n + 9) ≤
      bandLog elementaryX n + Real.log 2 / 2 := by
    nlinarith [hUbig, hlog2_pos, hlog2_le]
  linarith

theorem elementary_repLog_ge_klogk (n : ℕ) (hU : 1000 ≤ bandLog elementaryX n) :
    kOf elementaryX elementaryC n * Real.log (kOf elementaryX elementaryC n) ≤
      repLog elementaryC elementaryX n := by
  have hkpos : 0 < kOf elementaryX elementaryC n := kOf_elementary_pos n
  have hsp : (1 / 40 : ℝ) ≤
      kOf elementaryX elementaryC n * spacingOf elementaryX elementaryC n :=
    elementary_k_mul_spacing_ge_inv40 n hU
  have hratio : (1 : ℝ) ≤
      bOf elementaryX elementaryC n / (2 * spacingOf elementaryX elementaryC n) := by
    rw [elementary_b_div_two_spacing n]
    have := logk_elementary_ge_one n
    linarith
  unfold repLog representationLog
  have h12 : 0 ≤ Real.log 40 + Real.log
      (kOf elementaryX elementaryC n * spacingOf elementaryX elementaryC n) := by
    have hkpos' : 0 < kOf elementaryX elementaryC n *
        spacingOf elementaryX elementaryC n :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 40) hsp
    rw [← Real.log_mul (by norm_num : (40 : ℝ) ≠ 0) hkpos'.ne']
    apply Real.log_nonneg
    nlinarith [hsp]
  have h3 : 0 ≤ kOf elementaryX elementaryC n *
      Real.log (bOf elementaryX elementaryC n /
        (2 * spacingOf elementaryX elementaryC n)) :=
    mul_nonneg (le_of_lt hkpos) (Real.log_nonneg hratio)
  linarith

/-- The elementary `k log k` dominates `u₀ log u₀ + 2 u₀`, where
`u₀ = U/(cT)`.  This is the lower half of the exponent budget: the explicit
factor `1 + 2/log r` in `k` supplies the additive `2 u₀` slack. -/
theorem elementary_klogk_ge_u0 (n : ℕ) :
    (bandLog elementaryX n / (elementaryC * paperRate elementaryX n)) *
        Real.log (bandLog elementaryX n /
          (elementaryC * paperRate elementaryX n)) +
      2 * (bandLog elementaryX n / (elementaryC * paperRate elementaryX n)) ≤
    kOf elementaryX elementaryC n * Real.log (kOf elementaryX elementaryC n) := by
  set U := bandLog elementaryX n with hUdef
  set T := paperRate elementaryX n with hTdef
  set r := rOf elementaryX elementaryC n with hrdef
  set k := kOf elementaryX elementaryC n with hkdef
  set u0 := U / (elementaryC * T) with hu0def
  have hTpos : 0 < T := elementaryT_pos n
  have hcpos : 0 < elementaryC := elementaryC_pos
  have hdenpos : 0 < elementaryC * T := mul_pos hcpos hTpos
  have hr_gt : 1 / elementaryC < r := inv_elementaryC_lt_rOf n
  have hc1 : 1 < 1 / elementaryC := by
    rw [one_lt_div elementaryC_pos]
    exact elementaryC_lt_one
  have hr1 : 1 < r := lt_trans hc1 hr_gt
  have hr0 : 0 < r := lt_trans zero_lt_one hr1
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr1
  have hUpos : 0 < U := by
    rw [hUdef, bandLog_elementaryX]
    linarith [elementaryU_ge_three n]
  have hu0pos : 0 < u0 := by
    rw [hu0def]
    exact div_pos hUpos hdenpos
  have hTleU : T ≤ U := by
    have hsq : T ^ 2 = U * Real.log U := by
      simpa [← hTdef, ← hUdef] using elementaryT_sq n
    have hU3 : 3 ≤ U := by
      rw [hUdef, bandLog_elementaryX]
      exact elementaryU_ge_three n
    have hlogUle : Real.log U ≤ U := Real.log_le_self (by linarith)
    have hUpos : 0 < U := by linarith
    nlinarith [hsq, hTpos, hlogUle, hUpos]
  have hu0_ge_one : 1 ≤ u0 := by
    rw [hu0def, le_div_iff₀ hdenpos]
    have hcTleT : elementaryC * T ≤ T := by
      nlinarith [elementaryC_le_one, hTpos]
    nlinarith
  have hr_ge_u0 : u0 ≤ r := by
    rw [hu0def, hrdef]
    unfold rOf UOf BOf logCutoff
    exact div_le_div_of_nonneg_right (by linarith) hdenpos.le
  have hlogr_ge : Real.log u0 ≤ Real.log r :=
    Real.log_le_log hu0pos hr_ge_u0
  have hu0log_le : u0 * Real.log u0 ≤ r * Real.log r :=
    mul_le_mul hr_ge_u0 hlogr_ge (Real.log_nonneg hu0_ge_one) hr0.le
  have hk_eq : k = r * (1 + 2 / Real.log r) := rfl
  have hlogk_ge_logr : Real.log r ≤ Real.log k := by
    apply Real.log_le_log hr0
    rw [hk_eq]
    have hfac : 1 ≤ 1 + 2 / Real.log r := by
      have : 0 ≤ 2 / Real.log r := div_nonneg (by norm_num) hlogr_pos.le
      linarith
    calc r = r * 1 := by ring
      _ ≤ r * (1 + 2 / Real.log r) := mul_le_mul_of_nonneg_left hfac hr0.le
  have hklower : r * Real.log r + 2 * r ≤ k * Real.log k := by
    have hkey : 2 * r ≤ (2 * r / Real.log r) * Real.log k := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlogr_pos]
      have hmul : 2 * r * Real.log r ≤ 2 * r * Real.log k :=
        mul_le_mul_of_nonneg_left hlogk_ge_logr (by positivity : 0 ≤ 2 * r)
      linarith
    have hbase : r * Real.log r ≤ r * Real.log k :=
      mul_le_mul_of_nonneg_left hlogk_ge_logr hr0.le
    have hfull : k * Real.log k =
        r * Real.log k + (2 * r / Real.log r) * Real.log k := by
      rw [hk_eq]
      ring
    linarith
  linarith


/-! ## 5. The rescaled cutoff and the exponent budget -/

theorem elementaryRescaleY_factor (n : ℕ) :
    elementaryRescaleY n =
      elementaryX n * (1 + 1 / Real.sqrt (elementaryX n)) := by
  unfold elementaryRescaleY
  have hXpos : 0 < elementaryX n := elementaryX_pos n
  have hsq : Real.sqrt (elementaryX n) * Real.sqrt (elementaryX n) =
      elementaryX n := Real.mul_self_sqrt (le_of_lt hXpos)
  have hne : Real.sqrt (elementaryX n) ≠ 0 := (Real.sqrt_pos.mpr hXpos).ne'
  field_simp [hne]
  nlinarith [hsq]

theorem elementaryRescaleY_log_lower (n : ℕ) :
    bandLog elementaryX n ≤ Real.log (elementaryRescaleY n) := by
  set X := elementaryX n with hXdef
  set U := bandLog elementaryX n with hUdef
  have hXpos : 0 < X := elementaryX_pos n
  have hXeq : X = Real.exp U := by
    have hUlog : U = Real.log X := by simp [hUdef, hXdef, bandLog]
    rw [hUlog, Real.exp_log hXpos]
  have hfac : elementaryRescaleY n = X * (1 + 1 / Real.sqrt X) :=
    elementaryRescaleY_factor n
  have hfacpos : 0 < 1 + 1 / Real.sqrt X := by
    have hsqrtX_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXpos
    have : 0 ≤ 1 / Real.sqrt X := div_nonneg zero_le_one hsqrtX_pos.le
    linarith
  have hXlog : Real.log X = U := by rw [hXeq, Real.log_exp]
  rw [hfac, Real.log_mul hXpos.ne' hfacpos.ne', hXlog]
  have hη0 : 0 ≤ Real.log (1 + 1 / Real.sqrt X) := by
    apply Real.log_nonneg
    have hsqrtX_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXpos
    have : 0 ≤ 1 / Real.sqrt X := div_nonneg zero_le_one hsqrtX_pos.le
    linarith
  linarith

theorem elementaryRescaleY_log_upper (n : ℕ) :
    Real.log (elementaryRescaleY n) ≤ bandLog elementaryX n + 1 := by
  set X := elementaryX n with hXdef
  set U := bandLog elementaryX n with hUdef
  have hXpos : 0 < X := elementaryX_pos n
  have hXeq : X = Real.exp U := by
    have hUlog : U = Real.log X := by simp [hUdef, hXdef, bandLog]
    rw [hUlog, Real.exp_log hXpos]
  have hfac : elementaryRescaleY n = X * (1 + 1 / Real.sqrt X) :=
    elementaryRescaleY_factor n
  have hfacpos : 0 < 1 + 1 / Real.sqrt X := by
    have hsqrtX_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXpos
    have : 0 ≤ 1 / Real.sqrt X := div_nonneg zero_le_one hsqrtX_pos.le
    linarith
  have hXlog : Real.log X = U := by rw [hXeq, Real.log_exp]
  rw [hfac, Real.log_mul hXpos.ne' hfacpos.ne', hXlog]
  have hη1 : Real.log (1 + 1 / Real.sqrt X) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos hfacpos
    have hs1 : 1 / Real.sqrt X ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr hXpos)]
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (le_of_lt (elementaryX_gt_one n))
    linarith
  linarith

theorem elementaryRescaleP_log (n : ℕ) :
    Real.log (elementaryRescaleP n) =
      Real.log (elementaryRescaleY n) / 2 :=
  Real.log_sqrt (le_of_lt (elementaryRescaleY_pos n))

/-- A coarse upper bound for `log U`. -/
theorem log_U_le_quarter {U : ℝ} (hU : 100 ≤ U) : Real.log U ≤ U / 4 := by
  have hUpos : 0 < U := by linarith
  have hsqrtpos : 0 < Real.sqrt U := Real.sqrt_pos.mpr hUpos
  have h1 : Real.log U ≤ 2 * Real.sqrt U - 2 := by
    have h := Real.log_le_sub_one_of_pos hsqrtpos
    rw [Real.log_sqrt hUpos.le] at h
    linarith
  have hsq : Real.sqrt U ^ 2 = U := Real.sq_sqrt hUpos.le
  have hv : 10 ≤ Real.sqrt U := by
    nlinarith [hsq, Real.sqrt_nonneg U, sq_nonneg (10 - Real.sqrt U)]
  have h2 : 2 * Real.sqrt U - 2 ≤ U / 4 := by
    nlinarith [hsq, hv, sq_nonneg (Real.sqrt U - 10)]
  linarith

theorem elementary_paperT_rescale_le (n : ℕ) (hU100 : 100 ≤ bandLog elementaryX n) :
    paperT elementaryRescaleP n ≤ elementaryC * paperRate elementaryX n := by
  set X := elementaryX n with hXdef
  set U := bandLog elementaryX n with hUdef
  set Y := elementaryRescaleY n with hYdef
  set P := elementaryRescaleP n with hPdef
  set t := paperT elementaryRescaleP n with htdef
  have hUge : 3 ≤ U := by
    rw [hUdef]
    rw [bandLog_elementaryX]
    exact elementaryU_ge_three n
  have hU100' : 100 ≤ U := by simpa [hUdef] using hU100
  have hPpos : 0 < P := elementaryRescaleP_pos n
  have ht_nonneg : 0 ≤ t := by
    unfold t paperT
    exact Real.sqrt_nonneg _
  have hcT_nonneg : 0 ≤ elementaryC * paperRate elementaryX n :=
    mul_nonneg elementaryC_pos.le (elementaryT_pos n).le
  have hlogP : Real.log P = Real.log Y / 2 := elementaryRescaleP_log n
  have hlogY_low : U ≤ Real.log Y := elementaryRescaleY_log_lower n
  have hlogY_up : Real.log Y ≤ U + 1 := elementaryRescaleY_log_upper n
  have hlogP_low : U / 2 ≤ Real.log P := by
    rw [hlogP]; linarith
  have hlogP_up : Real.log P ≤ (U + 1) / 2 := by
    rw [hlogP]; linarith
  have hlogP_pos : 0 < Real.log P := by linarith
  have hloglogP_low : Real.log U - Real.log 2 ≤ Real.log (Real.log P) := by
    have h := Real.log_le_log (by linarith : 0 < U / 2) hlogP_low
    rw [Real.log_div (by linarith : U ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)] at h
    exact h
  have hloglogP_up : Real.log (Real.log P) ≤ Real.log U - Real.log 2 + 1 / U := by
    have hYpos : 0 < Y := elementaryRescaleY_pos n
    have hlogYpos : 0 < Real.log Y := by linarith
    have hlogY_le : Real.log Y ≤ U + 1 := hlogY_up
    have h1 : Real.log (Real.log Y) ≤ Real.log (U + 1) :=
      Real.log_le_log hlogYpos hlogY_le
    have hUpos : 0 < U := by linarith
    have h1p : 0 < 1 + 1 / U := by positivity
    have h2 : Real.log (U + 1) = Real.log U + Real.log (1 + 1 / U) := by
      rw [show U + 1 = U * (1 + 1 / U) by field_simp [hUpos.ne']]
      rw [Real.log_mul hUpos.ne' h1p.ne']
    have h3 : Real.log (1 + 1 / U) ≤ 1 / U := by
      have h := Real.log_le_sub_one_of_pos h1p
      linarith
    rw [hlogP, Real.log_div hlogYpos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    rw [h2] at h1
    linarith
  have ht_sq : t ^ 2 = Real.log P * Real.log (Real.log P) := by
    unfold t paperT
    apply Real.sq_sqrt
    have hlogU_ge_one : (1 : ℝ) ≤ Real.log U := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log U :=
            Real.log_le_log (Real.exp_pos 1)
              (by linarith [hUge, Real.exp_one_lt_three])
    have hlog2_le_one : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hloglogP_nonneg : 0 ≤ Real.log (Real.log P) := by linarith [hloglogP_low]
    exact mul_nonneg (le_of_lt hlogP_pos) hloglogP_nonneg
  have hcT_sq : (elementaryC * paperRate elementaryX n) ^ 2 =
      (1 / 2) * (U * Real.log U) := by
    rw [mul_pow, elementaryC_sq, elementaryT_sq n, hUdef]
  have ht_sq_le : t ^ 2 ≤ (elementaryC * paperRate elementaryX n) ^ 2 := by
    rw [ht_sq, hcT_sq]
    have hloglogP_le : Real.log (Real.log P) ≤ Real.log U - Real.log 2 + 1 / U :=
      hloglogP_up
    have hprod_le : Real.log P * Real.log (Real.log P) ≤
        ((U + 1) / 2) * (Real.log U - Real.log 2 + 1 / U) := by
      apply mul_le_mul hlogP_up hloglogP_le
      · have hlogU_ge_one : (1 : ℝ) ≤ Real.log U := by
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log U :=
                Real.log_le_log (Real.exp_pos 1)
                  (by linarith [hUge, Real.exp_one_lt_three])
        have hlog2_le_one : Real.log 2 ≤ 1 := by
          have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        linarith [hloglogP_low]
      · linarith
    have hlogU_le : Real.log U ≤ U / 4 := log_U_le_quarter hU100'
    have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hlog2_le : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hsmall : (U + 1) / (2 * U) ≤ 1 := by
      rw [div_le_one (by nlinarith : (0 : ℝ) < 2 * U)]
      linarith
    have hmain : ((U + 1) / 2) * (Real.log U - Real.log 2 + 1 / U) ≤
        (1 / 2) * (U * Real.log U) := by
      have hUpos : 0 < U := by linarith
      have hlogU0 : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
      have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have heq : ((U + 1) / 2) * (Real.log U - Real.log 2 + 1 / U) =
          ((U + 1) / 2) * (Real.log U - Real.log 2) +
            (U + 1) / (2 * U) := by
        field_simp [hUpos.ne']
      rw [heq]
      have hstep1 : ((U + 1) / 2) * (Real.log U - Real.log 2) +
          (U + 1) / (2 * U) ≤
          ((U + 1) / 2) * Real.log U - (U / 2) * Real.log 2 + 1 := by
        have hneg : ((U + 1) / 2) * (Real.log U - Real.log 2) ≤
            ((U + 1) / 2) * Real.log U - (U / 2) * Real.log 2 := by
          nlinarith [hlog2_nonneg]
        linarith
      have hstep2 : ((U + 1) / 2) * Real.log U - (U / 2) * Real.log 2 + 1 ≤
          (1 / 2) * (U * Real.log U) := by
        have hlogU_half : (1 / 2) * Real.log U ≤ U / 8 := by
          nlinarith [hlogU_le]
        have hlog2_term : (0.69 / 2) * U ≤ (U / 2) * Real.log 2 := by
          have hUhalf : 0 ≤ U / 2 := by linarith
          have := mul_le_mul_of_nonneg_left hlog2_gt.le hUhalf
          nlinarith
        nlinarith [hlogU_half, hlog2_term, hU100']
      linarith
    linarith
  exact (sq_le_sq₀ ht_nonneg hcT_nonneg).mp ht_sq_le

/-- The exponent budget: the rescaled Dickman exponent is at most the paper's
density-normalization logarithm. -/
def ElementaryExponentBudget : Prop :=
  ∀ᶠ n : ℕ in atTop,
    paperDensityU elementaryRescaleP 0 n *
        Real.log (paperDensityU elementaryRescaleP 0 n) ≤
      repLog elementaryC elementaryX n

/-! ## 6. The sharp general statement and the exact reduction -/

/-- The general sharp (`δ = 0`, `η = 0`) short-interval Dickman lower bound over
all paper growth scales.  This is the `δ = 0` endpoint of
`ShortIntervalSmoothLower`; the prime-bin construction reaches only `δ > 0`. -/
def SharpShortIntervalDickmanLower : Prop :=
  ∀ (p : ℕ → ℝ), PaperDensityGrowth p → ShortIntervalSmoothLower 0 0 p 0

/-- The smallest missing analytic lemma: the sharp endpoint at the single
rescaled centre `P = √(X + √X)`. -/
def ElementaryRescaledDickmanLower : Prop :=
  ShortIntervalSmoothLower 0 0 elementaryRescaleP 0

/-- The exact residual of the reduction: the sharp interval endpoint together
with the elementary exponent budget.  The budget is the real-variable
comparison `u log u ≤ repLog`; it is not an analytic smooth-number input. -/
def ElementaryCentralResidual : Prop :=
  ElementaryRescaledDickmanLower ∧ ElementaryExponentBudget

/-- `P = √(X + √X)` is itself a paper density growth scale. -/
theorem elementaryRescaleP_paperDensityGrowth : PaperDensityGrowth elementaryRescaleP := by
  refine ⟨?_, ?_⟩
  · filter_upwards [elementaryU_grows.eventually_ge_atTop (Real.log 256)]
      with n hU
    have hlog : Real.log 256 ≤ bandLog elementaryX n := by
      rw [bandLog_elementaryX]
      exact hU
    have hX : 256 ≤ elementaryX n := by
      have h := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_log (by norm_num : (0 : ℝ) < 256),
        elementaryX_exp_bandLog n] at h
    have hYX : elementaryX n ≤ elementaryRescaleY n := by
      unfold elementaryRescaleY
      have : 0 ≤ Real.sqrt (elementaryX n) := Real.sqrt_nonneg _
      linarith
    have hsqrt : Real.sqrt 256 ≤ Real.sqrt (elementaryX n) :=
      Real.sqrt_le_sqrt hX
    have hP : Real.sqrt (elementaryX n) ≤ elementaryRescaleP n :=
      Real.sqrt_le_sqrt hYX
    have h16 : Real.sqrt 256 = (16 : ℝ) := by
      rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  · have hU : Tendsto (fun n => bandLog elementaryX n) atTop atTop := by
      simpa [bandLog_elementaryX] using elementaryU_grows
    have hhalf : Tendsto (fun n => (1 / 2) * bandLog elementaryX n) atTop atTop :=
      hU.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    refine tendsto_atTop_mono' atTop ?_ hhalf
    filter_upwards with n
    rw [elementaryRescaleP_log n]
    have h := elementaryRescaleY_log_lower n
    linarith

theorem elementaryRescaledDickmanLower_of_sharp
    (h : SharpShortIntervalDickmanLower) : ElementaryRescaledDickmanLower :=
  h elementaryRescaleP elementaryRescaleP_paperDensityGrowth

theorem elementaryCentralSmoothCount_of_rescaled
    (hcount : ElementaryRescaledDickmanLower) (hbudget : ElementaryExponentBudget) :
    ElementaryCentralSmoothCount := by
  unfold ElementaryCentralSmoothCount ShortIntervalSmoothCountLower
  filter_upwards [hcount, hbudget, elementaryU_grows.eventually_ge_atTop 1000]
    with n hn hb hU
  have hX256 : 256 ≤ elementaryX n := by
    have hlog : Real.log 256 ≤ bandLog elementaryX n := by
      rw [bandLog_elementaryX]
      have hlog256 : Real.log 256 ≤ 1000 := by
        rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
        push_cast
        nlinarith [Real.log_two_lt_d9]
      linarith
    have := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 256),
      elementaryX_exp_bandLog n] at this
  have htop := elementaryWindow_top_half n hX256
  have hBle : elementaryWindowB n ≤ elementaryRescaleP n ^ 2 := by
    rw [elementaryRescaleP_sq]
    exact elementaryWindowB_le_rescale n
  have hlt : elementaryWindowA n < elementaryWindowB n :=
    elementaryWindowA_lt_B n
  have hlen : (0 : ℝ) * elementaryRescaleP n ^ ((3 : ℝ) / 2) ≤
      elementaryWindowB n - elementaryWindowA n := by
    have := elementaryWindowA_lt_B n
    nlinarith
  have hinst := hn (elementaryWindowA n) (elementaryWindowB n) htop hlt hBle hlen
  have hcut := elementary_paperT_rescale_le n (by
    rw [bandLog_elementaryX]
    linarith)
  have hcut' : Cogentic.RandomizedL30Analytic.smoothCutoff
        (paperT elementaryRescaleP) (paperError 0) n ≤
      smoothCutoff elementaryC elementaryX n := by
    apply Real.exp_le_exp.mpr
    simpa [Cogentic.RandomizedL30Analytic.smoothCutoff, smoothCutoff, logCutoff,
      paperError] using hcut
  have hsubset : ((Finset.Ioc ⌊elementaryWindowA n⌋₊ ⌊elementaryWindowB n⌋₊).filter
      (Cogentic.RandomizedL30Analytic.IsSmoothUpTo
        (Cogentic.RandomizedL30Analytic.smoothCutoff
          (paperT elementaryRescaleP) (paperError 0) n))) ⊆
      shortSmoothInterval (elementaryX n) (smoothCutoff elementaryC elementaryX n) := by
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hmIoc, hmsmooth⟩ := hm
    rw [Finset.mem_Ioc] at hmIoc
    obtain ⟨hlo, hhi⟩ := hmIoc
    rw [mem_shortSmoothInterval]
    refine ⟨?_, ?_, ?_⟩
    · exact hlo
    · apply Nat.lt_ceil.mpr
      have hmle : (m : ℝ) ≤ (⌊elementaryWindowB n⌋₊ : ℝ) := by
        exact_mod_cast hhi
      have hfloor : (⌊elementaryWindowB n⌋₊ : ℝ) ≤ elementaryWindowB n :=
        Nat.floor_le (le_of_lt (elementaryWindowB_pos n))
      have hB : elementaryWindowB n < elementaryX n + Real.sqrt (elementaryX n) := by
        unfold elementaryWindowB
        linarith
      linarith
    · intro q hq
      exact (hmsmooth q hq).trans hcut'
  have hcard : ((Finset.Ioc ⌊elementaryWindowA n⌋₊ ⌊elementaryWindowB n⌋₊).filter
      (Cogentic.RandomizedL30Analytic.IsSmoothUpTo
        (Cogentic.RandomizedL30Analytic.smoothCutoff
          (paperT elementaryRescaleP) (paperError 0) n))).card ≤
      shortSmoothCount (elementaryX n) (smoothCutoff elementaryC elementaryX n) := by
    unfold shortSmoothCount
    exact_mod_cast Finset.card_le_card hsubset
  have hdick : 0 ≤ dickmanRho (paperDensityU elementaryRescaleP 0 n) := by
    unfold dickmanRho
    positivity
  have hsqrt_nonneg : 0 ≤ Real.sqrt (elementaryX n) := Real.sqrt_nonneg _
  have hlen_sqrt : Real.sqrt (elementaryX n) ≤
      elementaryWindowB n - elementaryWindowA n := by
    unfold elementaryWindowB elementaryWindowA
    have hs : 1 ≤ Real.sqrt (elementaryX n) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (le_of_lt (elementaryX_gt_one n))
    linarith
  have hexp : Real.exp (-(repLog elementaryC elementaryX n)) ≤
      dickmanRho (paperDensityU elementaryRescaleP 0 n) := by
    unfold dickmanRho
    apply Real.exp_le_exp.mpr
    linarith [hb]
  have hdemand : Real.sqrt (elementaryX n) *
      Real.exp (-(repLog elementaryC elementaryX n)) ≤
      (1 - 0) * (elementaryWindowB n - elementaryWindowA n) *
        dickmanRho (paperDensityU elementaryRescaleP 0 n) := by
    have h1 : Real.sqrt (elementaryX n) * Real.exp (-(repLog elementaryC elementaryX n)) ≤
        Real.sqrt (elementaryX n) * dickmanRho (paperDensityU elementaryRescaleP 0 n) :=
      mul_le_mul_of_nonneg_left hexp hsqrt_nonneg
    have h2 : Real.sqrt (elementaryX n) * dickmanRho (paperDensityU elementaryRescaleP 0 n) ≤
        (elementaryWindowB n - elementaryWindowA n) *
          dickmanRho (paperDensityU elementaryRescaleP 0 n) :=
      mul_le_mul_of_nonneg_right hlen_sqrt hdick
    calc Real.sqrt (elementaryX n) * Real.exp (-(repLog elementaryC elementaryX n))
        ≤ Real.sqrt (elementaryX n) * dickmanRho (paperDensityU elementaryRescaleP 0 n) := h1
      _ ≤ (elementaryWindowB n - elementaryWindowA n) *
          dickmanRho (paperDensityU elementaryRescaleP 0 n) := h2
      _ = (1 - 0) * (elementaryWindowB n - elementaryWindowA n) *
          dickmanRho (paperDensityU elementaryRescaleP 0 n) := by ring
  exact hdemand.trans (hinst.trans hcard)

theorem elementaryCentralSmoothCount_of_sharp
    (h : SharpShortIntervalDickmanLower) (hbudget : ElementaryExponentBudget) :
    ElementaryCentralSmoothCount :=
  elementaryCentralSmoothCount_of_rescaled
    (elementaryRescaledDickmanLower_of_sharp h) hbudget

/-- The bundled exact residual gives the concrete instance. -/
theorem elementaryCentralSmoothCount_of_residual
    (h : ElementaryCentralResidual) : ElementaryCentralSmoothCount :=
  elementaryCentralSmoothCount_of_rescaled h.1 h.2

/-- The general sharp endpoint and the elementary budget give the bundled
residual. -/
theorem elementaryCentralResidual_of_sharp
    (h : SharpShortIntervalDickmanLower) (hbudget : ElementaryExponentBudget) :
    ElementaryCentralResidual :=
  ⟨elementaryRescaledDickmanLower_of_sharp h, hbudget⟩

/-- Monotonicity of the short-interval statement in the length parameter `η`:
the `η = 0` endpoint is the strongest form, since it imposes no length lower
bound. -/
theorem shortIntervalSmoothLower_mono_eta
    {η η' δ : ℝ} {p : ℕ → ℝ} {ε : ℝ}
    (hp : ∀ᶠ n : ℕ in atTop, 0 ≤ p n) (hη : η' ≤ η)
    (h : ShortIntervalSmoothLower η' δ p ε) :
    ShortIntervalSmoothLower η δ p ε := by
  filter_upwards [h, hp] with n hn hpn
  intro a b hlo hlt hb hlen
  exact hn a b hlo hlt hb
    (le_trans (mul_le_mul_of_nonneg_right hη (Real.rpow_nonneg hpn _)) hlen)

/-- The general sharp endpoint implies the L30 window lower bound at
`η = δ = 1/2` (the nonzero-`η` form used by the Buchstab reduction). -/
theorem windowSmoothLower_of_sharp
    (h : SharpShortIntervalDickmanLower) {p : ℕ → ℝ} (hp : PaperDensityGrowth p) :
    WindowSmoothLower (1 / 2) (1 / 2) p 0 := by
  have hmain : WindowSmoothLower (1 / 2) ((1 - 0) * (1 / 2)) p 0 :=
    windowSmoothLower_of_shortIntervalSmoothLower
      (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)
      hp
      (shortIntervalSmoothLower_mono_eta
        (hp.eventually_sixteen.mono fun n hn => by linarith)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (h p hp))
  simpa using hmain

/-! ## 7. The established obstructions at the elementary scale -/

/-- The L30 character-sum / insertion guard is false for every `K ≥ 0` at the
elementary paper scale: the central `√p`-window strip is narrower than the GRH
prime-counting error. -/
theorem not_eventually_centralWindowSupply_elementary
    {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) :
    ¬ CentralWindowSupply elementaryX ε K :=
  not_eventually_centralWindowSupply (p := elementaryX)
    elementaryX_paperDensityGrowth hε hK

/-- Powers of two are insufficient in the elementary paper regime: they supply
only `O (log X)` elements while the demand is `√X exp (-R) = X^{1/2-o(1)}`. -/
theorem not_powTwoCountLower_elementary_of_regime
    (R : Cogentic.RandomizedL21_2PaperLocal.PaperRegime elementaryX elementaryC elementaryX)
    {A : ℝ} (hA : 0 < A)
    (hp_bound : ∀ᶠ n : ℕ in atTop, elementaryX n ≤ elementaryX n ^ A) :
    ¬ PowTwoCountLower elementaryX elementaryC elementaryX :=
  not_powTwoCountLower_of_paperRegime (p := elementaryX) (c := elementaryC)
    (X := elementaryX) R hA
    (Eventually.of_forall fun n => (elementaryX_pos n).le) hp_bound

/-! ## Axiom audit -/

#print axioms elementaryCentralSmoothCount_iff_window
#print axioms elementaryCentralSmoothCount_iff_localCount
#print axioms elementaryCentralSmoothCount_iff_setCount
#print axioms elementaryCentralSmoothCount_pos
#print axioms elementaryX_paperDensityGrowth
#print axioms elementaryWindow_top_half
#print axioms elementary_paperT_rescale_le
#print axioms elementary_klogk_ge_u0
#print axioms elementary_repLog_ge_klogk
#print axioms elementaryRescaleP_paperDensityGrowth
#print axioms elementaryRescaledDickmanLower_of_sharp
#print axioms elementaryCentralSmoothCount_of_rescaled
#print axioms elementaryCentralSmoothCount_of_sharp
#print axioms elementaryCentralSmoothCount_of_residual
#print axioms elementaryCentralResidual_of_sharp
#print axioms windowSmoothLower_of_sharp
#print axioms not_eventually_centralWindowSupply_elementary
#print axioms not_powTwoCountLower_elementary_of_regime

end Cogentic.RandomizedL21CentralInstance
