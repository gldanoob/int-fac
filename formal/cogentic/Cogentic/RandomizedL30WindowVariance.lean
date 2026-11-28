import Cogentic.RandomizedL30WindowDyadic

set_option maxHeartbeats 2000000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# L30: can a second moment localise the smooth numbers in the top window?

`Cogentic.RandomizedL30WindowDyadic` isolated the residual

```
WindowEquidistribution η θ p ε
```

(the top `η`-window `(p² - η p^{3/2}, p²]` contains a `θ / √p` fraction of the
global `y`-smooth count) and showed that it, together with the sharp global lower
bound, gives the window lower bound `WindowSmoothLower`.  The present file asks
whether the missing equidistribution can instead be obtained from a
**second-moment / variance upper bound** for the smooth-number indicator over the
top window, and answers the question honestly.

## What is proved

* **The Cauchy–Schwarz reduction** (`abs_card_filter_sub_mul_le`,
  `card_filter_lower_of_meanSquareDeviation`).  For a finite set `S`, a window
  predicate `W`, a density `ρ` and a budget `δ ≥ 0`, the mean-square deviation
  bound

  ```
  ∑_{m ∈ S} (1_W(m) - ρ)² ≤ δ² |S|
  ```

  implies the absolute frequency bound `|#(S ∩ W) - ρ|S|| ≤ δ |S|`, hence the
  lower bound `(ρ - δ)|S| ≤ #(S ∩ W)`.  This is the requested
  `global lower + variance bound → window lower` reduction: composing with a
  global first-moment lower bound `L ≤ |S|` gives `(ρ - δ)L ≤ #(S ∩ W)`.

* **The reduction is vacuous for an indicator.**  When the target density is at
  most `1/2`, *every* set already satisfies `ρ²|S| ≤ ∑ (1_W - ρ)²`
  (`meanSquareDeviation_ge_of_density_le_half`), and the bound is attained
  exactly by the empty window (`meanSquareDeviation_eq_of_empty`).  Hence a
  mean-square bound with nonnegative budget forces `ρ ≤ δ`
  (`delta_ge_density_of_meanSquareDeviation`), and the derived lower bound
  `(ρ - δ)|S|` is **nonpositive** (`meanSquareDeviation_lowerBound_nonpositive`).
  So no per-element second moment of the window indicator can give a positive
  fixed-window lower bound.  This is the exact obstruction.

* **The concrete paper-schedule obstruction**
  (`windowMeanSquareDeviation_forces_theta_le_delta`,
  `windowMeanSquareDeviation_bound_nonpositive`).  For the top window of density
  `θ / √p` and the global smooth set, any mean-square deviation bound with
  `0 ≤ δ` forces `θ ≤ δ`, so the transported lower bound
  `(θ - δ)/√p · #smooth` is nonpositive.  The existing variance modules
  (`CenteredSmoothVariance`, `CellPairMoment`, `CellAtomVariation`,
  `JointSmoothMoment`, `JointSmoothBulk`, `NearVarianceComplete`,
  `NearSmoothUpper`, `PairCentering`, `FixedPairCovariance`, and
  `CellCountConcentration`) are estimates of mean-square / covariance type, but
  for the **randomized coefficient field**; they therefore cannot supply the
  missing localisation either.  See Section 5 for the precise reading.

* **The smallest input that does suffice** (`WindowFrequencyClose`,
  `windowEquidistribution_of_frequencyClose`,
  `windowSmoothLower_of_sharpGlobal_of_frequencyClose`,
  `discountedWindowSmoothLower_of_globalLower_of_frequencyClose`).  It is the
  *absolute frequency* statement

  ```
  |#(W ∩ S) - (θ/√p) #S| ≤ (δ/√p) #S,
  ```

  i.e. a deviation bound on the *count*, not on the per-element squared
  indicator.  The mean-square bound does imply it (`δ ≥ 0`, same `δ`), but only
  in the vacuous regime `δ ≥ θ`.

* **The discounted global bound is too weak.**  The available global lower
  bound is in the `exp (-(1+ε)t)` normalisation, not the Dickman `ρ(u)`
  normalisation.  The ratio `exp (-(1+ε)t) / ρ(u)` tends to `0`
  (`tendsto_discounted_over_dickmanRho_zero`), so the discounted window bound
  obtained from the available global lower bound does *not* imply
  `WindowSmoothLower` for any constant.  The sharp global lower bound
  `GlobalSmoothLowerSharp` is a separate residual.

No `sorry`, `admit`, `axiom` or `native_decide` is used, no target is assumed,
and no count or mass is set to zero to prove the target.
-/

namespace Cogentic.RandomizedL30WindowVariance

open Filter Real
open scoped Classical BigOperators
open Cogentic.RandomizedL30Analytic
open Cogentic.RandomizedL30
open Cogentic.RandomizedL30Sub
open Cogentic.RandomizedL30Younis
open Cogentic.RandomizedL30Interval
open Cogentic.RandomizedL30SmoothDensity
open Cogentic.RandomizedL30Sharp
open Cogentic.RandomizedL30CentralCount
open Cogentic.RandomizedL30Dickman
open Cogentic.RandomizedL30RankinEuler
open Cogentic.RandomizedL30BuchstabProof
open Cogentic.RandomizedL30BuchstabSubInterval
open Cogentic.RandomizedL30WindowDyadic
open Cogentic.Randomized

noncomputable section

/-! ## 1. The Cauchy–Schwarz reduction -/

/-- **Cauchy–Schwarz frequency bound.**  A mean-square deviation bound for the
window indicator implies the absolute deviation bound for the window count. -/
theorem abs_card_filter_sub_mul_le {S : Finset ℕ} {W : ℕ → Prop} [DecidablePred W]
    {ρ δ : ℝ} (hδ : 0 ≤ δ)
    (hvar : (∑ m ∈ S, ((if W m then (1 : ℝ) else 0) - ρ) ^ 2) ≤
      δ ^ 2 * (S.card : ℝ)) :
    |((S.filter W).card : ℝ) - ρ * (S.card : ℝ)| ≤ δ * (S.card : ℝ) := by
  classical
  have hsum : (∑ m ∈ S, ((if W m then (1 : ℝ) else 0) - ρ)) =
      ((S.filter W).card : ℝ) - ρ * (S.card : ℝ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
      nsmul_eq_mul]
    ring
  have hcs : (∑ m ∈ S, ((if W m then (1 : ℝ) else 0) - ρ)) ^ 2 ≤
      (S.card : ℝ) * ∑ m ∈ S, ((if W m then (1 : ℝ) else 0) - ρ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq (s := S)
      (f := fun m : ℕ => ((if W m then (1 : ℝ) else 0) - ρ))
  have hN : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hsq : (∑ m ∈ S, ((if W m then (1 : ℝ) else 0) - ρ)) ^ 2 ≤
      (δ * (S.card : ℝ)) ^ 2 := by
    calc
      (∑ m ∈ S, ((if W m then (1 : ℝ) else 0) - ρ)) ^ 2
          ≤ (S.card : ℝ) * ∑ m ∈ S, ((if W m then (1 : ℝ) else 0) - ρ) ^ 2 := hcs
      _ ≤ (S.card : ℝ) * (δ ^ 2 * (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hvar hN
      _ = (δ * (S.card : ℝ)) ^ 2 := by ring
  have habs : |∑ m ∈ S, ((if W m then (1 : ℝ) else 0) - ρ)| ≤
      |δ * (S.card : ℝ)| := sq_le_sq.mp hsq
  rw [abs_of_nonneg (mul_nonneg hδ hN)] at habs
  rwa [hsum] at habs

/-- **Global lower bound plus second moment gives a window lower bound.**  This
is the requested reduction, stated for an abstract finite set: a first-moment
lower bound `L ≤ |S|` and a mean-square deviation bound with budget `δ` give
`(ρ - δ) L ≤ #(S ∩ W)`. -/
theorem card_filter_lower_of_meanSquareDeviation {S : Finset ℕ} {W : ℕ → Prop}
    [DecidablePred W] {ρ δ L : ℝ} (hδ : 0 ≤ δ) (hL0 : 0 ≤ L)
    (hL : L ≤ (S.card : ℝ))
    (hvar : (∑ m ∈ S, ((if W m then (1 : ℝ) else 0) - ρ) ^ 2) ≤
      δ ^ 2 * (S.card : ℝ)) :
    (ρ - δ) * L ≤ ((S.filter W).card : ℝ) := by
  have h := abs_card_filter_sub_mul_le hδ hvar
  have hlow : ρ * (S.card : ℝ) - δ * (S.card : ℝ) ≤ ((S.filter W).card : ℝ) := by
    have := (abs_le.mp h).1
    linarith
  by_cases hcoef : 0 ≤ ρ - δ
  · calc
      (ρ - δ) * L ≤ (ρ - δ) * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_left hL hcoef
      _ = ρ * (S.card : ℝ) - δ * (S.card : ℝ) := by ring
      _ ≤ ((S.filter W).card : ℝ) := hlow
  · have hneg : ρ - δ ≤ 0 := le_of_not_ge hcoef
    have hzero : (ρ - δ) * L ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg hL0
    exact hzero.trans (Nat.cast_nonneg _)

/-! ## 2. The obstruction: the indicator's mean square is minimised by the
empty window -/

/-- For a density `ρ ≤ 1/2`, the squared deviation of the indicator from `ρ` is
at least `ρ²` at every point.  Hence `ρ² |S|` is a universal lower bound for the
mean-square deviation. -/
theorem meanSquareDeviation_ge_of_density_le_half {S : Finset ℕ} {W : ℕ → Prop}
    [DecidablePred W] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) :
    ρ ^ 2 * (S.card : ℝ) ≤
      ∑ m ∈ S, ((if W m then (1 : ℝ) else 0) - ρ) ^ 2 := by
  classical
  have hpoint : ∀ m ∈ S, ρ ^ 2 ≤ ((if W m then (1 : ℝ) else 0) - ρ) ^ 2 := by
    intro m _
    by_cases h : W m
    · rw [if_pos h]
      nlinarith [hρ]
    · rw [if_neg h]
      nlinarith
  calc
    ρ ^ 2 * (S.card : ℝ) = ∑ _m ∈ S, ρ ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ ∑ m ∈ S, ((if W m then (1 : ℝ) else 0) - ρ) ^ 2 :=
      Finset.sum_le_sum hpoint

/-- The empty window attains the universal lower bound exactly: if `W` misses
`S`, the mean-square deviation is `ρ² |S|`. -/
theorem meanSquareDeviation_eq_of_empty {S : Finset ℕ} {W : ℕ → Prop}
    [DecidablePred W] {ρ : ℝ} (hempty : S.filter W = ∅) :
    (∑ m ∈ S, ((if W m then (1 : ℝ) else 0) - ρ) ^ 2) =
      ρ ^ 2 * (S.card : ℝ) := by
  classical
  have hnone : ∀ m ∈ S, ¬ W m := by
    intro m hm hW
    have hmem : m ∈ S.filter W := Finset.mem_filter.mpr ⟨hm, hW⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty m hmem
  have hcongr : ∀ m ∈ S, ((if W m then (1 : ℝ) else 0) - ρ) ^ 2 = ρ ^ 2 := by
    intro m hm
    rw [if_neg (hnone m hm)]
    ring
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  ring

/-- A mean-square deviation bound with nonnegative budget forces the budget to
dominate the density, once the density is at most `1/2` and `S` is nonempty. -/
theorem delta_ge_density_of_meanSquareDeviation {S : Finset ℕ} {W : ℕ → Prop}
    [DecidablePred W] {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) (hδ : 0 ≤ δ)
    (hN : 0 < S.card)
    (hvar : (∑ m ∈ S, ((if W m then (1 : ℝ) else 0) - ρ) ^ 2) ≤
      δ ^ 2 * (S.card : ℝ)) :
    ρ ≤ δ := by
  have hmin := meanSquareDeviation_ge_of_density_le_half (S := S) (W := W) hρ0 hρ
  have hNpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hN
  have hsq : ρ ^ 2 ≤ δ ^ 2 := by
    have h : ρ ^ 2 * (S.card : ℝ) ≤ δ ^ 2 * (S.card : ℝ) := hmin.trans hvar
    exact le_of_mul_le_mul_right h hNpos
  have habs : |ρ| ≤ |δ| := sq_le_sq.mp hsq
  rwa [abs_of_nonneg hρ0, abs_of_nonneg hδ] at habs

/-- **The per-element second-moment reduction is vacuous.**  Under the same
hypotheses, the lower bound produced by `card_filter_lower_of_meanSquareDeviation`
is nonpositive, so it gives no information about the window count. -/
theorem meanSquareDeviation_lowerBound_nonpositive {S : Finset ℕ} {W : ℕ → Prop}
    [DecidablePred W] {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) (hδ : 0 ≤ δ)
    (hN : 0 < S.card)
    (hvar : (∑ m ∈ S, ((if W m then (1 : ℝ) else 0) - ρ) ^ 2) ≤
      δ ^ 2 * (S.card : ℝ)) :
    (ρ - δ) * (S.card : ℝ) ≤ 0 := by
  have hρδ : ρ ≤ δ :=
    delta_ge_density_of_meanSquareDeviation hρ0 hρ hδ hN hvar
  have hnonpos : ρ - δ ≤ 0 := by linarith
  exact mul_nonpos_of_nonpos_of_nonneg hnonpos (Nat.cast_nonneg _)

/-! ## 3. The paper schedule: the top window as an indicator -/

/-- The mean-square deviation of the top-window indicator from its
equidistributed density `θ / √p`, over the global smooth orders. -/
def WindowMeanSquareDeviation (η θ δ : ℝ) (p : ℕ → ℝ) (err : ℝ) : Prop :=
  ∀ᶠ n in atTop,
    (∑ m ∈ globalSmoothOrders p (paperT p) (paperError err) n,
      ((if topWindowThreshold p η n < (m : ℝ) then (1 : ℝ) else 0)
        - θ / Real.sqrt (p n)) ^ 2) ≤
      (δ / Real.sqrt (p n)) ^ 2 *
        ((globalSmoothOrders p (paperT p) (paperError err) n).card : ℝ)

/-- The paper growth hypothesis makes `p` tend to infinity. -/
theorem tendsto_p_atTop_of_paper {p : ℕ → ℝ} (h : PaperDensityGrowth p) :
    Tendsto p atTop atTop := by
  have hexp : Tendsto (fun n => Real.exp (Real.log (p n))) atTop atTop :=
    Real.tendsto_exp_atTop.comp h.tendsto_log
  refine hexp.congr' ?_
  filter_upwards [h.eventually_sixteen] with n hn
  exact Real.exp_log (by linarith : (0 : ℝ) < p n)

/-- Consequently `√p` tends to infinity. -/
theorem tendsto_sqrt_p_atTop_of_paper {p : ℕ → ℝ} (h : PaperDensityGrowth p) :
    Tendsto (fun n => Real.sqrt (p n)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_p_atTop_of_paper h)

/-- **The concrete obstruction.**  On the paper schedule, if the top-window
indicator had a mean-square deviation bound with nonnegative budget `δ`, then
necessarily `θ ≤ δ`.  Thus the density can never exceed the deviation budget,
and the Cauchy–Schwarz bound is nonpositive. -/
theorem windowMeanSquareDeviation_forces_theta_le_delta {η θ δ B : ℝ}
    (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hB : 0 < B) {p : ℕ → ℝ}
    (h : PaperDensityGrowth p) {err : ℝ} (hglob : GlobalSmoothLower B p err)
    (hvar : WindowMeanSquareDeviation η θ δ p err) :
    θ ≤ δ := by
  have hpbig : ∀ᶠ n in atTop, 2 * θ ≤ Real.sqrt (p n) :=
    (tendsto_sqrt_p_atTop_of_paper h).eventually_ge_atTop (2 * θ)
  have hposN : ∀ᶠ n in atTop,
      0 < (globalSmoothOrders p (paperT p) (paperError err) n).card := by
    filter_upwards [hglob, h.eventually_sixteen] with n hg hn
    have hp0 : (0 : ℝ) < p n := by linarith
    have hprod : 0 < B * p n ^ 2 * Real.exp (-(1 + err) * paperT p n) := by
      positivity
    have hcardpos : (0 : ℝ) <
        ((globalSmoothOrders p (paperT p) (paperError err) n).card : ℝ) :=
      lt_of_lt_of_le hprod hg
    exact_mod_cast hcardpos
  have hevent : ∀ᶠ n : ℕ in atTop, θ ≤ δ := by
    filter_upwards [hvar, hpbig, hposN, h.eventually_sixteen] with n hv hbig hN hn
    have hp0 : (0 : ℝ) < p n := by linarith
    have hsqrtpos : 0 < Real.sqrt (p n) := Real.sqrt_pos.mpr hp0
    have hρ0 : 0 ≤ θ / Real.sqrt (p n) := div_nonneg hθ hsqrtpos.le
    have hρhalf : θ / Real.sqrt (p n) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hsqrtpos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hbig]
    have hδ0 : 0 ≤ δ / Real.sqrt (p n) := div_nonneg hδ hsqrtpos.le
    have hstep := delta_ge_density_of_meanSquareDeviation
      (S := globalSmoothOrders p (paperT p) (paperError err) n)
      (W := fun m : ℕ => topWindowThreshold p η n < (m : ℝ))
      hρ0 hρhalf hδ0 hN hv
    exact (div_le_div_iff_of_pos_right (a := θ) (b := δ) (c := Real.sqrt (p n))
      hsqrtpos).mp hstep
  obtain ⟨n, hn⟩ := hevent.exists
  exact hn

/-- **The transported lower bound is nonpositive.**  Once the mean-square
deviation bound holds, the window lower bound it produces has a nonpositive
coefficient, so it carries no information about the top window. -/
theorem windowMeanSquareDeviation_bound_nonpositive {η θ δ B : ℝ}
    (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hB : 0 < B) {p : ℕ → ℝ}
    (h : PaperDensityGrowth p) {err : ℝ} (hglob : GlobalSmoothLower B p err)
    (hvar : WindowMeanSquareDeviation η θ δ p err) :
    ∀ᶠ n in atTop,
      (θ - δ) / Real.sqrt (p n) *
        ((globalSmoothOrders p (paperT p) (paperError err) n).card : ℝ) ≤ 0 := by
  have hθδ : θ ≤ δ :=
    windowMeanSquareDeviation_forces_theta_le_delta hθ hδ hB h hglob hvar
  filter_upwards [(tendsto_p_atTop_of_paper h).eventually_gt_atTop 0] with n hp0
  have hsqrtpos : 0 < Real.sqrt (p n) := Real.sqrt_pos.mpr hp0
  have hnum : θ - δ ≤ 0 := by linarith
  have hcoef : (θ - δ) / Real.sqrt (p n) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum hsqrtpos.le
  exact mul_nonpos_of_nonpos_of_nonneg hcoef (Nat.cast_nonneg _)

/-! ## 4. The smallest input that does suffice: an absolute frequency bound -/

/-- The *count-level* equidistribution hypothesis: the top-window count differs
from its share by at most a `δ / √p` fraction of the global smooth count.  This
is the smallest input used by the reduction and is strictly stronger than the
mean-square bound of Section 2 in the regime where it is satisfiable. -/
def WindowFrequencyClose (η θ δ : ℝ) (p : ℕ → ℝ) (err : ℝ) : Prop :=
  ∀ᶠ n in atTop,
    |((globalWindowSmooth η p err n).card : ℝ)
        - (θ / Real.sqrt (p n)) *
            ((globalSmoothOrders p (paperT p) (paperError err) n).card : ℝ)| ≤
      (δ / Real.sqrt (p n)) *
        ((globalSmoothOrders p (paperT p) (paperError err) n).card : ℝ)

/-- The mean-square bound implies the absolute frequency bound (Cauchy–Schwarz),
but, by Section 2, only in the vacuous regime `δ ≥ θ`. -/
theorem windowFrequencyClose_of_meanSquareDeviation {η θ δ : ℝ} {p : ℕ → ℝ}
    {err : ℝ} (hδ : 0 ≤ δ) (hvar : WindowMeanSquareDeviation η θ δ p err) :
    WindowFrequencyClose η θ δ p err := by
  filter_upwards [hvar] with n hn
  have h := abs_card_filter_sub_mul_le
    (S := globalSmoothOrders p (paperT p) (paperError err) n)
    (W := fun m : ℕ => topWindowThreshold p η n < (m : ℝ))
    (ρ := θ / Real.sqrt (p n)) (δ := δ / Real.sqrt (p n))
    (div_nonneg hδ (Real.sqrt_nonneg _)) hn
  simpa [WindowFrequencyClose, globalWindowSmooth, mul_div_assoc] using h

/-- The absolute frequency bound gives `WindowEquidistribution` with the
correspondingly discounted constant. -/
theorem windowEquidistribution_of_frequencyClose {η θ δ : ℝ}
    {p : ℕ → ℝ} {err : ℝ} (hfreq : WindowFrequencyClose η θ δ p err) :
    WindowEquidistribution η (θ - δ) p err := by
  filter_upwards [hfreq] with n hn
  have hle : (θ - δ) / Real.sqrt (p n) *
      ((globalSmoothOrders p (paperT p) (paperError err) n).card : ℝ) ≤
      ((globalWindowSmooth η p err n).card : ℝ) := by
    have h1 := (abs_le.mp hn).1
    have hid : (θ - δ) / Real.sqrt (p n) *
        ((globalSmoothOrders p (paperT p) (paperError err) n).card : ℝ) =
        θ / Real.sqrt (p n) *
          ((globalSmoothOrders p (paperT p) (paperError err) n).card : ℝ) -
        δ / Real.sqrt (p n) *
          ((globalSmoothOrders p (paperT p) (paperError err) n).card : ℝ) := by
      ring
    rw [hid]
    linarith
  simpa [WindowEquidistribution] using hle

/-- **Sharp global lower bound plus frequency closeness gives the window lower
bound.**  This is the honest reduction to the exact residual. -/
theorem windowSmoothLower_of_sharpGlobal_of_frequencyClose {η θ δ B : ℝ}
    (hδθ : δ ≤ θ) (hη : η ≤ 1 / 2) {p : ℕ → ℝ}
    (h : PaperDensityGrowth p) {err : ℝ}
    (hglob : GlobalSmoothLowerSharp B p err)
    (hfreq : WindowFrequencyClose η θ δ p err) :
    WindowSmoothLower η ((θ - δ) * B) p err :=
  windowSmoothLower_of_sharpGlobal_of_equidistribution (sub_nonneg.mpr hδθ) hη h
    hglob (windowEquidistribution_of_frequencyClose hfreq)

/-- The discounted window lower bound: the top window contains
`C p^{3/2} exp (-(1+ε)t)` smooth orders.  This is what the *available*
(discounted) global lower bound can transport. -/
def DiscountedWindowSmoothLower (η C : ℝ) (p : ℕ → ℝ) (err : ℝ) : Prop :=
  ∀ᶠ n in atTop,
    C * p n ^ ((3 : ℝ) / 2) * Real.exp (-(1 + err) * paperT p n) ≤
      ((centralWindowSmooth η p err n).card : ℝ)

/-- Equidistribution plus the available global lower bound gives the discounted
window lower bound. -/
theorem discountedWindowSmoothLower_of_globalLower_of_equidistribution
    {η θ B : ℝ} (hθ : 0 ≤ θ) (hη : η ≤ 1 / 2) {p : ℕ → ℝ}
    (h : PaperDensityGrowth p) {err : ℝ}
    (hglob : GlobalSmoothLower B p err)
    (hequi : WindowEquidistribution η θ p err) :
    DiscountedWindowSmoothLower η (θ * B) p err := by
  have hp2 : ∀ᶠ n in atTop, (2 : ℝ) ≤ p n := by
    filter_upwards [h.eventually_sixteen] with n hn
    linarith
  filter_upwards [hglob, hequi, hp2] with n hg he hp
  have hp0 : (0 : ℝ) < p n := by linarith
  have hspos : 0 < Real.sqrt (p n) := Real.sqrt_pos.mpr hp0
  have hpow : p n ^ ((3 : ℝ) / 2) = p n * Real.sqrt (p n) :=
    Cogentic.RandomizedL30CentralCount.rpow_three_halves_eq (p n) hp0
  have hcoef : 0 ≤ θ / Real.sqrt (p n) := div_nonneg hθ (Real.sqrt_nonneg _)
  have h1 : (θ / Real.sqrt (p n)) *
        (B * p n ^ 2 * Real.exp (-(1 + err) * paperT p n)) ≤
      ((globalWindowSmooth η p err n).card : ℝ) :=
    (mul_le_mul_of_nonneg_left hg hcoef).trans he
  have hpdiv : p n ^ 2 / Real.sqrt (p n) = p n * Real.sqrt (p n) := by
    rw [div_eq_iff hspos.ne']
    nlinarith [Real.mul_self_sqrt hp0.le]
  have h2 : (θ / Real.sqrt (p n)) *
        (B * p n ^ 2 * Real.exp (-(1 + err) * paperT p n)) =
      (θ * B) * p n ^ ((3 : ℝ) / 2) *
        Real.exp (-(1 + err) * paperT p n) := by
    calc
      (θ / Real.sqrt (p n)) *
          (B * p n ^ 2 * Real.exp (-(1 + err) * paperT p n))
          = (θ * B * Real.exp (-(1 + err) * paperT p n)) *
              (p n ^ 2 / Real.sqrt (p n)) := by ring
      _ = (θ * B * Real.exp (-(1 + err) * paperT p n)) *
              (p n * Real.sqrt (p n)) := by rw [hpdiv]
      _ = (θ * B) * p n ^ ((3 : ℝ) / 2) *
              Real.exp (-(1 + err) * paperT p n) := by
            rw [hpow]
            ring
  rw [h2] at h1
  have heq := centralWindowSmooth_eq_globalWindowSmooth
    (p := p) (ε := err) (η := η) (n := n) hp hη
  rw [← heq] at h1
  change (θ * B) * p n ^ ((3 : ℝ) / 2) *
      Real.exp (-(1 + err) * paperT p n) ≤
    ((centralWindowSmooth η p err n).card : ℝ)
  exact h1

/-- **Discounted window lower bound from the available global lower bound and
frequency closeness.** -/
theorem discountedWindowSmoothLower_of_globalLower_of_frequencyClose
    {η θ δ B : ℝ} (hδθ : δ ≤ θ) (hη : η ≤ 1 / 2)
    {p : ℕ → ℝ} (h : PaperDensityGrowth p) {err : ℝ}
    (hglob : GlobalSmoothLower B p err)
    (hfreq : WindowFrequencyClose η θ δ p err) :
    DiscountedWindowSmoothLower η ((θ - δ) * B) p err :=
  discountedWindowSmoothLower_of_globalLower_of_equidistribution
    (sub_nonneg.mpr hδθ) hη h hglob
    (windowEquidistribution_of_frequencyClose hfreq)

/-- **The literal `global lower + mean-square variance → window lower`
reduction.**  Composing the Cauchy–Schwarz frequency bound with the discounted
transport gives a window lower bound from the available global lower bound and
the mean-square deviation bound.  By
`windowMeanSquareDeviation_forces_theta_le_delta` the hypothesis can hold only
when `θ ≤ δ`, so the resulting coefficient `θ - δ` is nonpositive. -/
theorem discountedWindowSmoothLower_of_globalLower_of_meanSquareDeviation
    {η θ δ B : ℝ} (hδ : 0 ≤ δ) (hδθ : δ ≤ θ) (hη : η ≤ 1 / 2)
    {p : ℕ → ℝ} (h : PaperDensityGrowth p) {err : ℝ}
    (hglob : GlobalSmoothLower B p err)
    (hvar : WindowMeanSquareDeviation η θ δ p err) :
    DiscountedWindowSmoothLower η ((θ - δ) * B) p err :=
  discountedWindowSmoothLower_of_globalLower_of_frequencyClose hδθ hη h hglob
    (windowFrequencyClose_of_meanSquareDeviation hδ hvar)

/-- **No mean-square bound with `δ < θ` exists.**  The obstruction in
contradictory form: on the paper schedule, a deviation budget below the density
`θ` is impossible for the top-window indicator. -/
theorem not_windowMeanSquareDeviation_of_delta_lt_theta {η θ δ B : ℝ}
    (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hB : 0 < B) {p : ℕ → ℝ}
    (h : PaperDensityGrowth p) {err : ℝ} (hglob : GlobalSmoothLower B p err)
    (hlt : δ < θ) :
    ¬ WindowMeanSquareDeviation η θ δ p err := by
  intro hvar
  have hθδ :=
    windowMeanSquareDeviation_forces_theta_le_delta hθ hδ hB h hglob hvar
  linarith

/-- **Sharp version of the literal reduction.**  With the sharp global lower
bound, the mean-square deviation bound gives `WindowSmoothLower` with constant
`(θ - δ) B`.  By the obstruction the hypothesis requires `θ ≤ δ`, so the
constant is nonpositive; this is exactly why the second-moment route cannot
reach the target. -/
theorem windowSmoothLower_of_sharpGlobal_of_meanSquareDeviation
    {η θ δ B : ℝ} (hδ : 0 ≤ δ) (hδθ : δ ≤ θ) (hη : η ≤ 1 / 2)
    {p : ℕ → ℝ} (h : PaperDensityGrowth p) {err : ℝ}
    (hglob : GlobalSmoothLowerSharp B p err)
    (hvar : WindowMeanSquareDeviation η θ δ p err) :
    WindowSmoothLower η ((θ - δ) * B) p err :=
  windowSmoothLower_of_sharpGlobal_of_frequencyClose hδθ hη h hglob
    (windowFrequencyClose_of_meanSquareDeviation hδ hvar)

/-! ## 5. Reading the existing variance modules

The variance modules in the tree fall into two groups, neither of which supplies
`WindowMeanSquareDeviation` or `WindowFrequencyClose`.

* **Randomized-estimator second moments.**  `CenteredSmoothVariance`
  (`centered_smooth_score_second`, `centered_smooth_score_decay`),
  `CellPairMoment`, `CellAtomVariation`, `JointSmoothMoment`,
  `JointSmoothBulk`, `NearVarianceComplete`, `NearSmoothUpper` and
  `PairCentering` all work inside the randomized sieve model: they bound sums of
  `twoFieldScore`, `twoFieldWeight`, `normalizedSmoothCovariance`,
  `pairGamma` or Gaussian bulk masses over `PrescribedRows` and
  `constructorCellMarks`.  Their conclusion is an accuracy statement for the
  random coefficient law, with the *deterministic* number of marks as the mean.
  In particular `CellCountConcentration.cell_count_score_error` proves
  `twoFieldSecond - 2 |X| μ + |X|² ≤ M²/(k d)` with `μ = |X|`, which is a
  concentration statement around the deterministic mark count, not a lower bound
  for it.

* **Deterministic pair corrections.**  `PairCentering.centered_pair_bound` and
  `FixedPairCovariance.fixed_central_insertions` are deterministic
  combinatorial estimates for the pair correction `pairGamma`; they control the
  size of a second-moment correction in the randomized construction, again with
  no reference to `globalSmoothOrders` or to the top window.

No theorem in the tree mentions `globalSmoothOrders`, `globalWindowSmooth` and
any of these covariance objects in the same statement, and none of them bounds
`∑_{m ∈ globalSmoothOrders} (1_W(m) - θ/√p)²`.  Even if such a bridge existed,
the obstruction of Section 2 shows that the mean-square form is unsatisfiable
with `δ < θ`, which is exactly the range needed for a positive window lower
bound.  The residual therefore remains the absolute frequency statement
`WindowFrequencyClose` (equivalently the equidistribution of
`RandomizedL30WindowDyadic`), together with the sharp global lower bound
`GlobalSmoothLowerSharp`.

-/

/-! ## 6. The discounted normalisation is strictly weaker than Dickman -/

/-- On the paper schedule the difference of the exponents
`(1+ε) t - u log u` tends to infinity. -/
theorem tendsto_discounted_exponent_of_paper {p : ℕ → ℝ} (h : PaperDensityGrowth p)
    {err : ℝ} (herr : 0 < err) :
    Tendsto (fun n => (1 + err) * paperT p n -
        paperDensityU p err n * Real.log (paperDensityU p err n)) atTop atTop := by
  have hT := tendsto_paperT_of_growth h
  have hc : 0 < err * (2 + err) / (1 + err) := by positivity
  have hbound : ∀ᶠ n in atTop,
      err * (2 + err) / (1 + err) * paperT p n ≤
        (1 + err) * paperT p n -
          paperDensityU p err n * Real.log (paperDensityU p err n) := by
    filter_upwards [h.eventually_sixteen, eventually_K_nonneg h herr,
      eventually_log_pos_of_growth h] with n hp hK hL
    have ht : 0 < paperT p n := by
      unfold paperT
      exact Real.sqrt_pos_of_pos (mul_pos hL (Real.log_pos (one_lt_log_of_sixteen hp)))
    have hid := paperDensityU_mul_log_eq hp herr
    have hu : paperDensityU p err n * Real.log (paperDensityU p err n) =
        (paperT p n -
          (Real.log (p n) / paperT p n) *
            (Real.log (Real.log (Real.log (p n))) +
              2 * Real.log (1 + err) - 2 * Real.log 2)) / (1 + err) := by
      rw [← hid]
      field_simp
    have hE : (1 + err) * paperT p n -
        paperDensityU p err n * Real.log (paperDensityU p err n) =
        (err * (2 + err) * paperT p n +
          (Real.log (p n) / paperT p n) *
            (Real.log (Real.log (Real.log (p n))) +
              2 * Real.log (1 + err) - 2 * Real.log 2)) / (1 + err) := by
      rw [hu]
      field_simp
      ring
    have hnonneg : 0 ≤ (Real.log (p n) / paperT p n) *
        (Real.log (Real.log (Real.log (p n))) +
          2 * Real.log (1 + err) - 2 * Real.log 2) :=
      mul_nonneg (div_nonneg hL.le (Real.sqrt_nonneg _)) hK
    have hden : (0 : ℝ) < 1 + err := by positivity
    have hnumle : err * (2 + err) * paperT p n ≤
        err * (2 + err) * paperT p n +
          (Real.log (p n) / paperT p n) *
            (Real.log (Real.log (Real.log (p n))) +
              2 * Real.log (1 + err) - 2 * Real.log 2) :=
      le_add_of_nonneg_right hnonneg
    have hstep : err * (2 + err) / (1 + err) * paperT p n ≤
        (err * (2 + err) * paperT p n +
          (Real.log (p n) / paperT p n) *
            (Real.log (Real.log (Real.log (p n))) +
              2 * Real.log (1 + err) - 2 * Real.log 2)) / (1 + err) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hnumle hden.le
    rw [hE]
    exact hstep
  exact tendsto_atTop_mono' atTop hbound (hT.const_mul_atTop hc)

/-- The discounted density is asymptotically negligible compared with the
Dickman density: `exp (-(1+ε)t) / ρ(u) → 0`.  Consequently a lower bound in the
discounted normalisation cannot imply the Dickman-normalised
`WindowSmoothLower` for any constant. -/
theorem tendsto_discounted_over_dickmanRho_zero {p : ℕ → ℝ}
    (h : PaperDensityGrowth p) {err : ℝ} (herr : 0 < err) :
    Tendsto (fun n => Real.exp (-(1 + err) * paperT p n) /
        dickmanRho (paperDensityU p err n)) atTop (nhds 0) := by
  have hE := tendsto_discounted_exponent_of_paper h herr
  have hneg : Tendsto (fun n => -((1 + err) * paperT p n -
      paperDensityU p err n * Real.log (paperDensityU p err n))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hE
  have hexp : Tendsto (fun n => Real.exp (-((1 + err) * paperT p n -
      paperDensityU p err n * Real.log (paperDensityU p err n)))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hneg
  refine hexp.congr' ?_
  filter_upwards with n
  simp only [dickmanRho]
  rw [← Real.exp_sub]
  congr 1
  ring

/-! ## 7. Axiom audit -/

#print axioms abs_card_filter_sub_mul_le
#print axioms card_filter_lower_of_meanSquareDeviation
#print axioms meanSquareDeviation_ge_of_density_le_half
#print axioms meanSquareDeviation_eq_of_empty
#print axioms delta_ge_density_of_meanSquareDeviation
#print axioms meanSquareDeviation_lowerBound_nonpositive
#print axioms tendsto_p_atTop_of_paper
#print axioms tendsto_sqrt_p_atTop_of_paper
#print axioms windowMeanSquareDeviation_forces_theta_le_delta
#print axioms windowMeanSquareDeviation_bound_nonpositive
#print axioms windowFrequencyClose_of_meanSquareDeviation
#print axioms windowEquidistribution_of_frequencyClose
#print axioms windowSmoothLower_of_sharpGlobal_of_frequencyClose
#print axioms discountedWindowSmoothLower_of_globalLower_of_equidistribution
#print axioms discountedWindowSmoothLower_of_globalLower_of_frequencyClose
#print axioms discountedWindowSmoothLower_of_globalLower_of_meanSquareDeviation
#print axioms not_windowMeanSquareDeviation_of_delta_lt_theta
#print axioms windowSmoothLower_of_sharpGlobal_of_meanSquareDeviation
#print axioms tendsto_discounted_exponent_of_paper
#print axioms tendsto_discounted_over_dickmanRho_zero

end

end Cogentic.RandomizedL30WindowVariance
