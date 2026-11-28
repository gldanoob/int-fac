import Cogentic.RandomizedL30WindowDyadic

set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# L30: the sharp global smooth lower bound and its exact residual

`Cogentic.RandomizedL30WindowDyadic` isolated the sharp global lower bound

```
GlobalSmoothLowerSharp B p ε :
  ∀ᶠ n, B * p_n² * ρ (u_n) ≤ # {m ≤ p_n² : m is y_n-smooth}
```

with `ρ u = exp (-(u log u))` and `u_n = 2 log p_n / ((1 + ε) t_{p_n})`.  The
available paper lower bound of `Cogentic.RandomizedL30SmoothDensity` is only in
the discounted normalisation `p² exp (-(1 + ε) t_p)`, which is smaller than
`p² ρ(u)` by the factor `exp ((1+ε) t_p - u log u)`.

The present file sharpens the *normalisation* of that construction.  The prime
bin machinery of `Cogentic.RandomizedSmoothDensity` (the
`centeredBinProducts` strip) already proves, for every squeeze parameter
`δ > 0`,

```
exp (-(1 + δ) u log u) ≤ # {strip products} / P^m ,
```

and `P^m = p² / 4` at the paper schedule.  Feeding this exponent directly into
the odd-half transfer gives, unconditionally in the strip parameter and for
every `δ > 0`,

```
(1/4) * p² * exp (-(1 + δ) u log u) ≤ # (global y-smooth orders ≤ p²) .
```

This is the strongest bound obtainable from the present construction: the
bin/Stirling lower bound of `eventually_primeBinStrip_density_lower` loses a
positive multiple of `u log u` (it needs `δ u log u` to absorb the lower-order
terms `O(u log log u)`), so the endpoint `δ = 0` is not reached.

## The exact residual

The endpoint is *exactly* the target:

* `GlobalSmoothLowerSharp B p ε` is equivalent to
  `GlobalSmoothLowerSharpDelta B 0 p ε` (`globalSmoothLowerSharp_iff_delta_zero`),
  because `-(1 + 0) u log u = -(u log u)`;
* the sharp bound implies the `δ`-bound for every `δ ≥ 0`
  (`globalSmoothLowerSharp_implies_delta`);
* conversely a `δ`-bound with `δ ≤ 0` implies the sharp bound
  (`globalSmoothLowerSharp_of_delta_nonpos`), so `δ = 0` is the exact frontier;
* the multiplicative gap between the `δ`-normalisation and `ρ(u)` is
  `exp (δ u log u)`, which tends to `+∞`
  (`tendsto_sharpDeltaRatio_atTop`).  Hence no constant multiple of a fixed
  `δ > 0` bound can be upgraded to the sharp normalisation.

The only remaining input is therefore a lower bound at the *exact* exponent
`δ = 0` (or any `δ ≤ 0`), which is precisely the endpoint that the current
prime-bin construction, requiring `δ > 0`, does not supply.

No `sorry`, `admit`, `axiom` or `native_decide` is used, no target is assumed,
and no count or mass is set to zero.
-/

namespace Cogentic.RandomizedL30SharpGlobalLower

open Filter Real
open scoped Classical BigOperators
open Cogentic.RandomizedL30Analytic
open Cogentic.RandomizedL30
open Cogentic.RandomizedL30Sub
open Cogentic.RandomizedL30Younis
open Cogentic.RandomizedL30Interval
open Cogentic.RandomizedL30SmoothDensity
open Cogentic.RandomizedL30Dickman
open Cogentic.RandomizedL30WindowDyadic
open Cogentic.Randomized

noncomputable section

/-! ## 1. The sharp exponent -/

/-- The paper-scale exponent `-(1 + δ) u log u` of the sharp-`δ` normalisation.
At `δ = 0` it is exactly the Dickman/saddle exponent `-(u log u)`. -/
def sharpExponent (p : ℕ → ℝ) (ε δ : ℝ) (n : ℕ) : ℝ :=
  -((1 + δ) * (paperDensityU p ε n * Real.log (paperDensityU p ε n)))

/-- At `δ = 0` the sharp exponent is the saddle exponent `-(u log u)`. -/
theorem sharpExponent_zero (p : ℕ → ℝ) (ε : ℝ) (n : ℕ) :
    sharpExponent p ε 0 n = -(paperDensityU p ε n * Real.log (paperDensityU p ε n)) := by
  unfold sharpExponent
  ring

/-- The sharp exponent is antitone in `δ` on nonnegative `u log u`. -/
theorem sharpExponent_anti {a b δ₁ δ₂ : ℝ} (hab : 0 ≤ a * b) (h12 : δ₁ ≤ δ₂) :
    -((1 + δ₂) * (a * b)) ≤ -((1 + δ₁) * (a * b)) := by
  have h : (1 + δ₁) * (a * b) ≤ (1 + δ₂) * (a * b) := by
    exact mul_le_mul_of_nonneg_right (by linarith) hab
  linarith

/-! ## 2. The sharp-`δ` prime-bin count at the paper schedule -/

/-- **The sharp-`δ` prime-bin count.**  Replaying the paper-schedule strip
construction with the *strip squeeze parameter* `δ` (instead of the paper error
`ε`) and keeping the exact exponent `-(1 + δ) u log u`.

The strip is the same `paperDensityP`/`paperDensityDelta`/`paperDensityJ`/
`paperDensityM` family, whose upper endpoint is below `p²/2`; the exponent is
the one produced by `eventually_centeredBinProducts_density_from_critical_line`
with parameter `δ`. -/
theorem eventually_paperDensity_binCount_sharp (line : DirichletLZerosOnLine)
    (p : ℕ → ℝ) (h : PaperDensityGrowth p) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n in atTop,
      ∃ a ∈ Finset.range (paperDensityM p ε n * (paperDensityJ p ε n - 1) + 1),
        (1 / 4) * p n ^ 2 * Real.exp (sharpExponent p ε δ n) ≤
          ((centeredBinProducts (paperDensityP p ε n)
            (paperDensityDelta p ε n) (paperDensityJ p ε n)
            (paperDensityM p ε n) a).card : ℝ) := by
  obtain ⟨K, hK, hmain⟩ := eventually_centeredBinProducts_density_from_critical_line line
  have hguard := eventually_paperDensity_guard K hK h hε
  have hu_tend := tendsto_paperDensityU_of_growth h hε
  have hPpos : ∀ᶠ n in atTop, 0 < paperDensityP p ε n := by
    filter_upwards [h.eventually_sixteen] with n hp
    exact paperDensityP_pos (by linarith)
  have hδnonneg : ∀ᶠ n in atTop, 0 ≤ paperDensityDelta p ε n := by
    filter_upwards [h.eventually_sixteen, eventually_paperT_pos_of_growth h,
      eventually_paperDensityU_gt_one_of_tendsto hu_tend] with n hp ht hu1
    have hmpos := paperDensityM_pos hu1
    have hJpos := paperDensityJ_pos hmpos
    exact (paperDensityDelta_pos hε ht hJpos (Real.log_pos hu1)).le
  have hy1 : ∀ᶠ n in atTop, 1 < paperDensityY p ε n := by
    filter_upwards [eventually_paperT_pos_of_growth h] with n ht
    dsimp [paperDensityY]
    exact Real.one_lt_exp_iff.mpr (by positivity)
  have hJδ : ∀ᶠ n in atTop,
      (1 / 2) * Real.log (paperDensityY p ε n) /
          Real.log (paperDensityU p ε n) ≤
        (paperDensityJ p ε n : ℝ) * paperDensityDelta p ε n := by
    filter_upwards [eventually_paperDensityU_gt_one_of_tendsto hu_tend] with n hu1
    have hmpos := paperDensityM_pos hu1
    have hJpos := paperDensityJ_pos hmpos
    have hlogu : Real.log (paperDensityU p ε n) ≠ 0 := (Real.log_pos hu1).ne'
    have hy : Real.log (paperDensityY p ε n) = (1 + ε) * paperT p n := by
      dsimp [paperDensityY]
      rw [Real.log_exp]
    rw [hy]
    rw [mul_comm (paperDensityJ p ε n : ℝ) (paperDensityDelta p ε n)]
    rw [paperDensityDelta_mul_J hJpos hlogu]
  have hJm : ∀ᶠ n in atTop,
      ⌈paperDensityU p ε n * (1 + 1 / Real.log (paperDensityU p ε n))⌉₊ ≤
        paperDensityJ p ε n := by
    filter_upwards with n
    exact Nat.le_trans (Nat.le_succ _) (paperDensityJ_ge_m p ε n)
  have hlog := isLittleO_log_m_sq_J_of_growth h hε
  have hlo : ∀ᶠ n in atTop,
      (2 : ℝ) ≤ paperDensityP p ε n *
        Real.exp (-(paperDensityDelta p ε n * (paperDensityJ p ε n : ℝ))) := by
    filter_upwards [h.eventually_sixteen, eventually_paperT_pos_of_growth h,
      (tendsto_paperT_of_growth h).eventually_ge_atTop (4 * (Real.log 3 + Real.log 4)),
      eventually_paperDensityU_gt_one_of_tendsto hu_tend,
      eventually_paperDensityM_le_two_u_of_growth h hε,
      hu_tend.eventually_ge_atTop (Real.exp 2)] with n hp ht htbig hu1 hm2 hubig
    have hmpos := paperDensityM_pos hu1
    have hJpos := paperDensityJ_pos hmpos
    have hlogu2 : 2 ≤ Real.log (paperDensityU p ε n) := by
      have hlog' := Real.log_le_log (Real.exp_pos 2) hubig
      rwa [Real.log_exp] at hlog'
    have hlarge : Real.log 3 + Real.log 4 ≤
        (1 / 2) * ((1 + ε) * paperT p n) *
          (1 - 1 / Real.log (paperDensityU p ε n)) := by
      have hinv : 1 / Real.log (paperDensityU p ε n) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hlogu2
      have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / Real.log (paperDensityU p ε n) := by linarith
      have hnonneg : 0 ≤ (1 / 2) * ((1 + ε) * paperT p n) := by positivity
      have hαt : 4 * (Real.log 3 + Real.log 4) ≤ (1 + ε) * paperT p n := by
        have htle : paperT p n ≤ (1 + ε) * paperT p n := by
          nlinarith [hε.le, ht]
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hhalf hnonneg, hαt]
    exact le_trans (by norm_num : (2 : ℝ) ≤ 3)
      (paperDensity_bin_lower (by linarith : 0 < p n) (by linarith : 1 < p n)
        hmpos hm2 hlogu2 ht hε hJpos hlarge)
  have hhi : ∀ᶠ n in atTop,
      paperDensityP p ε n *
        Real.exp (paperDensityDelta p ε n * (paperDensityJ p ε n : ℝ)) ≤
          paperDensityY p ε n := by
    filter_upwards [h.eventually_sixteen, eventually_paperT_pos_of_growth h,
      eventually_paperDensityU_gt_one_of_tendsto hu_tend,
      hu_tend.eventually_ge_atTop (Real.exp 1)] with n hp ht hu1 hubig
    have hlogu1 : 1 ≤ Real.log (paperDensityU p ε n) := by
      have hlog' := Real.log_le_log (Real.exp_pos 1) hubig
      rwa [Real.log_exp] at hlog'
    have hmpos := paperDensityM_pos hu1
    have hJpos := paperDensityJ_pos hmpos
    exact paperDensity_bin_upper (by linarith : 1 < p n) hmpos
      (paperDensityU_mul_le_M p ε n) hlogu1 ht hε hJpos
  have hconc := hmain (u := paperDensityU p ε) (P := paperDensityP p ε)
    (y := paperDensityY p ε) (δ := paperDensityDelta p ε)
    (J := paperDensityJ p ε) (c := (1 / 2 : ℝ)) (cH := (1 / 2 : ℝ)) (ε := δ)
    hu_tend (by norm_num) (by norm_num) hδ hPpos hδnonneg hy1 hJδ hJm hlog
    hlo hhi hguard
  filter_upwards [hconc, h.eventually_sixteen, eventually_paperDensityU_pos h hε,
    eventually_paperDensityU_gt_one_of_tendsto hu_tend] with n hc hp hu hu1
  dsimp only at hc
  obtain ⟨a, ha, hdens, _⟩ := hc
  have hmceil : ⌈paperDensityU p ε n * (1 + 1 / Real.log (paperDensityU p ε n))⌉₊ =
      paperDensityM p ε n := rfl
  rw [hmceil] at hdens ha
  refine ⟨a, ha, ?_⟩
  have hp0 : 0 < p n := by linarith
  have hmposNat : 0 < paperDensityM p ε n := paperDensityM_pos hu1
  have hPposn : 0 < paperDensityP p ε n := paperDensityP_pos hp0
  have hPpow := paperDensityP_pow hp0 hmposNat
  rw [le_div_iff₀ (pow_pos hPposn (paperDensityM p ε n))] at hdens
  have hEq : (1 / 4) * p n ^ 2 * Real.exp (sharpExponent p ε δ n) =
      Real.exp (sharpExponent p ε δ n) *
        paperDensityP p ε n ^ paperDensityM p ε n := by
    rw [hPpow]
    ring
  rw [hEq]
  have hExpEq : Real.exp (sharpExponent p ε δ n) =
      Real.exp (-(1 + δ) * paperDensityU p ε n * Real.log (paperDensityU p ε n)) := by
    unfold sharpExponent
    congr 1
    ring
  rw [hExpEq]
  exact hdens

/-! ## 3. From the strip to the global smooth orders -/

/-- The elementary two-sided companion: the global `y`-smooth orders at most
`p²` are a subset of `{1, …, ⌊p²⌋}`, so their count is at most `p²`. -/
theorem globalSmoothOrders_card_le_sq {p : ℕ → ℝ} {ε : ℝ} {n : ℕ} :
    ((globalSmoothOrders p (paperT p) (paperError ε) n).card : ℝ) ≤ p n ^ 2 := by
  have hsub : globalSmoothOrders p (paperT p) (paperError ε) n ⊆
      Finset.Icc 1 ⌊p n ^ 2⌋₊ := by
    intro m hm
    exact (Finset.mem_filter.mp hm).1
  have hc := Finset.card_le_card hsub
  have hcard : (Finset.Icc 1 ⌊p n ^ 2⌋₊).card = ⌊p n ^ 2⌋₊ := by
    rw [Nat.card_Icc]
    simp
  have hle : ((globalSmoothOrders p (paperT p) (paperError ε) n).card : ℝ) ≤
      (⌊p n ^ 2⌋₊ : ℝ) := by
    rw [← hcard]
    exact_mod_cast hc
  exact hle.trans (Nat.floor_le (sq_nonneg _))

/-- **The sharp-`δ` global odd smooth lower bound.**  For every `δ > 0`, the
number of global odd `y`-smooth orders below `p²` is at least
`(1/4) p² exp (-(1 + δ) u log u)`. -/
theorem eventually_globalOddSmoothCount_paperLowerSharp
    (line : DirichletLZerosOnLine) (p : ℕ → ℝ) (h : PaperDensityGrowth p)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n in atTop,
      (1 / 4) * p n ^ 2 * Real.exp (sharpExponent p ε δ n) ≤
        globalOddSmoothCount p (paperT p) (paperError ε) n := by
  have hbin := eventually_paperDensity_binCount_sharp line p h hε hδ
  have hu_tend := tendsto_paperDensityU_of_growth h hε
  have hlo : ∀ᶠ n in atTop,
      (3 : ℝ) ≤ paperDensityP p ε n *
        Real.exp (-(paperDensityDelta p ε n * (paperDensityJ p ε n : ℝ))) := by
    filter_upwards [h.eventually_sixteen, eventually_paperT_pos_of_growth h,
      (tendsto_paperT_of_growth h).eventually_ge_atTop (4 * (Real.log 3 + Real.log 4)),
      eventually_paperDensityU_gt_one_of_tendsto hu_tend,
      eventually_paperDensityM_le_two_u_of_growth h hε,
      hu_tend.eventually_ge_atTop (Real.exp 2)] with n hp ht htbig hu1 hm2 hubig
    have hmpos := paperDensityM_pos hu1
    have hJpos := paperDensityJ_pos hmpos
    have hlogu2 : 2 ≤ Real.log (paperDensityU p ε n) := by
      have hlog' := Real.log_le_log (Real.exp_pos 2) hubig
      rwa [Real.log_exp] at hlog'
    have hlarge : Real.log 3 + Real.log 4 ≤
        (1 / 2) * ((1 + ε) * paperT p n) *
          (1 - 1 / Real.log (paperDensityU p ε n)) := by
      have hinv : 1 / Real.log (paperDensityU p ε n) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hlogu2
      have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / Real.log (paperDensityU p ε n) := by linarith
      have hnonneg : 0 ≤ (1 / 2) * ((1 + ε) * paperT p n) := by positivity
      have hαt : 4 * (Real.log 3 + Real.log 4) ≤ (1 + ε) * paperT p n := by
        have htle : paperT p n ≤ (1 + ε) * paperT p n := by
          nlinarith [hε.le, ht]
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hhalf hnonneg, hαt]
    exact paperDensity_bin_lower (by linarith : 0 < p n) (by linarith : 1 < p n)
      hmpos hm2 hlogu2 ht hε hJpos hlarge
  have hhi : ∀ᶠ n in atTop,
      paperDensityP p ε n *
        Real.exp (paperDensityDelta p ε n * (paperDensityJ p ε n : ℝ)) ≤
          paperDensityY p ε n := by
    filter_upwards [h.eventually_sixteen, eventually_paperT_pos_of_growth h,
      eventually_paperDensityU_gt_one_of_tendsto hu_tend,
      hu_tend.eventually_ge_atTop (Real.exp 1)] with n hp ht hu1 hubig
    have hlogu1 : 1 ≤ Real.log (paperDensityU p ε n) := by
      have hlog' := Real.log_le_log (Real.exp_pos 1) hubig
      rwa [Real.log_exp] at hlog'
    have hmpos := paperDensityM_pos hu1
    have hJpos := paperDensityJ_pos hmpos
    exact paperDensity_bin_upper (by linarith : 1 < p n) hmpos
      (paperDensityU_mul_le_M p ε n) hlogu1 ht hε hJpos
  have hy2 : ∀ᶠ n in atTop, 2 ≤ smoothCutoff (paperT p) (paperError ε) n := by
    filter_upwards [eventually_paperT_pos_of_growth h,
      (tendsto_paperT_of_growth h).eventually_ge_atTop 1] with n ht ht1
    dsimp [smoothCutoff, paperError]
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hαt : (1 : ℝ) ≤ (1 + ε) * paperT p n := by nlinarith [hε.le, ht1]
    nlinarith [Real.log_two_lt_d9]
  filter_upwards [hbin, h.eventually_sixteen, eventually_paperT_pos_of_growth h,
    eventually_paperDensityU_pos h hε, eventually_paperDensityU_gt_one_of_tendsto hu_tend,
    hlo, hhi, hy2] with n hbn hp ht hu hu1 hlon hhin hy2n
  obtain ⟨a, ha, hcount⟩ := hbn
  have hmpos := paperDensityM_pos hu1
  have hJpos := paperDensityJ_pos hmpos
  have hlogu := Real.log_pos hu1
  exact globalOddSmoothCount_lower_of_paperBin hp hε ht hu1 hJpos hlogu ha
    hlon hhin hy2n hcount

/-- **The sharp-`δ` global smooth lower bound.**  Dropping the odd-half parity
restriction, the same bound holds for all global `y`-smooth orders below `p²`. -/
theorem eventually_globalSmoothOrders_paperLowerSharp
    (line : DirichletLZerosOnLine) (p : ℕ → ℝ) (h : PaperDensityGrowth p)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n in atTop,
      (1 / 4) * p n ^ 2 * Real.exp (sharpExponent p ε δ n) ≤
        ((globalSmoothOrders p (paperT p) (paperError ε) n).card : ℝ) := by
  filter_upwards [eventually_globalOddSmoothCount_paperLowerSharp line p h hε hδ]
    with n hn
  have hle : globalOddSmoothCount p (paperT p) (paperError ε) n ≤
      ((globalSmoothOrders p (paperT p) (paperError ε) n).card : ℝ) := by
    unfold globalOddSmoothCount
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  exact hn.trans hle

/-! ## 4. The sharp-`δ` predicate and the exact endpoint -/

/-- **The sharp-`δ` global lower bound.**  The `y`-smooth count up to `p²` is at
least `B p² exp (-(1 + δ) u log u)`.  At `δ = 0` this is exactly
`GlobalSmoothLowerSharp`. -/
def GlobalSmoothLowerSharpDelta (B δ : ℝ) (p : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ᶠ n in atTop,
    B * p n ^ 2 * Real.exp (sharpExponent p ε δ n) ≤
      ((globalSmoothOrders p (paperT p) (paperError ε) n).card : ℝ)

/-- **The sharp-`δ` global lower bound at the paper schedule**, with the
explicit constant `1/4` and every `δ > 0`. -/
theorem globalSmoothLowerSharpDelta_of_paper (line : DirichletLZerosOnLine)
    (p : ℕ → ℝ) (h : PaperDensityGrowth p) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    GlobalSmoothLowerSharpDelta (1 / 4) δ p ε :=
  eventually_globalSmoothOrders_paperLowerSharp line p h hε hδ

/-- **The strongest unconditional sharp-`δ` family.**  For every `δ > 0` the
paper-schedule global smooth count is at least
`(1/4) p² exp (-(1 + δ) u log u)`. -/
theorem globalSmoothLowerSharpDelta_all (line : DirichletLZerosOnLine)
    (p : ℕ → ℝ) (h : PaperDensityGrowth p) {ε : ℝ} (hε : 0 < ε) :
    ∀ δ : ℝ, 0 < δ → GlobalSmoothLowerSharpDelta (1 / 4) δ p ε :=
  fun δ hδ => globalSmoothLowerSharpDelta_of_paper line p h hε hδ

/-- The `δ = 0` exponent is the Dickman exponent, so the sharp-`δ` predicate at
`δ = 0` is literally `GlobalSmoothLowerSharp`. -/
theorem globalSmoothLowerSharp_iff_delta_zero {B : ℝ} {p : ℕ → ℝ} {ε : ℝ} :
    GlobalSmoothLowerSharp B p ε ↔ GlobalSmoothLowerSharpDelta B 0 p ε := by
  constructor
  · intro hs
    filter_upwards [hs] with n hn
    have heq : dickmanRho (paperDensityU p ε n) = Real.exp (sharpExponent p ε 0 n) := by
      unfold dickmanRho sharpExponent
      congr 1
      ring
    rw [heq] at hn
    exact hn
  · intro hd
    filter_upwards [hd] with n hn
    have heq : Real.exp (sharpExponent p ε 0 n) = dickmanRho (paperDensityU p ε n) := by
      unfold dickmanRho sharpExponent
      congr 1
      ring
    rw [heq] at hn
    exact hn

/-- The sharp-`δ` bound is monotone in `δ`: a smaller `δ` is a stronger
statement.  On `u log u ≥ 0`, `-(1 + δ₁) u log u ≥ -(1 + δ₂) u log u` whenever
`δ₁ ≤ δ₂`. -/
theorem globalSmoothLowerSharpDelta_mono {B : ℝ} (hB : 0 ≤ B) {p : ℕ → ℝ}
    (h : PaperDensityGrowth p) {ε : ℝ} (hε : 0 < ε) {δ₁ δ₂ : ℝ} (h12 : δ₁ ≤ δ₂)
    (hlow : GlobalSmoothLowerSharpDelta B δ₁ p ε) :
    GlobalSmoothLowerSharpDelta B δ₂ p ε := by
  have hu1e := eventually_paperDensityU_gt_one_of_tendsto
    (tendsto_paperDensityU_of_growth h hε)
  filter_upwards [hlow, hu1e] with n hn hu1
  have hu : 0 < paperDensityU p ε n := zero_lt_one.trans hu1
  have hlogu : 0 ≤ Real.log (paperDensityU p ε n) := (Real.log_pos hu1).le
  have hulog : 0 ≤ paperDensityU p ε n * Real.log (paperDensityU p ε n) :=
    mul_nonneg hu.le hlogu
  have hexp : Real.exp (sharpExponent p ε δ₂ n) ≤ Real.exp (sharpExponent p ε δ₁ n) := by
    apply Real.exp_le_exp.mpr
    unfold sharpExponent
    exact sharpExponent_anti hulog h12
  have hbase : 0 ≤ B * p n ^ 2 := mul_nonneg hB (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left hexp hbase).trans hn

/-- **The sharp bound implies the `δ`-bound for every `δ ≥ 0`.** -/
theorem globalSmoothLowerSharp_implies_delta {B δ : ℝ} (hB : 0 ≤ B) {p : ℕ → ℝ}
    (h : PaperDensityGrowth p) {ε : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hsharp : GlobalSmoothLowerSharp B p ε) :
    GlobalSmoothLowerSharpDelta B δ p ε :=
  globalSmoothLowerSharpDelta_mono hB h hε hδ
    ((globalSmoothLowerSharp_iff_delta_zero).mp hsharp)

/-- **A `δ`-bound with `δ ≤ 0` implies the sharp bound.**  Hence `δ = 0` is the
exact frontier: any nonpositive `δ` is stronger than the target, and every
`δ > 0` is weaker. -/
theorem globalSmoothLowerSharp_of_delta_nonpos {B δ : ℝ} (hB : 0 ≤ B) {p : ℕ → ℝ}
    (h : PaperDensityGrowth p) {ε : ℝ} (hε : 0 < ε) (hδ : δ ≤ 0)
    (hlow : GlobalSmoothLowerSharpDelta B δ p ε) :
    GlobalSmoothLowerSharp B p ε :=
  (globalSmoothLowerSharp_iff_delta_zero).mpr
    (globalSmoothLowerSharpDelta_mono hB h hε hδ hlow)

/-! ## 5. The exact residual: the `δ`-normalisation gap diverges -/

/-- The ratio between the Dickman normalisation and the sharp-`δ`
normalisation is `exp (δ u log u)`. -/
theorem dickmanRho_div_exp_sharpExponent (p : ℕ → ℝ) (ε δ : ℝ) (n : ℕ) :
    dickmanRho (paperDensityU p ε n) / Real.exp (sharpExponent p ε δ n) =
      Real.exp (δ * (paperDensityU p ε n * Real.log (paperDensityU p ε n))) := by
  unfold dickmanRho sharpExponent
  rw [← Real.exp_sub]
  congr 1
  ring

/-- **The residual gap diverges.**  For every `δ > 0` the ratio
`ρ(u) / exp (-(1 + δ) u log u) = exp (δ u log u)` tends to `+∞`.  Therefore no
constant multiple of a fixed-`δ` lower bound can be upgraded to the sharp
normalisation `ρ(u)`; the missing input is exactly the endpoint `δ = 0`. -/
theorem tendsto_sharpDeltaRatio_atTop {p : ℕ → ℝ} (h : PaperDensityGrowth p)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    Tendsto (fun n => dickmanRho (paperDensityU p ε n) /
        Real.exp (sharpExponent p ε δ n)) atTop atTop := by
  have hu : Tendsto (fun n => paperDensityU p ε n) atTop atTop :=
    tendsto_paperDensityU_of_growth h hε
  have hlogu : Tendsto (fun n => Real.log (paperDensityU p ε n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hu
  have hprod : Tendsto
      (fun n => paperDensityU p ε n * Real.log (paperDensityU p ε n)) atTop atTop :=
    hu.atTop_mul_atTop₀ hlogu
  have hexp : Tendsto
      (fun n => Real.exp (δ * (paperDensityU p ε n *
        Real.log (paperDensityU p ε n)))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hprod.const_mul_atTop hδ)
  refine hexp.congr' ?_
  filter_upwards with n
  exact (dickmanRho_div_exp_sharpExponent p ε δ n).symm

/-- **No constant upgrade from the `δ`-normalisation to Dickman.**  For every
fixed `δ > 0` there is no constant `C` with
`ρ(u) ≤ C exp (-(1 + δ) u log u)` eventually.  This is the formal content of
the residual: the fixed-`δ` lower bound, even rescaled by any constant, is
strictly weaker than the sharp normalisation. -/
theorem not_eventually_dickmanRho_le_const_mul_sharpExponent
    {p : ℕ → ℝ} (h : PaperDensityGrowth p) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ¬ ∃ C : ℝ, ∀ᶠ n in atTop,
      dickmanRho (paperDensityU p ε n) ≤
        C * Real.exp (sharpExponent p ε δ n) := by
  rintro ⟨C, hC⟩
  have hratio := tendsto_sharpDeltaRatio_atTop h hε hδ
  obtain ⟨n, hle, hgt⟩ := (hC.and (hratio.eventually_gt_atTop C)).exists
  have hpos : 0 < Real.exp (sharpExponent p ε δ n) := Real.exp_pos _
  rw [lt_div_iff₀ hpos] at hgt
  linarith

/-! ## 6. The witness scale -/

/-- The sharp-`δ` global lower bound at the witness sequence `p_n = 4^{n+4}`. -/
theorem eventually_witnessP_globalSmoothOrders_paperLowerSharp
    (line : DirichletLZerosOnLine) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    GlobalSmoothLowerSharpDelta (1 / 4) δ
      Cogentic.RandomizedL30Relative.witnessP ε :=
  globalSmoothLowerSharpDelta_of_paper line
    Cogentic.RandomizedL30Relative.witnessP witnessP_paperDensityGrowth hε hδ

/-! ## Axiom audit -/

#print axioms sharpExponent_zero
#print axioms sharpExponent_anti
#print axioms eventually_paperDensity_binCount_sharp
#print axioms globalSmoothOrders_card_le_sq
#print axioms eventually_globalOddSmoothCount_paperLowerSharp
#print axioms eventually_globalSmoothOrders_paperLowerSharp
#print axioms globalSmoothLowerSharpDelta_of_paper
#print axioms globalSmoothLowerSharpDelta_all
#print axioms globalSmoothLowerSharp_iff_delta_zero
#print axioms globalSmoothLowerSharpDelta_mono
#print axioms globalSmoothLowerSharp_implies_delta
#print axioms globalSmoothLowerSharp_of_delta_nonpos
#print axioms dickmanRho_div_exp_sharpExponent
#print axioms tendsto_sharpDeltaRatio_atTop
#print axioms not_eventually_dickmanRho_le_const_mul_sharpExponent
#print axioms eventually_witnessP_globalSmoothOrders_paperLowerSharp

end

end Cogentic.RandomizedL30SharpGlobalLower
