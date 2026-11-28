import Cogentic.RandomizedL30Parity

set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

/-!
# L30: the quarter odd-half parity fraction

`Cogentic/RandomizedL30Parity` proved the exact divisor-sum identity

```
centralOddSmoothCount = halfSmoothCount - quarterSmoothCount
```

for the central interval `C₀ = (p² - p^{3/2}/2, p²]`, its halving
`C₁ = (p²/2 - p^{3/2}/4, p²/2]` and its quartering
`C₂ = (p²/4 - p^{3/2}/8, p²/4]`, and showed that the paper representative
`θ = 1/4` is the generic parity density (attained at `p = 13`, while `θ = 1/2`
fails there).

This file analyses the specific fraction `θ = 1/4`.

## 1. Exact algebra at `θ = 1/4` (proved)

Writing `H = halfSmoothCount`, `Q = quarterSmoothCount`,
`O = halfOddSmoothCount` (the odd smooth integers of `C₁`) and
`D = # {odd smooth in C₀}` (`centralOddParitySmoothOrders`), the identities of
`RandomizedL30Parity` give

* `H = O + Q`  (`halfSmoothCount_eq_halfOdd_add_quarter`),
* `H - Q = O`  (`halfSmoothCount_sub_quarter_eq_halfOdd`).

Hence the target `CentralOddHalfParity (1/4)` is equivalent to each of

```
(1/4) * # {smooth in C₀} ≤ O ,
# {smooth in C₀} ≤ 4 * O ,
D + 4 Q ≤ 3 H .
```

The last one is the parity-free form: the residue class `m % 4 = 2` has
disappeared, and only the three smooth counts `D`, `Q`, `H` remain.

## 2. The dilation comparison (proved reduction)

The natural comparison suggested by the dilation `C₂ = C₁ / 2` is

```
TwoQuarterLeHalf : 2 Q ≤ H ,
```

equivalently `Q ≤ O`: at most half of the smooth integers of `C₁` are even.
Together with the companion comparison

```
SmoothLeTwoHalf : # {smooth in C₀} ≤ 2 H ,
```

equivalently `D ≤ H` (at most half of the smooth integers of `C₀` are odd),
the target follows (`centralOddHalfParity_quarter_of_comparisons`):

```
2 Q ≤ H   and   #smooth(C₀) ≤ 2 H   ⟹   CentralOddHalfParity (1/4) .
```

Moreover, granting only the dilation comparison `2 Q ≤ H`, it suffices to
prove the single remaining smooth-count comparison

```
D ≤ 2 O      (`centralOddHalfParity_quarter_of_twoQuarter_of_oddBudget`),
```

i.e. the odd smooth integers of `C₀` are at most twice the odd smooth integers
of `C₁`.

## 3. The dilation comparison is not a consequence of the interval structure
## (proved)

`C₂ = C₁ / 2` and the monotonicity of the smooth counts give only `0 ≤ H - Q`.
They do **not** give `2 Q ≤ H`.  At the constant prime scale `p = 19` with the
all-smooth cutoff `p² = 361` one has

```
C₀ = [320, 361],  C₁ = [160, 180],  C₂ = [80, 90],
H = 21,  Q = 11,  2 Q = 22 > 21 = H .
```

Consequently `TwoQuarterLeHalf` fails at that scale
(`nineteen_comparison_false`), and so does the target itself
(`nineteen_target_false`): the central interval has `42` integers, only `10` of
which are `≡ 2 (mod 4)`, and `(1/4) * 42 = 10.5 > 10`.

This shows that `θ = 1/4` is *not* universal, even in the all-smooth regime, and
that no proof from the pure interval/dilation structure (nor from the all-smooth
cardinalities) can establish it in general.  The comparison `2 Q ≤ H` and the
target are both genuine statements about the *parity* of smooth integers, not
about the lengths of the dilated intervals.

## 4. The exact residual on the paper schedule

For the paper schedule `p` with `PaperDensityGrowth p` the cutoff is
eventually strictly below `p²` (`eventually_smoothCutoff_lt_sq_of_paperDensityGrowth`),
so the all-smooth computation of §3 never applies.  The target is equivalent
(proved, §1) to the single smooth-count comparison

```
# {smooth in C₀} ≤ 4 * # {odd smooth in C₁} ,
```

which is exactly the lower bound for the odd smooth integers of `C₁` isolated
in `RandomizedL30Parity`.  §2 shows that it is enough to prove the two parity
comparisons `2 Q ≤ H` and `D ≤ H`, or the dilation comparison `2 Q ≤ H`
together with `D ≤ 2 O`.  What is missing unconditionally is precisely one of
these parity comparisons; §3 shows it cannot be recovered from the all-smooth
cardinalities.

For `PaperDensityGrowth p` and `ε ≥ 0` the paper cutoff is eventually at least
`2` (`eventually_two_le_smoothCutoff_of_paperDensityGrowth`), so the
reductions apply verbatim to the paper schedule:
`centralOddHalfParity_quarter_of_paperDensityGrowth` states the conditional
paper-schedule result.  The residual of §1 remains the exact obstruction.

No `sorry`, `admit`, `axiom` or `native_decide` is used, and no count is set to
zero.
-/

namespace Cogentic.RandomizedL30ParityQuarter

open Filter Real
open scoped Classical
open Cogentic.RandomizedL30Analytic
open Cogentic.RandomizedL30
open Cogentic.RandomizedL30Sub
open Cogentic.RandomizedL30Younis
open Cogentic.RandomizedL30Interval
open Cogentic.RandomizedL30CentralCount
open Cogentic.RandomizedL30SmoothDensity
open Cogentic.RandomizedL30Dickman
open Cogentic.RandomizedL30Parity
open Cogentic.Randomized

noncomputable section

/-! ## 1. Exact algebra of the quarter fraction -/

/-- **The halved smooth count is the odd halved count plus the quartered
count.**  This is the real-valued form of
`halfSmoothOrders_card_eq_odd_add_even` together with the doubling bijection
`halfEvenSmoothOrders = 2 · quarterSmoothOrders`. -/
theorem halfSmoothCount_eq_halfOdd_add_quarter {p t err : ℕ → ℝ} {n : ℕ}
    (hp : 2 ≤ p n) (hy : 2 ≤ smoothCutoff t err n) :
    halfSmoothCount p t err n =
      halfOddSmoothCount p t err n + quarterSmoothCount p t err n := by
  have hpart := halfSmoothOrders_card_eq_odd_add_even p t err n
  have heven := halfEvenSmoothOrders_eq_image (p := p) (t := t) (err := err)
    (n := n) hp hy
  have hquarter : (halfEvenSmoothOrders p t err n).card =
      (quarterSmoothOrders p t err n).card := by
    rw [heven, Finset.card_image_of_injective _ (fun a b h => by omega)]
  have hnat : (halfSmoothOrders p t err n).card =
      (halfOddSmoothOrders p t err n).card +
        (quarterSmoothOrders p t err n).card := by
    rw [hpart, hquarter]
  unfold halfSmoothCount halfOddSmoothCount quarterSmoothCount
  exact_mod_cast hnat

/-- **`H - Q = O`.**  The halved-minus-quartered smooth count is exactly the
number of *odd* smooth integers of the halved interval. -/
theorem halfSmoothCount_sub_quarter_eq_halfOdd {p t err : ℕ → ℝ} {n : ℕ}
    (hp : 2 ≤ p n) (hy : 2 ≤ smoothCutoff t err n) :
    halfSmoothCount p t err n - quarterSmoothCount p t err n =
      halfOddSmoothCount p t err n := by
  rw [halfSmoothCount_eq_halfOdd_add_quarter (p := p) (t := t) (err := err)
    (n := n) hp hy]
  ring

/-- **The `θ = 1/4` target as a lower bound for the odd halved smooth
count.** -/
theorem centralOddHalfParity_quarter_iff_halfOdd {p : ℕ → ℝ} {ε : ℝ}
    (hp : ∀ n, 2 ≤ p n)
    (hy : ∀ᶠ n in atTop, 2 ≤ smoothCutoff (paperT p) (paperError ε) n) :
    CentralOddHalfParity (1 / 4) p ε ↔
      ∀ᶠ n in atTop,
        (1 / 4) *
            ((centralSmoothOrders p (paperT p) (paperError ε) n).card : ℝ) ≤
          halfOddSmoothCount p (paperT p) (paperError ε) n :=
  centralOddHalfParity_iff_halfOdd hp hy

/-- **The `θ = 1/4` target with the factor `4` cleared.** -/
theorem centralOddHalfParity_quarter_iff_four_halfOdd {p : ℕ → ℝ} {ε : ℝ}
    (hp : ∀ n, 2 ≤ p n)
    (hy : ∀ᶠ n in atTop, 2 ≤ smoothCutoff (paperT p) (paperError ε) n) :
    CentralOddHalfParity (1 / 4) p ε ↔
      ∀ᶠ n in atTop,
        ((centralSmoothOrders p (paperT p) (paperError ε) n).card : ℝ) ≤
          4 * halfOddSmoothCount p (paperT p) (paperError ε) n := by
  rw [centralOddHalfParity_quarter_iff_halfOdd hp hy]
  constructor
  · intro h
    filter_upwards [h] with n hn
    nlinarith
  · intro h
    filter_upwards [h] with n hn
    nlinarith

/-- **The `θ = 1/4` target in parity-free smooth-count form.**  The residue
class `m % 4 = 2` has disappeared; the statement is
`D + 4 Q ≤ 3 H` with `D` the odd smooth count of `C₀`. -/
theorem centralOddHalfParity_quarter_iff_oddCentral {p : ℕ → ℝ} {ε : ℝ}
    (hp : ∀ n, 2 ≤ p n)
    (hy : ∀ᶠ n in atTop, 2 ≤ smoothCutoff (paperT p) (paperError ε) n) :
    CentralOddHalfParity (1 / 4) p ε ↔
      ∀ᶠ n in atTop,
        ((centralOddParitySmoothOrders p (paperT p) (paperError ε) n).card : ℝ) +
            4 * quarterSmoothCount p (paperT p) (paperError ε) n ≤
          3 * halfSmoothCount p (paperT p) (paperError ε) n := by
  rw [centralOddHalfParity_iff_oddCentral hp hy]
  constructor
  · intro h
    filter_upwards [h] with n hn
    nlinarith
  · intro h
    filter_upwards [h] with n hn
    nlinarith

/-- **The `θ = 1/4` target written directly on the halved and quartered
counts.**  This is the identity-expanded form
`#smooth(C₀) + 4 Q ≤ 4 H`. -/
theorem centralOddHalfParity_quarter_iff_smooth_add_quarter {p : ℕ → ℝ} {ε : ℝ}
    (hp : ∀ n, 2 ≤ p n)
    (hy : ∀ᶠ n in atTop, 2 ≤ smoothCutoff (paperT p) (paperError ε) n) :
    CentralOddHalfParity (1 / 4) p ε ↔
      ∀ᶠ n in atTop,
        ((centralSmoothOrders p (paperT p) (paperError ε) n).card : ℝ) +
            4 * quarterSmoothCount p (paperT p) (paperError ε) n ≤
          4 * halfSmoothCount p (paperT p) (paperError ε) n := by
  rw [centralOddHalfParity_iff_half_sub_quarter hp hy]
  constructor
  · intro h
    filter_upwards [h] with n hn
    nlinarith
  · intro h
    filter_upwards [h] with n hn
    nlinarith

/-- **The exact residual in halved-interval form.**  This is the single
smooth-count comparison `#smooth(C₀) ≤ 4 O`; it is equivalent to the target by
the exact identity. -/
def QuarterOddResidual (p : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ᶠ n in atTop,
    ((centralSmoothOrders p (paperT p) (paperError ε) n).card : ℝ) ≤
      4 * halfOddSmoothCount p (paperT p) (paperError ε) n

/-- The target is exactly the residual `#smooth(C₀) ≤ 4 O`. -/
theorem centralOddHalfParity_quarter_iff_residual {p : ℕ → ℝ} {ε : ℝ}
    (hp : ∀ n, 2 ≤ p n)
    (hy : ∀ᶠ n in atTop, 2 ≤ smoothCutoff (paperT p) (paperError ε) n) :
    CentralOddHalfParity (1 / 4) p ε ↔ QuarterOddResidual p ε :=
  centralOddHalfParity_quarter_iff_four_halfOdd hp hy

/-! ## 2. The dilation comparison and the reduction -/

/-- **The dilation comparison `2 Q ≤ H`.**  Every second smooth integer of
`C₁` is even, and the even ones are exactly the doubles of the smooth integers
of `C₂`; the comparison says that they are at most half of all of them. -/
def TwoQuarterLeHalf (p : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ᶠ n in atTop,
    2 * quarterSmoothCount p (paperT p) (paperError ε) n ≤
      halfSmoothCount p (paperT p) (paperError ε) n

/-- **The companion comparison `#smooth(C₀) ≤ 2 H`.**  Equivalently, at most
half of the smooth integers of `C₀` are odd. -/
def SmoothLeTwoHalf (p : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ᶠ n in atTop,
    ((centralSmoothOrders p (paperT p) (paperError ε) n).card : ℝ) ≤
      2 * halfSmoothCount p (paperT p) (paperError ε) n

/-- **`2 Q ≤ H` is exactly `Q ≤ O`.** -/
theorem twoQuarterLeHalf_iff_quarter_le_halfOdd {p : ℕ → ℝ} {ε : ℝ}
    (hp : ∀ᶠ n in atTop, 2 ≤ p n)
    (hy : ∀ᶠ n in atTop, 2 ≤ smoothCutoff (paperT p) (paperError ε) n) :
    TwoQuarterLeHalf p ε ↔
      ∀ᶠ n in atTop,
        quarterSmoothCount p (paperT p) (paperError ε) n ≤
          halfOddSmoothCount p (paperT p) (paperError ε) n := by
  constructor
  · intro h
    filter_upwards [h, hy, hp] with n hn hyn hpn
    have hid := halfSmoothCount_eq_halfOdd_add_quarter
      (p := p) (t := paperT p) (err := paperError ε) (n := n) hpn hyn
    linarith
  · intro h
    filter_upwards [h, hy, hp] with n hn hyn hpn
    have hid := halfSmoothCount_eq_halfOdd_add_quarter
      (p := p) (t := paperT p) (err := paperError ε) (n := n) hpn hyn
    linarith

/-- **`#smooth(C₀) ≤ 2 H` is exactly `D ≤ H`.** -/
theorem smoothLeTwoHalf_iff_oddCentral_le_half {p : ℕ → ℝ} {ε : ℝ}
    (hp : ∀ᶠ n in atTop, 2 ≤ p n)
    (hy : ∀ᶠ n in atTop, 2 ≤ smoothCutoff (paperT p) (paperError ε) n) :
    SmoothLeTwoHalf p ε ↔
      ∀ᶠ n in atTop,
        ((centralOddParitySmoothOrders p (paperT p) (paperError ε) n).card : ℝ) ≤
          halfSmoothCount p (paperT p) (paperError ε) n := by
  constructor
  · intro h
    filter_upwards [h, hy, hp] with n hn hyn hpn
    have hid := centralSmoothOrders_card_eq_oddCentral_add_half
      (p := p) (t := paperT p) (err := paperError ε) (n := n) hpn hyn
    linarith
  · intro h
    filter_upwards [h, hy, hp] with n hn hyn hpn
    have hid := centralSmoothOrders_card_eq_oddCentral_add_half
      (p := p) (t := paperT p) (err := paperError ε) (n := n) hpn hyn
    linarith

/-- **The two parity comparisons imply the `θ = 1/4` target.**  The dilation
comparison `2 Q ≤ H` makes the even smooth integers of `C₁` at most half of
all of them, and the companion comparison `#smooth(C₀) ≤ 2 H` makes the odd
smooth integers of `C₀` at most all of `H`.  Adding gives
`D + 4 Q ≤ 3 H`, the parity-free form of the target. -/
theorem centralOddHalfParity_quarter_of_comparisons {p : ℕ → ℝ} {ε : ℝ}
    (hp : ∀ᶠ n in atTop, 2 ≤ p n)
    (hy : ∀ᶠ n in atTop, 2 ≤ smoothCutoff (paperT p) (paperError ε) n)
    (hQ : TwoQuarterLeHalf p ε) (hS : SmoothLeTwoHalf p ε) :
    CentralOddHalfParity (1 / 4) p ε := by
  filter_upwards [hQ, hS, hy, hp] with n hQn hSn hyn hpn
  rw [centralOddSmoothCount_eq_half_sub_quarter
    (p := p) (t := paperT p) (err := paperError ε) (n := n) hpn hyn]
  have hidH := halfSmoothCount_eq_halfOdd_add_quarter
    (p := p) (t := paperT p) (err := paperError ε) (n := n) hpn hyn
  have hidC := centralSmoothOrders_card_eq_oddCentral_add_half
    (p := p) (t := paperT p) (err := paperError ε) (n := n) hpn hyn
  nlinarith [hQn, hSn, hidH, hidC]

/-- **Granting the dilation comparison, the residual is `D ≤ 2 O`.**  Once
`2 Q ≤ H` (equivalently `Q ≤ O`) is available, the target is implied by the
single comparison `D ≤ 2 O` between the odd smooth integers of `C₀` and of
`C₁`. -/
theorem centralOddHalfParity_quarter_of_twoQuarter_of_oddBudget {p : ℕ → ℝ} {ε : ℝ}
    (hp : ∀ᶠ n in atTop, 2 ≤ p n)
    (hy : ∀ᶠ n in atTop, 2 ≤ smoothCutoff (paperT p) (paperError ε) n)
    (hQ : TwoQuarterLeHalf p ε)
    (hD : ∀ᶠ n in atTop,
      ((centralOddParitySmoothOrders p (paperT p) (paperError ε) n).card : ℝ) ≤
        2 * halfOddSmoothCount p (paperT p) (paperError ε) n) :
    CentralOddHalfParity (1 / 4) p ε := by
  filter_upwards [hQ, hD, hy, hp] with n hQn hDn hyn hpn
  rw [centralOddSmoothCount_eq_half_sub_quarter
    (p := p) (t := paperT p) (err := paperError ε) (n := n) hpn hyn]
  have hidH := halfSmoothCount_eq_halfOdd_add_quarter
    (p := p) (t := paperT p) (err := paperError ε) (n := n) hpn hyn
  have hidC := centralSmoothOrders_card_eq_oddCentral_add_half
    (p := p) (t := paperT p) (err := paperError ε) (n := n) hpn hyn
  have hQle : quarterSmoothCount p (paperT p) (paperError ε) n ≤
      halfOddSmoothCount p (paperT p) (paperError ε) n := by
    nlinarith [hQn, hidH]
  nlinarith [hDn, hidH, hQle, hidC]

/-- Under `PaperDensityGrowth` and a nonnegative relative error, the paper
cutoff `exp ((1+ε) t_p)` is eventually at least `2`, so the exact identities
apply to the paper schedule. -/
theorem eventually_two_le_smoothCutoff_of_paperDensityGrowth {p : ℕ → ℝ}
    (h : PaperDensityGrowth p) {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ᶠ n in atTop, 2 ≤ smoothCutoff (paperT p) (paperError ε) n := by
  have h1 : (0 : ℝ) < 1 + ε := by linarith
  have ht0 : Tendsto (fun n => paperT p n * (1 + ε)) atTop atTop :=
    (tendsto_paperT_of_growth h).atTop_mul_const h1
  have ht : Tendsto (fun n => (1 + ε) * paperT p n) atTop atTop := by
    simpa only [mul_comm] using ht0
  have hexp : Tendsto (fun n => Real.exp ((1 + ε) * paperT p n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ht
  have hge : ∀ᶠ n in atTop, 2 ≤ Real.exp ((1 + ε) * paperT p n) :=
    hexp.eventually_ge_atTop 2
  simpa only [smoothCutoff, paperError] using hge

/-- Under `PaperDensityGrowth` the paper cutoff is eventually below `p²`, so the
paper schedule never reaches the all-smooth regime of §3. -/
theorem eventually_smoothCutoff_lt_sq_of_paperDensityGrowth {p : ℕ → ℝ}
    (h : PaperDensityGrowth p) (ε : ℝ) :
    ∀ᶠ n in atTop, smoothCutoff (paperT p) (paperError ε) n < p n ^ 2 := by
  have hlog : ∀ᶠ n in atTop, 0 < Real.log (p n) := eventually_log_pos_of_growth h
  have hratio : Tendsto (fun n => (Real.log (p n) / paperT p n)⁻¹) atTop (nhds 0) :=
    (tendsto_log_div_paperT_of_growth h).inv_tendsto_atTop
  have hmul : Tendsto
      (fun n => (1 + ε) * (Real.log (p n) / paperT p n)⁻¹) atTop (nhds 0) := by
    simpa only [mul_zero] using hratio.const_mul (1 + ε)
  have hlt : ∀ᶠ n in atTop,
      (1 + ε) * (Real.log (p n) / paperT p n)⁻¹ < 2 :=
    (tendsto_order.mp hmul).2 2 (by norm_num)
  filter_upwards [hlt, hlog, h.eventually_sixteen] with n hltn hlog16 h16
  have hp_pos : (0 : ℝ) < p n := by linarith
  have hlog_ne : Real.log (p n) ≠ 0 := hlog16.ne'
  rw [inv_div] at hltn
  have hmain : (1 + ε) * paperT p n < 2 * Real.log (p n) := by
    have hmulpos := mul_lt_mul_of_pos_right hltn hlog16
    have hsimp : (1 + ε) * (paperT p n / Real.log (p n)) * Real.log (p n) =
        (1 + ε) * paperT p n := by
      rw [mul_assoc, div_mul_cancel₀ _ hlog_ne]
    rwa [hsimp] at hmulpos
  unfold smoothCutoff
  simp only [paperError]
  rw [show p n ^ 2 = Real.exp (2 * Real.log (p n)) by
    rw [show (2 : ℝ) * Real.log (p n) = ((2 : ℕ) : ℝ) * Real.log (p n) by norm_num,
      Real.exp_nat_mul, Real.exp_log hp_pos]]
  exact Real.exp_lt_exp.mpr hmain

/-- **Paper-schedule conditional reduction.**  For every schedule with
`PaperDensityGrowth p` and `ε ≥ 0`, the two parity comparisons imply
`CentralOddHalfParity (1/4)`. -/
theorem centralOddHalfParity_quarter_of_paperDensityGrowth {p : ℕ → ℝ}
    (h : PaperDensityGrowth p) {ε : ℝ} (hε : 0 ≤ ε)
    (hQ : TwoQuarterLeHalf p ε) (hS : SmoothLeTwoHalf p ε) :
    CentralOddHalfParity (1 / 4) p ε :=
  centralOddHalfParity_quarter_of_comparisons
    (h.eventually_sixteen.mono (fun n hn => by linarith))
    (eventually_two_le_smoothCutoff_of_paperDensityGrowth h hε) hQ hS

/-! ## 3. The all-smooth sharpness counterexample at `p = 19` -/

/-- At a cutoff dominating `p²` every integer of the halved interval is
smooth. -/
theorem halfSmoothOrders_eq_interval_of_cutoff_ge {p t err : ℕ → ℝ} {n : ℕ}
    (hp : 2 ≤ p n) (hge : p n ^ 2 ≤ smoothCutoff t err n) :
    halfSmoothOrders p t err n = halfOrderInterval p n := by
  ext k
  constructor
  · intro hk
    exact (Finset.mem_filter.mp hk).1
  · intro hk
    rw [halfSmoothOrders, Finset.mem_filter]
    refine ⟨hk, ?_⟩
    have hk_le : k ≤ ⌊p n ^ 2 / 2⌋₊ := (Finset.mem_Icc.mp hk).2
    have hk_pos : 0 < k := by
      have h1 := one_le_of_mem_halfOrderInterval (p := p) (n := n) hp hk
      omega
    unfold IsSmoothUpTo
    intro q hq
    have hq_le_k : q ≤ k := Nat.le_of_dvd hk_pos (Nat.dvd_of_mem_primeFactors hq)
    have hk_real : (k : ℝ) ≤ p n ^ 2 / 2 :=
      (Nat.cast_le.mpr hk_le).trans (Nat.floor_le (by positivity))
    have hq_real : (q : ℝ) ≤ p n ^ 2 / 2 :=
      (Nat.cast_le.mpr hq_le_k).trans hk_real
    have hnon : (0 : ℝ) ≤ p n ^ 2 := by positivity
    have hhalf : p n ^ 2 / 2 ≤ p n ^ 2 := by linarith
    exact hq_real.trans (hhalf.trans hge)

/-- At a cutoff dominating `p²` every integer of the quartered interval is
smooth. -/
theorem quarterSmoothOrders_eq_interval_of_cutoff_ge {p t err : ℕ → ℝ} {n : ℕ}
    (hp : 2 ≤ p n) (hge : p n ^ 2 ≤ smoothCutoff t err n) :
    quarterSmoothOrders p t err n = quarterOrderInterval p n := by
  ext j
  constructor
  · intro hj
    exact (Finset.mem_filter.mp hj).1
  · intro hj
    rw [quarterSmoothOrders, Finset.mem_filter]
    refine ⟨hj, ?_⟩
    have hj_le : j ≤ ⌊p n ^ 2 / 4⌋₊ := (Finset.mem_Icc.mp hj).2
    have hj_pos : 0 < j := by
      have h1 := one_le_of_mem_quarterOrderInterval (p := p) (n := n) hp hj
      omega
    unfold IsSmoothUpTo
    intro q hq
    have hq_le_j : q ≤ j := Nat.le_of_dvd hj_pos (Nat.dvd_of_mem_primeFactors hq)
    have hj_real : (j : ℝ) ≤ p n ^ 2 / 4 :=
      (Nat.cast_le.mpr hj_le).trans (Nat.floor_le (by positivity))
    have hq_real : (q : ℝ) ≤ p n ^ 2 / 4 :=
      (Nat.cast_le.mpr hq_le_j).trans hj_real
    have hnon : (0 : ℝ) ≤ p n ^ 2 := by positivity
    have hquarter : p n ^ 2 / 4 ≤ p n ^ 2 := by linarith
    exact hq_real.trans (hquarter.trans hge)

/-- The constant prime scale `p = 19`, with `p² = 361`. -/
def nineteenP : ℕ → ℝ := fun _ => 19

/-- The paper scale at `p = 19`. -/
def nineteenT : ℝ := Real.sqrt (Real.log 19 * Real.log (Real.log 19))

/-- The relative error normalising the paper cutoff to `p² = 361`. -/
def nineteenEps : ℝ := Real.log 361 / nineteenT - 1

theorem nineteenT_pos : 0 < nineteenT := by
  unfold nineteenT
  apply Real.sqrt_pos_of_pos
  apply mul_pos
  · exact Real.log_pos (by norm_num)
  · apply Real.log_pos
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by nlinarith [Real.exp_one_lt_three])

theorem nineteenP_paperT (n : ℕ) : paperT nineteenP n = nineteenT := rfl

theorem nineteen_one_add_eps :
    (1 + nineteenEps) * nineteenT = Real.log 361 := by
  unfold nineteenEps
  field_simp [nineteenT_pos.ne']
  ring

theorem nineteen_cutoff (n : ℕ) :
    smoothCutoff (paperT nineteenP) (paperError nineteenEps) n = 361 := by
  unfold smoothCutoff
  simp only [paperError]
  rw [nineteenP_paperT, nineteen_one_add_eps]
  exact Real.exp_log (by norm_num)

/-- `19^{3/2} = 19 √19` lies strictly between `82` and `84`. -/
theorem nineteen_rpow_bounds :
    (82 : ℝ) < (19 : ℝ) ^ ((3 : ℝ) / 2) ∧ (19 : ℝ) ^ ((3 : ℝ) / 2) < 84 := by
  have hsq : Real.sqrt 19 * Real.sqrt 19 = 19 := Real.mul_self_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 19 := Real.sqrt_pos.mpr (by norm_num)
  have hval : (19 : ℝ) ^ ((3 : ℝ) / 2) = 19 * Real.sqrt 19 :=
    rpow_three_halves_eq 19 (by norm_num)
  rw [hval]
  constructor
  · nlinarith [sq_nonneg (19 * Real.sqrt 19 - 82)]
  · nlinarith [sq_nonneg (84 - 19 * Real.sqrt 19)]

/-- The central interval at `p = 19` is the integer interval `[320, 361]`. -/
theorem nineteen_centralInterval (n : ℕ) :
    centralOrderInterval nineteenP n = Finset.Icc 320 361 := by
  unfold centralOrderInterval nineteenP
  rw [show ((19 : ℝ) ^ 2) = 361 by norm_num]
  have hbounds := nineteen_rpow_bounds
  have hceil : ⌈(361 : ℝ) - (19 : ℝ) ^ ((3 : ℝ) / 2) / 2⌉₊ = 320 := by
    apply le_antisymm
    · rw [Nat.ceil_le]
      nlinarith [hbounds.1]
    · have hlt : 319 < ⌈(361 : ℝ) - (19 : ℝ) ^ ((3 : ℝ) / 2) / 2⌉₊ := by
        rw [Nat.lt_ceil]
        push_cast
        nlinarith [hbounds.2]
      omega
  have hfloor : ⌊(361 : ℝ)⌋₊ = 361 := by norm_num
  rw [hceil, hfloor]

/-- The halved interval at `p = 19` is `[160, 180]`. -/
theorem nineteen_halfInterval (n : ℕ) :
    halfOrderInterval nineteenP n = Finset.Icc 160 180 := by
  unfold halfOrderInterval nineteenP
  rw [show ((19 : ℝ) ^ 2) = 361 by norm_num]
  have hbounds := nineteen_rpow_bounds
  have hceil : ⌈(361 : ℝ) / 2 - (19 : ℝ) ^ ((3 : ℝ) / 2) / 4⌉₊ = 160 := by
    apply le_antisymm
    · rw [Nat.ceil_le]
      nlinarith [hbounds.1]
    · have hlt : 159 < ⌈(361 : ℝ) / 2 - (19 : ℝ) ^ ((3 : ℝ) / 2) / 4⌉₊ := by
        rw [Nat.lt_ceil]
        push_cast
        nlinarith [hbounds.2]
      omega
  have hfloor : ⌊(361 : ℝ) / 2⌋₊ = 180 := by norm_num
  rw [hceil, hfloor]

/-- The quartered interval at `p = 19` is `[80, 90]`. -/
theorem nineteen_quarterInterval (n : ℕ) :
    quarterOrderInterval nineteenP n = Finset.Icc 80 90 := by
  unfold quarterOrderInterval nineteenP
  rw [show ((19 : ℝ) ^ 2) = 361 by norm_num]
  have hbounds := nineteen_rpow_bounds
  have hceil : ⌈(361 : ℝ) / 4 - (19 : ℝ) ^ ((3 : ℝ) / 2) / 8⌉₊ = 80 := by
    apply le_antisymm
    · rw [Nat.ceil_le]
      nlinarith [hbounds.1]
    · have hlt : 79 < ⌈(361 : ℝ) / 4 - (19 : ℝ) ^ ((3 : ℝ) / 2) / 8⌉₊ := by
        rw [Nat.lt_ceil]
        push_cast
        nlinarith [hbounds.2]
      omega
  have hfloor : ⌊(361 : ℝ) / 4⌋₊ = 90 := by norm_num
  rw [hceil, hfloor]

/-- The paper cutoff at `p = 19` dominates `p²`, so the central smooth orders
are the full central interval `[320, 361]`. -/
theorem nineteen_centralSmoothOrders (n : ℕ) :
    centralSmoothOrders nineteenP (paperT nineteenP) (paperError nineteenEps) n =
      Finset.Icc 320 361 := by
  rw [centralSmoothOrders_eq_interval_of_cutoff_ge
    (by norm_num [nineteenP] : (1 : ℝ) ≤ nineteenP n)]
  · exact nineteen_centralInterval n
  · rw [nineteen_cutoff]
    norm_num [nineteenP]

/-- At `p = 19` the halved smooth orders are the full interval `[160, 180]`. -/
theorem nineteen_halfSmoothOrders (n : ℕ) :
    halfSmoothOrders nineteenP (paperT nineteenP) (paperError nineteenEps) n =
      Finset.Icc 160 180 := by
  rw [halfSmoothOrders_eq_interval_of_cutoff_ge
    (p := nineteenP) (t := paperT nineteenP) (err := paperError nineteenEps) (n := n)
    (by norm_num [nineteenP] : (2 : ℝ) ≤ nineteenP n)]
  · exact nineteen_halfInterval n
  · rw [nineteen_cutoff]
    norm_num [nineteenP]

/-- At `p = 19` the quartered smooth orders are the full interval `[80, 90]`. -/
theorem nineteen_quarterSmoothOrders (n : ℕ) :
    quarterSmoothOrders nineteenP (paperT nineteenP) (paperError nineteenEps) n =
      Finset.Icc 80 90 := by
  rw [quarterSmoothOrders_eq_interval_of_cutoff_ge
    (p := nineteenP) (t := paperT nineteenP) (err := paperError nineteenEps) (n := n)
    (by norm_num [nineteenP] : (2 : ℝ) ≤ nineteenP n)]
  · exact nineteen_quarterInterval n
  · rw [nineteen_cutoff]
    norm_num [nineteenP]

theorem nineteen_centralCard :
    ((Finset.Icc 320 361).card : ℝ) = 42 := by
  rw [Nat.card_Icc]
  norm_num

theorem nineteen_halfCard :
    ((Finset.Icc 160 180).card : ℝ) = 21 := by
  rw [Nat.card_Icc]
  norm_num

theorem nineteen_quarterCard :
    ((Finset.Icc 80 90).card : ℝ) = 11 := by
  rw [Nat.card_Icc]
  norm_num

/-- The odd-half integers `≡ 2 (mod 4)` in `[320, 361]` are exactly the ten
numbers `322, 326, …, 358`. -/
theorem nineteen_oddHalf_card :
    (((Finset.Icc 320 361).filter IsOddHalfOrder).card : ℝ) = 10 := by
  have hset : (Finset.Icc 320 361).filter IsOddHalfOrder =
      ({322, 326, 330, 334, 338, 342, 346, 350, 354, 358} : Finset ℕ) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton, IsOddHalfOrder]
    omega
  have h : ((Finset.Icc 320 361).filter IsOddHalfOrder).card = 10 := by
    rw [hset]
    norm_num
  exact_mod_cast h

/-- The central smooth count at `p = 19` is the genuine number `42`. -/
theorem nineteen_centralSmoothCount (n : ℕ) :
    ((centralSmoothOrders nineteenP (paperT nineteenP) (paperError nineteenEps) n).card :
        ℝ) = 42 := by
  rw [nineteen_centralSmoothOrders n]
  exact nineteen_centralCard

/-- The odd-half central smooth count at `p = 19` is the genuine number `10`. -/
theorem nineteen_oddCentral (n : ℕ) :
    centralOddSmoothCount nineteenP (paperT nineteenP) (paperError nineteenEps) n = 10 := by
  unfold centralOddSmoothCount centralOddSmoothOrders
  rw [nineteen_centralSmoothOrders n]
  exact nineteen_oddHalf_card

/-- The halved smooth count at `p = 19` is the genuine number `21`. -/
theorem nineteen_halfCount (n : ℕ) :
    halfSmoothCount nineteenP (paperT nineteenP) (paperError nineteenEps) n = 21 := by
  unfold halfSmoothCount
  rw [nineteen_halfSmoothOrders n]
  exact nineteen_halfCard

/-- The quartered smooth count at `p = 19` is the genuine number `11`. -/
theorem nineteen_quarterCount (n : ℕ) :
    quarterSmoothCount nineteenP (paperT nineteenP) (paperError nineteenEps) n = 11 := by
  unfold quarterSmoothCount
  rw [nineteen_quarterSmoothOrders n]
  exact nineteen_quarterCard

/-- **The quarter fraction fails at the all-smooth scale `p = 19`.**  There are
`42` central smooth orders but only `10` of them are `≡ 2 (mod 4)`, and
`(1/4) * 42 = 10.5 > 10`.  Hence `θ = 1/4` is not a universal parity
density. -/
theorem nineteen_target_false :
    ¬ CentralOddHalfParity (1 / 4) nineteenP nineteenEps := by
  intro h
  obtain ⟨n, hn⟩ := h.exists
  rw [nineteen_centralSmoothCount n, nineteen_oddCentral n] at hn
  norm_num at hn

/-- **The dilation comparison `2 Q ≤ H` fails at `p = 19`.**  The halved
interval has `21` smooth integers and the quartered one `11`, so `2 * 11 = 22 >
21`.  In particular the comparison cannot be derived from the dilation
`C₂ = C₁ / 2` and the monotonicity of the counts. -/
theorem nineteen_comparison_false :
    ¬ TwoQuarterLeHalf nineteenP nineteenEps := by
  intro h
  obtain ⟨n, hn⟩ := h.exists
  rw [nineteen_halfCount n, nineteen_quarterCount n] at hn
  norm_num at hn

/-! ## Axiom audit -/

#print axioms halfSmoothCount_eq_halfOdd_add_quarter
#print axioms halfSmoothCount_sub_quarter_eq_halfOdd
#print axioms centralOddHalfParity_quarter_iff_halfOdd
#print axioms centralOddHalfParity_quarter_iff_four_halfOdd
#print axioms centralOddHalfParity_quarter_iff_oddCentral
#print axioms centralOddHalfParity_quarter_iff_smooth_add_quarter
#print axioms centralOddHalfParity_quarter_iff_residual
#print axioms twoQuarterLeHalf_iff_quarter_le_halfOdd
#print axioms smoothLeTwoHalf_iff_oddCentral_le_half
#print axioms centralOddHalfParity_quarter_of_comparisons
#print axioms centralOddHalfParity_quarter_of_twoQuarter_of_oddBudget
#print axioms eventually_two_le_smoothCutoff_of_paperDensityGrowth
#print axioms eventually_smoothCutoff_lt_sq_of_paperDensityGrowth
#print axioms centralOddHalfParity_quarter_of_paperDensityGrowth
#print axioms halfSmoothOrders_eq_interval_of_cutoff_ge
#print axioms quarterSmoothOrders_eq_interval_of_cutoff_ge
#print axioms nineteenT_pos
#print axioms nineteen_cutoff
#print axioms nineteen_rpow_bounds
#print axioms nineteen_centralInterval
#print axioms nineteen_halfInterval
#print axioms nineteen_quarterInterval
#print axioms nineteen_centralSmoothOrders
#print axioms nineteen_halfSmoothOrders
#print axioms nineteen_quarterSmoothOrders
#print axioms nineteen_oddHalf_card
#print axioms nineteen_centralSmoothCount
#print axioms nineteen_oddCentral
#print axioms nineteen_halfCount
#print axioms nineteen_quarterCount
#print axioms nineteen_target_false
#print axioms nineteen_comparison_false

end

end Cogentic.RandomizedL30ParityQuarter
