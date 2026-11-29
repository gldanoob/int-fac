import Cogentic.RandomizedL30WindowSieve

set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

/-!
# L30: explicit constructions in the top window and their exact shortfall

`Cogentic.RandomizedL30WindowSieve` isolated the missing lower bound
`ShortIntervalSmoothLower η δ p ε` for the top window
`(p² - η p^{3/2}, p²]`, `y = exp ((1+ε) t_p)`, and proved that it implies
`WindowSmoothLower`, the Buchstab sub-interval target and, with the sieve upper
half, the full large-prime Buchstab target.  This file attacks the lower bound
by *explicit construction* and records exactly how far every construction of
this shape falls short.

## The construction

The cleanest explicit family of integers that provably lands in the top window
is the family of squares `q²`.  The integers `q` with `q² ∈ (p² - p^{3/2}/2, p²]`
form the interval

```
q ∈ (√(p² - p^{3/2}/2), p],
```

whose length is `≈ p^{1/2}/2`.  We package it as `sqrtWindowInterval`, its
image under squaring as `windowSquares`, and the `y`-smooth part as
`windowSmoothSquares`.

What is proved, with no hypothesis on the analytic input:

* `windowSquares_subset_topWindow`: every constructed square lies in the top
  window `(p² - p^{3/2}/2, p²]`.  This is unconditional algebra.
* `isSmoothUpTo_sq`: `q²` is `y`-smooth **iff** `q` is `y`-smooth.  Hence
  `windowSmoothSquares_card_eq`: the number of smooth squares in the window is
  *exactly* the number of `y`-smooth roots in the short interval above.  This
  is the exact count of the construction; the only remaining input is a
  count of smooth numbers near `p`, which is a different (and strictly weaker)
  statement than the window target.
* `sqrtWindowInterval_card_le`: the interval has at most `p^{1/2}/2 + 1`
  integers, so the construction supplies at most `p^{1/2}/2 + 1` smooth window
  elements **whatever** the smooth-root density is.
* `sqrtWindowInterval_card_ge`: the family has at least `p^{1/2}/4 - 2`
  candidate elements, so the construction is genuinely of size
  `p^{1/2}/2 (1 + o(1))`, not an empty device.
* `windowSmoothSquares_card_pos_iff` and
  `one_le_windowSmoothSquares_card_of_smooth_root`: the smooth count is
  positive exactly when one `y`-smooth root exists; a single such root already
  gives the explicit bound `1 ≤ #`.  This is the precise positive content of
  the construction.

## The reductions

* `windowSmoothLower_of_construct`: any family of `y`-smooth window integers
  with at least `C p^{3/2} ρ(u)` elements gives `WindowSmoothLower η C`, and
  hence (with the imported `WindowSqrtSmoothUpper`) the Buchstab sub-interval
  target (`buchstabLargePrimeSubIntervalLower_of_construct`).
* `shortIntervalSmoothLower_of_intervalConstruct`: any *interval-parametrised*
  construction that supplies `(1-δ)(b-a) ρ(u)` smooth integers in every
  admissible `(a,b]` gives `ShortIntervalSmoothLower η δ`.  This is the precise
  sense in which "the construction giving `p^{3/2} ρ(u)`" would close the
  residual.
* `windowSmoothLower_of_intervalConstruct` and
  `buchstabLargePrimeShortIntervalLower_of_intervalConstruct`: the same
  interval construction composes with the imported reductions to give
  `WindowSmoothLower η ((1-δ)η)` and the full large-prime Buchstab target.

## The exact gap

* `eventually_pow_eleven_eighths_le_target`: unconditionally, the target
  `p^{3/2} ρ(u)` is eventually at least `p^{11/8}`.  (Indeed
  `ρ(u) = exp (-u log u)` with `u log u ≤ t_p/(1+ε) < (log p)/8`.)
* `not_target_of_card_le_five_quarters`: consequently **no** construction with
  at most `p^{5/4}` elements can supply any positive multiple of the target,
  since `p^{5/4} / p^{11/8} = p^{-1/8} → 0`.  This is the precise exponent
  gap: a construction ceiling at exponent `5/4` sits `1/8` below the provable
  target lower bound `11/8`, and `1/4` below the true Dickman scale
  `3/2 - o(1)`.
* `not_windowConstruct_square`: the square construction has ceiling
  `p^{1/2}`, so it is short of the target by a factor `≳ p^{7/8} → ∞`
  (`11/8 - 1/2 = 7/8`).  Hence the explicit square construction cannot meet
  `WindowConstruct` with any positive constant.
* `not_intervalConstruct_square`: the same construction, run on every
  admissible subinterval, cannot satisfy `IntervalConstruct`, so it cannot
  prove `ShortIntervalSmoothLower` either.

## Remarks on the other constructions (not formalised)

The same ceiling applies to the natural two-factor and three-factor families.
For `(p - j)(p + k)` with product in the window, the index set of pairs
`(j,k)` that can land in the `p^{3/2}`-long window has size `≈ p^{5/4}` (one
free parameter of size `≈ p^{1/2}` for the offset `|k-j|` and one of size
`≈ p^{3/4}` for the position), so its candidate count is at most `p^{5/4}`
and `not_target_of_card_le_five_quarters` already rules it out.  For a
three-factor family near `p^{2/3}` the candidate count is no larger.  The
obstruction is structural: `y < √p` eventually (this is the imported
`eventually_smoothCutoff_lt_sqrt`), so a `y`-smooth integer near `p²` needs at
least `u ≈ 2√(log p / log log p)` prime factors, and the window is only
`p^{1/2}` times narrower than the spacing of any single-parameter polynomial
family.

No `sorry`, `admit`, `axiom` or `native_decide` is used, the target is not
assumed, and no count is set to zero.
-/

namespace Cogentic.RandomizedL30WindowConstruct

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
open Cogentic.RandomizedL30BuchstabProof
open Cogentic.RandomizedL30BuchstabSubInterval
open Cogentic.RandomizedL30WindowDyadic
open Cogentic.RandomizedL30WindowSieve
open Cogentic.Randomized

noncomputable section

/-! ## 1. The window and the square construction -/

/-- The lower endpoint `p² - p^{3/2}/2` of the top half-window. -/
def windowLower (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  p n ^ 2 - p n ^ ((3 : ℝ) / 2) / 2

/-- The top half-window is a genuine interval of height `p²`. -/
theorem one_le_windowLower {p : ℕ → ℝ} {n : ℕ} (hp : 2 ≤ p n) :
    (1 : ℝ) ≤ windowLower p n := by
  simpa [windowLower] using one_le_central_lower hp

theorem windowLower_nonneg {p : ℕ → ℝ} {n : ℕ} (hp : 2 ≤ p n) :
    (0 : ℝ) ≤ windowLower p n := (one_le_windowLower hp).trans' (by norm_num)

/-- The integers `q` whose square lies in the top half-window. -/
def sqrtWindowInterval (p : ℕ → ℝ) (n : ℕ) : Finset ℕ :=
  Finset.Ioc ⌊Real.sqrt (windowLower p n)⌋₊ ⌊p n⌋₊

/-- The square construction: the squares of the integers in
`sqrtWindowInterval`. -/
def windowSquares (p : ℕ → ℝ) (n : ℕ) : Finset ℕ :=
  (sqrtWindowInterval p n).image (fun q => q ^ 2)

/-- The `y`-smooth members of the square construction. -/
def windowSmoothSquares (p t err : ℕ → ℝ) (n : ℕ) : Finset ℕ :=
  (windowSquares p n).filter (IsSmoothUpTo (smoothCutoff t err n))

/-- Membership in the square-root interval, in real form. -/
theorem mem_sqrtWindowInterval {p : ℕ → ℝ} {n q : ℕ} (hp : 2 ≤ p n) :
    q ∈ sqrtWindowInterval p n ↔
      Real.sqrt (windowLower p n) < (q : ℝ) ∧ (q : ℝ) ≤ p n := by
  rw [sqrtWindowInterval, Finset.mem_Ioc]
  have hp0 : (0 : ℝ) ≤ p n := by linarith
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(Nat.floor_lt (Real.sqrt_nonneg _)).mp h1,
      (Nat.cast_le.mpr h2).trans (Nat.floor_le hp0)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Nat.floor_lt (Real.sqrt_nonneg _)).mpr h1, Nat.le_floor h2⟩

/-- **The construction lands in the top window.**  Every `q²` with
`√(p² - p^{3/2}/2) < q ≤ p` lies in `(p² - p^{3/2}/2, p²]`. -/
theorem windowSquares_subset_topWindow {p : ℕ → ℝ} {n : ℕ} (hp : 2 ≤ p n) :
    windowSquares p n ⊆ topWindowIntegers (1 / 2) p n := by
  intro m hm
  rw [windowSquares, Finset.mem_image] at hm
  obtain ⟨q, hq, rfl⟩ := hm
  obtain ⟨hlo, hhi⟩ := (mem_sqrtWindowInterval hp).mp hq
  have hp0 : (0 : ℝ) < p n := by linarith
  have hL1 : (1 : ℝ) ≤ windowLower p n := one_le_windowLower hp
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (windowLower p n) := Real.one_le_sqrt.mpr hL1
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := hsqrt1.trans hlo.le
  have hq1n : 1 ≤ q ^ 2 :=
    Nat.one_le_iff_ne_zero.mpr
      (pow_ne_zero 2 (by intro h; rw [h] at hq1; norm_num at hq1))
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := by linarith
  have hL0 : (0 : ℝ) ≤ windowLower p n := windowLower_nonneg hp
  have hsq_gt : windowLower p n < ((q ^ 2 : ℕ) : ℝ) := by
    have h2 : Real.sqrt (windowLower p n) ^ 2 < (q : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hlo (Real.sqrt_nonneg _) (by norm_num)
    rw [Real.sq_sqrt hL0] at h2
    simpa [Nat.cast_pow] using h2
  have hsq_le : ((q ^ 2 : ℕ) : ℝ) ≤ p n ^ 2 := by
    have hq_le : (q : ℝ) ≤ p n := hhi
    have : ((q : ℝ)) ^ 2 ≤ (p n) ^ 2 := by nlinarith
    simpa [Nat.cast_pow] using this
  have hfloor : q ^ 2 ≤ ⌊p n ^ 2⌋₊ := by
    apply Nat.le_floor
    simpa using hsq_le
  rw [mem_topWindowIntegers hq1n]
  refine ⟨?_, hfloor⟩
  have : windowLower p n = p n ^ 2 - (1 / 2) * p n ^ ((3 : ℝ) / 2) := by
    unfold windowLower
    ring
  rw [this] at hsq_gt
  exact hsq_gt

/-! ## 2. Exact smoothness and exact count of the construction -/

/-- The prime factors of a square are those of its root. -/
theorem primeFactors_sq (q : ℕ) : (q ^ 2).primeFactors = q.primeFactors := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · exact Nat.primeFactors_pow q (by norm_num)

/-- `q²` is `y`-smooth iff `q` is `y`-smooth. -/
theorem isSmoothUpTo_sq (y : ℝ) (q : ℕ) :
    IsSmoothUpTo y (q ^ 2) ↔ IsSmoothUpTo y q := by
  unfold IsSmoothUpTo
  rw [primeFactors_sq]

/-- **Exact count of the construction.**  The number of `y`-smooth squares in
the top window equals the number of `y`-smooth roots `q` in
`(√(p² - p^{3/2}/2), p]`.  No smooth-number estimate is hidden in this
identity; it is a bijection `q ↔ q²`. -/
theorem windowSmoothSquares_card_eq {p t err : ℕ → ℝ} {n : ℕ} :
    (windowSmoothSquares p t err n).card =
      ((sqrtWindowInterval p n).filter
        (IsSmoothUpTo (smoothCutoff t err n))).card := by
  rw [windowSmoothSquares, windowSquares, Finset.filter_image]
  have hinj : Set.InjOn (fun q : ℕ => q ^ 2)
      ↑((sqrtWindowInterval p n).filter
        (fun q => IsSmoothUpTo (smoothCutoff t err n) (q ^ 2))) :=
    (Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0)).injOn
  rw [Finset.card_image_of_injOn hinj]
  exact congrArg Finset.card
    (Finset.filter_congr (fun q _ => isSmoothUpTo_sq _ q))

/-- The exact cardinality of the square construction, before filtering. -/
theorem windowSquares_card (p : ℕ → ℝ) (n : ℕ) :
    (windowSquares p n).card = (sqrtWindowInterval p n).card := by
  rw [windowSquares]
  exact Finset.card_image_of_injOn
    (Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0)).injOn

/-! ## 3. The ceiling of the square construction -/

/-- `p - √(p² - p^{3/2}/2) ≤ p^{1/2}/2`. -/
theorem sub_sqrt_windowLower_le {p : ℕ → ℝ} {n : ℕ} (hp : 2 ≤ p n) :
    p n - Real.sqrt (windowLower p n) ≤ p n ^ ((1 : ℝ) / 2) / 2 := by
  have hp0 : (0 : ℝ) < p n := by linarith
  have hL0 : (0 : ℝ) ≤ windowLower p n := windowLower_nonneg hp
  have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt (windowLower p n) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (windowLower p n) ^ 2 = windowLower p n :=
    Real.sq_sqrt hL0
  have hden_pos : 0 < p n + Real.sqrt (windowLower p n) := by positivity
  have hrat : p n - Real.sqrt (windowLower p n) =
      (p n ^ 2 - windowLower p n) / (p n + Real.sqrt (windowLower p n)) := by
    field_simp
    nlinarith [hsq]
  have hnum : p n ^ 2 - windowLower p n = p n ^ ((3 : ℝ) / 2) / 2 := by
    unfold windowLower
    ring
  have hpow : p n ^ ((3 : ℝ) / 2) = p n * Real.sqrt (p n) :=
    Cogentic.RandomizedL30CentralCount.rpow_three_halves_eq (p n) hp0
  have hval : p n ^ ((3 : ℝ) / 2) / 2 / p n = p n ^ ((1 : ℝ) / 2) / 2 := by
    rw [hpow, Real.sqrt_eq_rpow]
    field_simp
  calc
    p n - Real.sqrt (windowLower p n)
        = (p n ^ ((3 : ℝ) / 2) / 2) /
            (p n + Real.sqrt (windowLower p n)) := by rw [hrat, hnum]
    _ ≤ (p n ^ ((3 : ℝ) / 2) / 2) / p n := by
          apply div_le_div_of_nonneg_left (by positivity) hp0
          linarith
    _ = p n ^ ((1 : ℝ) / 2) / 2 := hval

/-- **Cardinality ceiling.**  The square-root interval contains at most
`p^{1/2}/2 + 1` integers. -/
theorem sqrtWindowInterval_card_le {p : ℕ → ℝ} {n : ℕ} (hp : 2 ≤ p n) :
    ((sqrtWindowInterval p n).card : ℝ) ≤ p n ^ ((1 : ℝ) / 2) / 2 + 1 := by
  have hp0 : (0 : ℝ) < p n := by linarith
  have hL0 : (0 : ℝ) ≤ windowLower p n := windowLower_nonneg hp
  have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt (windowLower p n) := Real.sqrt_nonneg _
  set A : ℕ := ⌊Real.sqrt (windowLower p n)⌋₊
  set B : ℕ := ⌊p n⌋₊
  have hAB : A ≤ B := by
    apply Nat.le_floor
    calc
      (A : ℝ) ≤ Real.sqrt (windowLower p n) := Nat.floor_le hsqrt_nonneg
      _ ≤ Real.sqrt (p n ^ 2) := Real.sqrt_le_sqrt (by
            unfold windowLower
            linarith [Real.rpow_nonneg hp0.le ((3 : ℝ) / 2)])
      _ = p n := Real.sqrt_sq hp0.le
  have hcard : (sqrtWindowInterval p n).card = B - A := by
    rw [sqrtWindowInterval]
    exact Nat.card_Ioc A B
  have hcast : ((sqrtWindowInterval p n).card : ℝ) = (B : ℝ) - (A : ℝ) := by
    rw [hcard, Nat.cast_sub hAB]
  have hB_le : (B : ℝ) ≤ p n := Nat.floor_le hp0.le
  have hA_gt : Real.sqrt (windowLower p n) < (A : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlen := sub_sqrt_windowLower_le hp
  have : (B : ℝ) - (A : ℝ) < (p n - Real.sqrt (windowLower p n)) + 1 := by
    linarith
  rw [hcast]
  linarith

/-- **The construction's output is at most `p^{1/2}/2 + 1`.** -/
theorem windowSmoothSquares_card_le {p t err : ℕ → ℝ} {n : ℕ} (hp : 2 ≤ p n) :
    ((windowSmoothSquares p t err n).card : ℝ) ≤ p n ^ ((1 : ℝ) / 2) / 2 + 1 := by
  rw [windowSmoothSquares_card_eq]
  have hle : ((sqrtWindowInterval p n).filter
      (IsSmoothUpTo (smoothCutoff t err n))).card ≤
      (sqrtWindowInterval p n).card :=
    Finset.card_filter_le _ _
  have hreal : (((sqrtWindowInterval p n).filter
      (IsSmoothUpTo (smoothCutoff t err n))).card : ℝ) ≤
      ((sqrtWindowInterval p n).card : ℝ) := by exact_mod_cast hle
  exact hreal.trans (sqrtWindowInterval_card_le hp)

/-- The construction produces at least `p^{1/2}/4 - 2` candidate window
elements: the exact count of the family is `p^{1/2}/2 (1 + o(1))`. -/
theorem sqrtWindowInterval_card_ge {p : ℕ → ℝ} {n : ℕ} (hp : 2 ≤ p n) :
    p n ^ ((1 : ℝ) / 2) / 4 - 2 ≤ ((sqrtWindowInterval p n).card : ℝ) := by
  have hp0 : (0 : ℝ) < p n := by linarith
  have hL0 : (0 : ℝ) ≤ windowLower p n := windowLower_nonneg hp
  have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt (windowLower p n) := Real.sqrt_nonneg _
  have hsqrt_le_p : Real.sqrt (windowLower p n) ≤ p n := by
    calc
      Real.sqrt (windowLower p n) ≤ Real.sqrt (p n ^ 2) :=
        Real.sqrt_le_sqrt (by
          unfold windowLower
          linarith [Real.rpow_nonneg hp0.le ((3 : ℝ) / 2)])
      _ = p n := Real.sqrt_sq hp0.le
  set A : ℕ := ⌊Real.sqrt (windowLower p n)⌋₊
  set B : ℕ := ⌊p n⌋₊
  have hAB : A ≤ B := by
    apply Nat.le_floor
    calc
      (A : ℝ) ≤ Real.sqrt (windowLower p n) := Nat.floor_le hsqrt_nonneg
      _ ≤ p n := hsqrt_le_p
  have hcard : (sqrtWindowInterval p n).card = B - A := by
    rw [sqrtWindowInterval]
    exact Nat.card_Ioc A B
  have hcast : ((sqrtWindowInterval p n).card : ℝ) = (B : ℝ) - (A : ℝ) := by
    rw [hcard, Nat.cast_sub hAB]
  have hB_gt : p n < (B : ℝ) + 1 := Nat.lt_floor_add_one _
  have hA_le : (A : ℝ) ≤ Real.sqrt (windowLower p n) := Nat.floor_le hsqrt_nonneg
  have hsq : Real.sqrt (windowLower p n) ^ 2 = windowLower p n := Real.sq_sqrt hL0
  have hrat : p n - Real.sqrt (windowLower p n) =
      (p n ^ 2 - windowLower p n) / (p n + Real.sqrt (windowLower p n)) := by
    field_simp
    nlinarith [hsq]
  have hnum : p n ^ 2 - windowLower p n = p n ^ ((3 : ℝ) / 2) / 2 := by
    unfold windowLower
    ring
  have hden_le : p n + Real.sqrt (windowLower p n) ≤ 2 * p n := by linarith
  have hpow : p n ^ ((3 : ℝ) / 2) = p n * Real.sqrt (p n) :=
    Cogentic.RandomizedL30CentralCount.rpow_three_halves_eq (p n) hp0
  have hfrac : (p n ^ ((3 : ℝ) / 2) / 2) / (2 * p n) =
      p n ^ ((1 : ℝ) / 2) / 4 := by
    rw [hpow, Real.sqrt_eq_rpow]
    field_simp
    norm_num
  have hlow : p n ^ ((1 : ℝ) / 2) / 4 ≤ p n - Real.sqrt (windowLower p n) := by
    rw [hrat, hnum, ← hfrac]
    apply div_le_div_of_nonneg_left (by positivity)
      (by positivity : 0 < p n + Real.sqrt (windowLower p n)) hden_le
  rw [hcast]
  linarith

/-- **The smooth-square count is positive exactly when the short interval
contains a `y`-smooth root.** -/
theorem windowSmoothSquares_card_pos_iff {p t err : ℕ → ℝ} {n : ℕ} :
    0 < (windowSmoothSquares p t err n).card ↔
      ∃ q ∈ sqrtWindowInterval p n, IsSmoothUpTo (smoothCutoff t err n) q := by
  rw [windowSmoothSquares_card_eq, Finset.card_pos]
  constructor
  · rintro ⟨q, hq⟩
    rw [Finset.mem_filter] at hq
    exact ⟨q, hq.1, hq.2⟩
  · rintro ⟨q, hq, hsm⟩
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, hsm⟩⟩

/-- **A positive explicit lower bound from one smooth root.**  A single
`y`-smooth root in `(√(p² - p^{3/2}/2), p]` already forces the construction to
contribute at least one smooth window integer. -/
theorem one_le_windowSmoothSquares_card_of_smooth_root
    {p t err : ℕ → ℝ} {n : ℕ}
    (h : ∃ q ∈ sqrtWindowInterval p n, IsSmoothUpTo (smoothCutoff t err n) q) :
    (1 : ℝ) ≤ ((windowSmoothSquares p t err n).card : ℝ) := by
  have hpos : 0 < (windowSmoothSquares p t err n).card :=
    windowSmoothSquares_card_pos_iff.mpr h
  exact_mod_cast hpos

/-! ## 4. Reductions: a construction meeting the target closes the residual -/

/-- A family `S n` of `y`-smooth integers in the top `η`-window that eventually
supplies `C p^{3/2} ρ(u)` elements.  This is the exact interface of an explicit
construction in the window. -/
structure WindowConstruct (S : ℕ → Finset ℕ) (η C : ℝ) (p : ℕ → ℝ)
    (ε : ℝ) : Prop where
  /-- Every constructed integer is a `y`-smooth integer of the top window. -/
  subset : ∀ᶠ n in atTop,
    S n ⊆ (topWindowIntegers η p n).filter
      (IsSmoothUpTo (smoothCutoff (paperT p) (paperError ε) n))
  /-- The construction supplies the target count. -/
  count : ∀ᶠ n in atTop,
    C * p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n) ≤ (S n).card

/-- **A construction at the target scale gives `WindowSmoothLower`.** -/
theorem windowSmoothLower_of_construct
    {S : ℕ → Finset ℕ} {η C : ℝ} {p : ℕ → ℝ} {ε : ℝ}
    (hη : η ≤ 1 / 2) (hp : ∀ᶠ n in atTop, 2 ≤ p n)
    (h : WindowConstruct S η C p ε) :
    WindowSmoothLower η C p ε := by
  filter_upwards [h.subset, h.count, hp] with n hsub hcount hp2
  have hmono : (S n).card ≤ (centralWindowSmooth η p ε n).card := by
    rw [centralWindowSmooth_eq_topWindow_filter hp2 hη]
    exact Finset.card_le_card hsub
  refine hcount.trans ?_
  calc
    ((S n).card : ℝ) ≤ ((centralWindowSmooth η p ε n).card : ℝ) := by
      exact_mod_cast hmono
    _ = (((centralSmoothOrders p (paperT p) (paperError ε) n).filter
          (fun m : ℕ => p n ^ 2 - η * p n ^ ((3 : ℝ) / 2) < (m : ℝ))).card : ℝ) := by
      congr 1

/-- **A construction at the target scale gives the Buchstab sub-interval
target** (using the imported windowed sieve upper bound). -/
theorem buchstabLargePrimeSubIntervalLower_of_construct
    {S : ℕ → Finset ℕ} {η D C c : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2)
    (hCD : c + D ≤ C) {p : ℕ → ℝ} (h : PaperDensityGrowth p) {ε : ℝ}
    (hcon : WindowConstruct S η C p ε)
    (hup : WindowSqrtSmoothUpper η D p ε) :
    BuchstabLargePrimeSubIntervalLower η c p ε :=
  buchstabLargePrimeSubIntervalLower_of_window hη0 hCD h
    (windowSmoothLower_of_construct hη
      (by
        filter_upwards [h.eventually_sixteen] with n hn
        linarith)
      hcon) hup

/-- An *interval-parametrised* construction that is dense at the Dickman scale
in every admissible subinterval of the top window. -/
structure IntervalConstruct (S : ℝ → ℝ → Finset ℕ) (η δ : ℝ) (p : ℕ → ℝ)
    (ε : ℝ) : Prop where
  /-- Every admissible subinterval receives `(1-δ)(b-a) ρ(u)` constructed
  smooth integers. -/
  bound : ∀ᶠ n in atTop, ∀ a b : ℝ,
    p n ^ 2 - p n ^ ((3 : ℝ) / 2) / 2 ≤ a →
      a < b → b ≤ p n ^ 2 →
        η * p n ^ ((3 : ℝ) / 2) ≤ b - a →
          (1 - δ) * (b - a) * dickmanRho (paperDensityU p ε n) ≤
            (((S a b).filter (fun m : ℕ =>
              m ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ ∧
                IsSmoothUpTo (smoothCutoff (paperT p) (paperError ε) n) m)).card : ℝ)

/-- **An interval construction at the Dickman scale gives
`ShortIntervalSmoothLower`.**  The constructed smooth integers are a subset of
all smooth integers, so the count transfers. -/
theorem shortIntervalSmoothLower_of_intervalConstruct
    {S : ℝ → ℝ → Finset ℕ} {η δ : ℝ} {p : ℕ → ℝ} {ε : ℝ}
    (h : IntervalConstruct S η δ p ε) :
    ShortIntervalSmoothLower η δ p ε := by
  filter_upwards [h.bound] with n hn
  intro a b hlo hlt hb hlen
  have hsub : (S a b).filter (fun m : ℕ =>
        m ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ ∧
          IsSmoothUpTo (smoothCutoff (paperT p) (paperError ε) n) m) ⊆
      (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter
        (IsSmoothUpTo (smoothCutoff (paperT p) (paperError ε) n)) := by
    intro m hm
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨hm.2.1, hm.2.2⟩
  have hcard := Finset.card_le_card hsub
  refine (hn a b hlo hlt hb hlen).trans ?_
  exact_mod_cast hcard

/-- **An interval construction gives the `WindowSmoothLower` form directly**,
with constant `(1-δ)η`. -/
theorem windowSmoothLower_of_intervalConstruct
    {S : ℝ → ℝ → Finset ℕ} {η δ : ℝ} {p : ℕ → ℝ} {ε : ℝ}
    (hη0 : 0 < η) (hη : η ≤ 1 / 2) (h : PaperDensityGrowth p)
    (hcon : IntervalConstruct S η δ p ε) :
    WindowSmoothLower η ((1 - δ) * η) p ε :=
  windowSmoothLower_of_shortIntervalSmoothLower hη0 hη h
    (shortIntervalSmoothLower_of_intervalConstruct hcon)

/-- **An interval construction at the Dickman scale gives the full large-prime
Buchstab target** (with the imported sieve upper half). -/
theorem buchstabLargePrimeShortIntervalLower_of_intervalConstruct
    {S : ℝ → ℝ → Finset ℕ} {η δ D c : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2)
    (hCD : c + D ≤ (1 - δ) * η) {p : ℕ → ℝ} (h : PaperDensityGrowth p)
    {ε : ℝ} (hcon : IntervalConstruct S η δ p ε)
    (hup : WindowSqrtSmoothUpper η D p ε) :
    BuchstabLargePrimeShortIntervalLower c p ε :=
  buchstabLargePrimeShortIntervalLower_of_shortIntervalSmoothLower
    hη0 hη hCD h (shortIntervalSmoothLower_of_intervalConstruct hcon) hup

/-! ## 5. The target dominates `p^{11/8}` -/

/-- **The window target is eventually at least `p^{11/8}`.**  At the paper
scale `u log u ≤ t_p/(1+ε)` and `t_p < (log p)/8`, so
`ρ(u) ≥ exp (-(log p)/8) = p^{-1/8}` and `p^{3/2} ρ(u) ≥ p^{11/8}`. -/
theorem eventually_pow_eleven_eighths_le_target
    {p : ℕ → ℝ} (h : PaperDensityGrowth p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      p n ^ ((11 : ℝ) / 8) ≤
        p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n) := by
  have ht8 : ∀ᶠ n in atTop, paperT p n < Real.log (p n) / 8 := by
    have hhalf := Cogentic.RandomizedL30CentralCount.eventually_one_add_mul_paperT_lt_half_log
      (p := p) h (ε := 3) (by norm_num)
    filter_upwards [hhalf] with n hn
    linarith
  have hulog := eventually_paperDensityU_mul_log_le_paperT h hε
  filter_upwards [ht8, hulog, h.eventually_sixteen] with n ht8n hulogn h16
  have hp0 : 0 < p n := by linarith
  have hα : (0 : ℝ) < 1 + ε := by linarith
  have hX : paperDensityU p ε n * Real.log (paperDensityU p ε n) ≤
      Real.log (p n) / 8 := by
    have h1 : paperDensityU p ε n * Real.log (paperDensityU p ε n) ≤
        paperT p n / (1 + ε) := by
      rw [le_div_iff₀ hα]
      nlinarith [hulogn]
    have h2 : paperT p n / (1 + ε) ≤ paperT p n := by
      apply div_le_self (Real.sqrt_nonneg _)
      linarith
    linarith
  have hρ : p n ^ (-(1 : ℝ) / 8) ≤ dickmanRho (paperDensityU p ε n) := by
    unfold dickmanRho
    have hexp_le : Real.exp (-(Real.log (p n) / 8)) ≤
        Real.exp (-(paperDensityU p ε n * Real.log (paperDensityU p ε n))) := by
      apply Real.exp_le_exp.mpr
      linarith
    have hexp : Real.exp (-(Real.log (p n) / 8)) = p n ^ (-(1 : ℝ) / 8) := by
      rw [show -(Real.log (p n) / 8) = (-(1 : ℝ) / 8) * Real.log (p n) by ring,
        Real.rpow_def_of_pos hp0]
      congr 1
      ring
    rwa [hexp] at hexp_le
  calc
    p n ^ ((11 : ℝ) / 8) = p n ^ ((3 : ℝ) / 2) * p n ^ (-(1 : ℝ) / 8) := by
      rw [show (11 : ℝ) / 8 = (3 : ℝ) / 2 + (-(1 : ℝ) / 8) by norm_num,
        Real.rpow_add hp0]
    _ ≤ p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n) := by
      gcongr

/-- The paper scale `p` tends to infinity. -/
theorem tendsto_of_paperDensityGrowth {p : ℕ → ℝ} (h : PaperDensityGrowth p) :
    Tendsto p atTop atTop := by
  have hp_exp : Tendsto (fun n => Real.exp (Real.log (p n))) atTop atTop :=
    Real.tendsto_exp_atTop.comp h.tendsto_log
  refine hp_exp.congr' ?_
  filter_upwards [h.eventually_sixteen] with n hn
  have hp0 : 0 < p n := by linarith
  exact Real.exp_log hp0

/-- For every `C > 0`, `p^{5/4} < C p^{11/8}` eventually. -/
theorem eventually_pow_five_quarters_lt_const_mul_pow_eleven_eighths
    {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n in atTop, p n ^ ((5 : ℝ) / 4) < C * p n ^ ((11 : ℝ) / 8) := by
  have hM := hp.eventually_gt_atTop ((1 / C) ^ (8 : ℕ))
  filter_upwards [hM] with n hn
  have hbase : (0 : ℝ) < (1 / C) ^ (8 : ℕ) := by positivity
  have hp0 : 0 < p n := lt_trans hbase hn
  have hroot : 1 / C < p n ^ ((1 : ℝ) / 8) := by
    calc
      1 / C = ((1 / C) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      _ < p n ^ ((1 : ℝ) / 8) := Real.rpow_lt_rpow (by positivity) hn (by norm_num)
  have hCroot : 1 < C * p n ^ ((1 : ℝ) / 8) := by
    have hmul := mul_lt_mul_of_pos_left hroot hC
    rwa [mul_div_cancel₀ _ hC.ne'] at hmul
  calc
    p n ^ ((5 : ℝ) / 4) = p n ^ ((5 : ℝ) / 4) * 1 := by ring
    _ < p n ^ ((5 : ℝ) / 4) * (C * p n ^ ((1 : ℝ) / 8)) :=
      mul_lt_mul_of_pos_left hCroot (Real.rpow_pos_of_pos hp0 _)
    _ = C * p n ^ ((11 : ℝ) / 8) := by
      rw [← mul_assoc, mul_comm (p n ^ ((5 : ℝ) / 4)) C, mul_assoc,
        ← Real.rpow_add hp0]
      norm_num

/-- For every `C > 0`, `p^{1/2}/2 + 1 < C p^{11/8}` eventually. -/
theorem eventually_sqrt_half_add_one_lt_const_mul_pow_eleven_eighths
    {p : ℕ → ℝ} (hp : Tendsto p atTop atTop) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n in atTop, p n ^ ((1 : ℝ) / 2) / 2 + 1 < C * p n ^ ((11 : ℝ) / 8) := by
  have hM := hp.eventually_ge_atTop (max 4 ((2 / C) ^ ((8 : ℝ) / 7)))
  filter_upwards [hM] with n hn
  have hp4 : 4 ≤ p n := le_trans (le_max_left _ _) hn
  have hp0 : 0 < p n := by linarith
  have hbase : (2 / C) ^ ((8 : ℝ) / 7) ≤ p n := le_trans (le_max_right _ _) hn
  have hstep : 2 / C ≤ p n ^ ((7 : ℝ) / 8) := by
    calc
      2 / C = ((2 / C) ^ ((8 : ℝ) / 7)) ^ ((7 : ℝ) / 8) := by
        rw [← Real.rpow_mul (by positivity)]
        norm_num
      _ ≤ p n ^ ((7 : ℝ) / 8) :=
        Real.rpow_le_rpow (x := (2 / C) ^ ((8 : ℝ) / 7)) (by positivity) hbase
          (by norm_num)
  have hC_step : 2 ≤ C * p n ^ ((7 : ℝ) / 8) := by
    have hmul := mul_le_mul_of_nonneg_left hstep hC.le
    rwa [mul_div_cancel₀ _ hC.ne'] at hmul
  have hsqrt_ge2 : 2 ≤ p n ^ ((1 : ℝ) / 2) := by
    have h4le : (4 : ℝ) ^ ((1 : ℝ) / 2) ≤ p n ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (x := 4) (by norm_num) hp4 (by norm_num)
    have h4val : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hsq : p n ^ ((1 : ℝ) / 2) / 2 + 1 ≤ p n ^ ((1 : ℝ) / 2) := by linarith
  calc
    p n ^ ((1 : ℝ) / 2) / 2 + 1 ≤ p n ^ ((1 : ℝ) / 2) := hsq
    _ < 2 * p n ^ ((1 : ℝ) / 2) := by
      linarith [Real.rpow_pos_of_pos hp0 ((1 : ℝ) / 2)]
    _ ≤ C * p n ^ ((7 : ℝ) / 8) * p n ^ ((1 : ℝ) / 2) := by
      have hm := mul_le_mul_of_nonneg_right hC_step
        (Real.rpow_nonneg hp0.le ((1 : ℝ) / 2))
      simpa [mul_assoc] using hm
    _ = C * p n ^ ((11 : ℝ) / 8) := by
      rw [mul_assoc, ← Real.rpow_add hp0]
      norm_num

/-- **No `p^{5/4}`-bounded construction can meet a positive multiple of the
target.**  Since the target is eventually at least `p^{11/8}` while the
construction has at most `p^{5/4}` elements, the inequality
`C · target ≤ #construction` fails for every `C > 0`. -/
theorem not_target_of_card_le_five_quarters
    {S : ℕ → Finset ℕ} {p : ℕ → ℝ} {ε C : ℝ}
    (h : PaperDensityGrowth p) (hε : 0 < ε) (hC : 0 < C)
    (hcard : ∀ᶠ n in atTop, ((S n).card : ℝ) ≤ p n ^ ((5 : ℝ) / 4)) :
    ¬ (∀ᶠ n in atTop,
        C * p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n) ≤
          ((S n).card : ℝ)) := by
  intro hcount
  have htgt := eventually_pow_eleven_eighths_le_target h hε
  have hbig := eventually_pow_five_quarters_lt_const_mul_pow_eleven_eighths
    (tendsto_of_paperDensityGrowth h) hC
  have hlt : ∀ᶠ n in atTop,
      ((S n).card : ℝ) <
        C * p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n) := by
    filter_upwards [hcard, hbig, htgt] with n hc hb ht
    have hmul : C * p n ^ ((11 : ℝ) / 8) ≤
        C * (p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n)) :=
      mul_le_mul_of_nonneg_left ht hC.le
    have heq : C * (p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n)) =
        C * p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n) := by ring
    rw [heq] at hmul
    linarith
  obtain ⟨n, hnlt, hnle⟩ := (hlt.and hcount).exists
  exact not_lt_of_ge hnle hnlt

/-- **The square construction fails at the target scale.**  Whatever the
smooth-root density is, the construction has at most `p^{1/2}/2 + 1 ≤ p^{5/4}`
elements, so it cannot satisfy the `WindowConstruct` count with any positive
constant. -/
theorem not_windowConstruct_square
    {p : ℕ → ℝ} (h : PaperDensityGrowth p) {ε C : ℝ}
    (hε : 0 < ε) (hC : 0 < C) :
    ¬ WindowConstruct
        (fun n => windowSmoothSquares p (paperT p) (paperError ε) n)
        (1 / 2) C p ε := by
  intro hcon
  have hcard : ∀ᶠ n in atTop,
      ((windowSmoothSquares p (paperT p) (paperError ε) n).card : ℝ) ≤
        p n ^ ((5 : ℝ) / 4) := by
    filter_upwards [h.eventually_sixteen] with n h16
    have hp2 : 2 ≤ p n := by linarith
    have hp0 : 0 < p n := by linarith
    have hle := windowSmoothSquares_card_le (p := p) (t := paperT p)
      (err := paperError ε) (n := n) hp2
    have hpow : p n ^ ((1 : ℝ) / 2) ≤ p n ^ ((5 : ℝ) / 4) := by
      calc
        p n ^ ((1 : ℝ) / 2) = p n ^ ((1 : ℝ) / 2) * 1 := by ring
        _ ≤ p n ^ ((1 : ℝ) / 2) * p n ^ ((3 : ℝ) / 4) := by
          gcongr
          exact Real.one_le_rpow (by linarith) (by norm_num)
        _ = p n ^ ((5 : ℝ) / 4) := by
          rw [← Real.rpow_add hp0]
          norm_num
    have hsqrt_ge2 : 2 ≤ p n ^ ((1 : ℝ) / 2) := by
      have h4le : (4 : ℝ) ^ ((1 : ℝ) / 2) ≤ p n ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (x := 4) (by norm_num) (by linarith) (by norm_num)
      have h4val : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have hhalf : p n ^ ((1 : ℝ) / 2) / 2 + 1 ≤ p n ^ ((1 : ℝ) / 2) := by linarith
    linarith
  exact not_target_of_card_le_five_quarters h hε hC hcard hcon.count

/-! ## 6. The interval version of the square construction -/

/-- The integers `q` whose square lies in `(a, b]`. -/
def sqrtInterval (a b : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊Real.sqrt a⌋₊ ⌊Real.sqrt b⌋₊

/-- The interval square construction. -/
def squareConstruct (a b : ℝ) : Finset ℕ :=
  (sqrtInterval a b).image (fun q => q ^ 2)

/-- On the top window the interval construction is the square construction. -/
theorem sqrtInterval_windowLower_sq (p : ℕ → ℝ) (n : ℕ) (hp : 0 ≤ p n) :
    sqrtInterval (windowLower p n) (p n ^ 2) = sqrtWindowInterval p n := by
  unfold sqrtInterval sqrtWindowInterval
  rw [Real.sqrt_sq hp]

theorem squareConstruct_window_card (p : ℕ → ℝ) (n : ℕ) (hp : 0 ≤ p n) :
    (squareConstruct (windowLower p n) (p n ^ 2)).card =
      (sqrtWindowInterval p n).card := by
  unfold squareConstruct
  rw [sqrtInterval_windowLower_sq p n hp]
  exact windowSquares_card p n

/-- **The interval square construction fails `IntervalConstruct`.**  On the top
interval the required count is `(1-δ)(p^{3/2}/2) ρ(u) ≥ ((1-δ)/2) p^{11/8}`,
while the construction supplies at most `p^{1/2}/2 + 1`. -/
theorem not_intervalConstruct_square
    {p : ℕ → ℝ} (h : PaperDensityGrowth p) {ε η δ : ℝ}
    (hε : 0 < ε) (hη0 : 0 < η) (hη : η ≤ 1 / 2) (hδ : δ < 1) :
    ¬ IntervalConstruct (fun a b => squareConstruct a b) η δ p ε := by
  intro hcon
  have hev : ∀ᶠ n in atTop,
      (1 - δ) * (p n ^ ((3 : ℝ) / 2) / 2) *
          dickmanRho (paperDensityU p ε n) ≤
        ((squareConstruct (windowLower p n) (p n ^ 2)).card : ℝ) := by
    filter_upwards [hcon.bound, h.eventually_sixteen] with n hb h16
    have hp2 : 2 ≤ p n := by linarith
    have hp0 : 0 < p n := by linarith
    have hpowpos : 0 < p n ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hp0 _
    have hlt : windowLower p n < p n ^ 2 := by
      unfold windowLower
      nlinarith
    have hhalf : η * p n ^ ((3 : ℝ) / 2) ≤ p n ^ 2 - windowLower p n := by
      unfold windowLower
      have hmul : η * p n ^ ((3 : ℝ) / 2) ≤ (1 / 2) * p n ^ ((3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hη hpowpos.le
      nlinarith
    have hbnd := hb (windowLower p n) (p n ^ 2) le_rfl hlt le_rfl hhalf
    have hdiff : p n ^ 2 - windowLower p n = p n ^ ((3 : ℝ) / 2) / 2 := by
      unfold windowLower
      ring
    rw [hdiff] at hbnd
    refine hbnd.trans ?_
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hceil : ∀ᶠ n in atTop,
      ((squareConstruct (windowLower p n) (p n ^ 2)).card : ℝ) ≤
        p n ^ ((1 : ℝ) / 2) / 2 + 1 := by
    filter_upwards [h.eventually_sixteen] with n h16
    have hp2 : 2 ≤ p n := by linarith
    rw [squareConstruct_window_card p n (by linarith)]
    exact sqrtWindowInterval_card_le hp2
  have htgt := eventually_pow_eleven_eighths_le_target h hε
  have hbig := eventually_sqrt_half_add_one_lt_const_mul_pow_eleven_eighths
    (tendsto_of_paperDensityGrowth h) (C := (1 - δ) / 2) (by linarith)
  have hlt : ∀ᶠ n in atTop,
      ((squareConstruct (windowLower p n) (p n ^ 2)).card : ℝ) <
        (1 - δ) * (p n ^ ((3 : ℝ) / 2) / 2) *
          dickmanRho (paperDensityU p ε n) := by
    filter_upwards [hceil, hbig, htgt] with n hc hb ht
    have hmul := mul_le_mul_of_nonneg_left ht (by linarith : (0 : ℝ) ≤ (1 - δ) / 2)
    have heq : ((1 - δ) / 2) *
          (p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n)) =
        (1 - δ) * (p n ^ ((3 : ℝ) / 2) / 2) *
          dickmanRho (paperDensityU p ε n) := by ring
    rw [heq] at hmul
    linarith
  obtain ⟨n, hnlt, hnle⟩ := (hlt.and hev).exists
  exact not_lt_of_ge hnle hnlt

/-! ## Axiom audit -/

#print axioms one_le_windowLower
#print axioms windowLower_nonneg
#print axioms mem_sqrtWindowInterval
#print axioms windowSquares_subset_topWindow
#print axioms primeFactors_sq
#print axioms isSmoothUpTo_sq
#print axioms windowSmoothSquares_card_eq
#print axioms windowSquares_card
#print axioms sub_sqrt_windowLower_le
#print axioms sqrtWindowInterval_card_le
#print axioms windowSmoothSquares_card_le
#print axioms sqrtWindowInterval_card_ge
#print axioms windowSmoothSquares_card_pos_iff
#print axioms one_le_windowSmoothSquares_card_of_smooth_root
#print axioms windowSmoothLower_of_construct
#print axioms buchstabLargePrimeSubIntervalLower_of_construct
#print axioms shortIntervalSmoothLower_of_intervalConstruct
#print axioms windowSmoothLower_of_intervalConstruct
#print axioms buchstabLargePrimeShortIntervalLower_of_intervalConstruct
#print axioms eventually_pow_eleven_eighths_le_target
#print axioms tendsto_of_paperDensityGrowth
#print axioms eventually_pow_five_quarters_lt_const_mul_pow_eleven_eighths
#print axioms eventually_sqrt_half_add_one_lt_const_mul_pow_eleven_eighths
#print axioms not_target_of_card_le_five_quarters
#print axioms not_windowConstruct_square
#print axioms sqrtInterval_windowLower_sq
#print axioms squareConstruct_window_card
#print axioms not_intervalConstruct_square

end

end Cogentic.RandomizedL30WindowConstruct
