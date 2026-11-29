import Cogentic.RandomizedL30WindowDyadic
import Cogentic.RandomizedL30BuchstabSubInterval

set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

/-!
# L30: the top-window smooth count as a short-interval sieve problem

`Cogentic.RandomizedL30BuchstabSubInterval` reduced the large-prime Buchstab
target to the two window inputs

```
WindowSmoothLower       η C p ε
WindowSqrtSmoothUpper   η D p ε
```

and `Cogentic.RandomizedL30WindowDyadic` showed that the available *global*
smooth count does not localise into the top window.  The present file attacks
the remaining lower bound with the natural sieve/fundamental-lemma formulation
and records exactly what is, and what is not, available.

## What this file proves

* **The window is a genuine interval.**  `topWindowIntegers η p n` is the finite
  set of integers in `(p² - η p^{3/2}, p²]`, and
  `centralWindowSmooth_eq_topWindow_filter` identifies the smooth window of
  `Cogentic.RandomizedL30BuchstabSubInterval` with the `y`-smooth integers of
  that interval (`y = exp ((1+ε) t_p)`), for `η ≤ 1/2`.

* **The Buchstab window split, in windowed form**
  (`centralWindowSmooth_card_eq_large_add_small`): the smooth window count is
  the large-prime Buchstab count plus the small-prime count.  This is the
  arithmetic identity behind the transfer.

* **The exact missing estimate.**  The residual is isolated as
  `ShortIntervalSmoothLower η δ p ε`: for every interval `(a,b]` of length at
  least `η p^{3/2}` inside the top half `(p² - p^{3/2}/2, p²]` of the central
  Hasse interval, the number of `y`-smooth integers is at least
  `(1-δ) (b-a) ρ(u)`, `u = paperDensityU p ε`.  Equivalently, the local
  Dickman density `ρ(u) = exp (-u log u)` is attained in short intervals with
  relative sieve error `δ`.  This is a *lower-bound fundamental lemma on
  intervals of length `p^{3/2}` at height `p²`*; no module in the tree proves
  it, and Section 6 explains why the ordinary sieve counts the wrong set.

* **The reduction.**  `windowSmoothLower_of_shortIntervalSmoothLower` derives
  `WindowSmoothLower η ((1-δ)η)`, and hence
  `buchstabLargePrimeSubIntervalLower_of_shortIntervalSmoothLower`,
  `largePrimeSmoothWindowLower_of_shortIntervalSmoothLower` and
  `buchstabLargePrimeShortIntervalLower_of_shortIntervalSmoothLower`, the last
  being the full large-prime Buchstab target.  The transfer uses the imported
  `WindowSqrtSmoothUpper` as the sieve *upper* half.  Combined with a sharp
  global upper bound, the window lower bound also gives `WindowEquidistribution`.

* **Why the classical sieve does not close the gap.**  A sieve (Legendre /
  fundamental lemma) counts integers with *no small* prime factor, i.e. `y`-rough
  integers; the target counts integers with *no large* prime factor, i.e.
  `y`-smooth integers.  `smoothCount_add_roughCount_le` shows the two counts are
  almost complementary, and `exists_isRoughUpTo_not_isSmoothUpTo` exhibits a
  `y`-rough integer which is not `y`-smooth.  Hence a rough-count lower bound
  cannot be converted into the required smooth-count lower bound.

No `sorry`, `admit`, `axiom` or `native_decide` is used, the target is not
assumed, and no count or mass is set to zero.
-/

namespace Cogentic.RandomizedL30WindowSieve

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

/-! ## 1. The top window as a finite interval -/

/-- The integers in the top `η`-window `(p² - η p^{3/2}, p²]`. -/
def topWindowIntegers (η : ℝ) (p : ℕ → ℝ) (n : ℕ) : Finset ℕ :=
  Finset.Ioc ⌊p n ^ 2 - η * p n ^ ((3 : ℝ) / 2)⌋₊ ⌊p n ^ 2⌋₊

/-- Membership in the top window. -/
theorem mem_topWindowIntegers {η : ℝ} {p : ℕ → ℝ} {n m : ℕ}
    (hm : 1 ≤ m) :
    m ∈ topWindowIntegers η p n ↔
      p n ^ 2 - η * p n ^ ((3 : ℝ) / 2) < (m : ℝ) ∧ m ≤ ⌊p n ^ 2⌋₊ := by
  unfold topWindowIntegers
  rw [Finset.mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Nat.lt_of_floor_lt h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    by_cases hT : (0 : ℝ) ≤ p n ^ 2 - η * p n ^ ((3 : ℝ) / 2)
    · exact (Nat.floor_lt hT).mpr h1
    · push Not at hT
      rw [Nat.floor_of_nonpos hT.le]
      omega

/-- The top window lies in the top dyadic block `(p²/2, p²]`.  This is the
elementary comparison `p^{3/2} ≤ p²`; it is the reason a bare global cardinality
count cannot localise into the window. -/
theorem topWindowIntegers_subset_Ioc_half {η : ℝ} {p : ℕ → ℝ} {n : ℕ}
    (hp : 2 ≤ p n) (hη : η ≤ 1 / 2) :
    topWindowIntegers η p n ⊆ Finset.Ioc (⌊p n ^ 2⌋₊ / 2) ⌊p n ^ 2⌋₊ := by
  intro m hm
  unfold topWindowIntegers at hm
  rw [Finset.mem_Ioc] at hm ⊢
  refine ⟨?_, hm.2⟩
  have hp0 : (0 : ℝ) < p n := by linarith
  have hp1 : (1 : ℝ) ≤ p n := by linarith
  have hpow_le : p n ^ ((3 : ℝ) / 2) ≤ p n ^ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le hp1
      (by norm_num : ((3 : ℝ) / 2) ≤ (2 : ℝ))
    simpa [Real.rpow_natCast] using h
  have hpow_nonneg : (0 : ℝ) ≤ p n ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hp0.le _
  have hmul : η * p n ^ ((3 : ℝ) / 2) ≤ (1 / 2) * p n ^ ((3 : ℝ) / 2) :=
    mul_le_mul_of_nonneg_right hη hpow_nonneg
  have hth : p n ^ 2 / 2 ≤ p n ^ 2 - η * p n ^ ((3 : ℝ) / 2) := by linarith
  have hfloor : ⌊p n ^ 2 - η * p n ^ ((3 : ℝ) / 2)⌋₊ < m := hm.1
  have hreal : p n ^ 2 / 2 < (m : ℝ) :=
    lt_of_le_of_lt hth (Nat.lt_of_floor_lt hfloor)
  have hBhalf : ((⌊p n ^ 2⌋₊ / 2 : ℕ) : ℝ) ≤ p n ^ 2 / 2 := by
    have h := Nat.div_mul_le_self ⌊p n ^ 2⌋₊ 2
    have h' : ((⌊p n ^ 2⌋₊ / 2 : ℕ) : ℝ) * 2 ≤ (⌊p n ^ 2⌋₊ : ℝ) := by
      exact_mod_cast h
    have hB : (⌊p n ^ 2⌋₊ : ℝ) ≤ p n ^ 2 := Nat.floor_le (by positivity)
    nlinarith
  exact_mod_cast lt_of_le_of_lt hBhalf hreal

/-! ## 2. The windowed smooth set is the smooth set of the interval -/

/-- **The window identity.**  For `η ≤ 1/2` the smooth top-window set of
`RandomizedL30BuchstabSubInterval` is exactly the set of `y`-smooth integers in
`(p² - η p^{3/2}, p²]`.  This turns the count-level window statements into
genuine short-interval smooth-number counts. -/
theorem centralWindowSmooth_eq_topWindow_filter
    {η : ℝ} {p : ℕ → ℝ} {ε : ℝ} {n : ℕ}
    (hp : 2 ≤ p n) (hη : η ≤ 1 / 2) :
    centralWindowSmooth η p ε n =
      (topWindowIntegers η p n).filter
        (IsSmoothUpTo (smoothCutoff (paperT p) (paperError ε) n)) := by
  classical
  have hp0 : (0 : ℝ) < p n := by linarith
  have hpow_nonneg : (0 : ℝ) ≤ p n ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hp0.le _
  have hTge : p n ^ 2 - p n ^ ((3 : ℝ) / 2) / 2 ≤
      p n ^ 2 - η * p n ^ ((3 : ℝ) / 2) := by
    have hmul : η * p n ^ ((3 : ℝ) / 2) ≤
        (1 / 2) * p n ^ ((3 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hη hpow_nonneg
    linarith
  have hlo2 : (2 : ℝ) ≤ p n ^ 2 - p n ^ ((3 : ℝ) / 2) / 2 :=
    two_le_centralInterval_lower hp
  have hTnonneg : (0 : ℝ) ≤ p n ^ 2 - η * p n ^ ((3 : ℝ) / 2) := by linarith
  ext m
  unfold centralWindowSmooth centralSmoothOrders centralOrderInterval
    topWindowIntegers topWindowThreshold
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter,
    Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨⟨hlo, hhi⟩, hsm⟩, hth⟩
    exact ⟨⟨(Nat.floor_lt hTnonneg).mpr hth, hhi⟩, hsm⟩
  · rintro ⟨⟨hfloor, hhi⟩, hsm⟩
    have hlt : p n ^ 2 - η * p n ^ ((3 : ℝ) / 2) < (m : ℝ) :=
      Nat.lt_of_floor_lt hfloor
    refine ⟨⟨⟨?_, hhi⟩, hsm⟩, hlt⟩
    exact Nat.ceil_le.mpr (by linarith)

/-- The cardinality form of the window identity. -/
theorem centralWindowSmooth_card_eq_topWindow_filter
    {η : ℝ} {p : ℕ → ℝ} {ε : ℝ} {n : ℕ}
    (hp : 2 ≤ p n) (hη : η ≤ 1 / 2) :
    ((centralWindowSmooth η p ε n).card : ℝ) =
      (((topWindowIntegers η p n).filter
        (IsSmoothUpTo (smoothCutoff (paperT p) (paperError ε) n))).card : ℝ) := by
  rw [centralWindowSmooth_eq_topWindow_filter hp hη]

/-- The smooth window is a subset of the whole window. -/
theorem topWindowSmooth_subset_topWindowIntegers
    {η : ℝ} {p : ℕ → ℝ} {ε : ℝ} {n : ℕ} :
    (topWindowIntegers η p n).filter
        (IsSmoothUpTo (smoothCutoff (paperT p) (paperError ε) n)) ⊆
      topWindowIntegers η p n :=
  Finset.filter_subset _ _

/-- The smooth window count is at most the number of integers in the window. -/
theorem topWindowSmooth_card_le_topWindowIntegers_card
    {η : ℝ} {p : ℕ → ℝ} {ε : ℝ} {n : ℕ} :
    ((topWindowIntegers η p n).filter
        (IsSmoothUpTo (smoothCutoff (paperT p) (paperError ε) n))).card ≤
      (topWindowIntegers η p n).card :=
  Finset.card_le_card (Finset.filter_subset _ _)

/-! ## 3. The Buchstab window split, windowed form -/

/-- **The smooth window is the large-prime part plus the small-prime part.**
This is the windowed form of the exact Buchstab split
`centralSmoothOrders_window_card_eq_large_add_small`. -/
theorem centralWindowSmooth_card_eq_large_add_small
    {η : ℝ} {p : ℕ → ℝ} {ε : ℝ} {n : ℕ} (hp : 2 ≤ p n) :
    ((centralWindowSmooth η p ε n).card : ℝ) =
      (((buchstabLargePrimePairs p (paperT p) (paperError ε) n).filter
          (fun q : ℕ × ℕ =>
            topWindowThreshold p η n < (q.2 : ℝ) * (q.1 : ℝ))).card : ℝ) +
        (((buchstabSmallPrimePairs p (paperT p) (paperError ε) n).filter
          (fun q : ℕ × ℕ =>
            topWindowThreshold p η n < (q.2 : ℝ) * (q.1 : ℝ))).card : ℝ) := by
  simpa [centralWindowSmooth, topWindowThreshold] using
    centralSmoothOrders_window_card_eq_large_add_small
      (p := p) (t := paperT p) (err := paperError ε) (n := n) hp
      (topWindowThreshold p η n)

/-! ## 4. The exact missing estimate: a lower-bound fundamental lemma -/

/-- **The missing lower-bound fundamental lemma on the top window.**

For every interval `(a,b]` of length at least `η p^{3/2}` contained in the top
half `(p² - p^{3/2}/2, p²]` of the central Hasse interval, the number of
`y`-smooth integers (`y = exp ((1+ε)t_p)`) is at least
`(1-δ) (b-a) ρ(u)` with `u = paperDensityU p ε`.  The parameter `δ ∈ [0,1]` is
the explicit *relative sieve error*.

This is the precise short-interval Dickman lower bound at height `p²` and length
`p^{3/2}`.  It is *not* proved in this file (and is not available in the
tree); it is the residual identified by the reduction below.  The ordinary
sieve (Section 6) counts `y`-*rough* integers, the complementary set, so it
does not supply this statement. -/
def ShortIntervalSmoothLower (η δ : ℝ) (p : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ a b : ℝ,
    p n ^ 2 - p n ^ ((3 : ℝ) / 2) / 2 ≤ a →
      a < b → b ≤ p n ^ 2 →
        η * p n ^ ((3 : ℝ) / 2) ≤ b - a →
          (1 - δ) * (b - a) * dickmanRho (paperDensityU p ε n) ≤
            (((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter
              (IsSmoothUpTo (smoothCutoff (paperT p) (paperError ε) n))).card : ℝ)

/-- **The fundamental lemma gives the total-window lower bound.**  Specialising
the interval `(a,b]` to the top window `(p² - η p^{3/2}, p²]` gives
`WindowSmoothLower η ((1-δ)η)`. -/
theorem windowSmoothLower_of_shortIntervalSmoothLower
    {η δ : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2) {p : ℕ → ℝ}
    (h : PaperDensityGrowth p) {ε : ℝ}
    (hSI : ShortIntervalSmoothLower η δ p ε) :
    WindowSmoothLower η ((1 - δ) * η) p ε := by
  have hp2 : ∀ᶠ n in atTop, (2 : ℝ) ≤ p n := by
    filter_upwards [h.eventually_sixteen] with n hn
    linarith
  filter_upwards [hSI, hp2] with n hsi hp
  have hp0 : (0 : ℝ) < p n := by linarith
  have hpow_nonneg : (0 : ℝ) ≤ p n ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hp0.le _
  have hpow_pos : (0 : ℝ) < p n ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hp0 _
  have hlow : p n ^ 2 - p n ^ ((3 : ℝ) / 2) / 2 ≤
      p n ^ 2 - η * p n ^ ((3 : ℝ) / 2) := by
    have hmul : η * p n ^ ((3 : ℝ) / 2) ≤
        (1 / 2) * p n ^ ((3 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hη hpow_nonneg
    linarith
  have hlt : p n ^ 2 - η * p n ^ ((3 : ℝ) / 2) < p n ^ 2 := by
    nlinarith [mul_pos hη0 hpow_pos]
  have hinst := hsi (p n ^ 2 - η * p n ^ ((3 : ℝ) / 2)) (p n ^ 2)
    hlow hlt le_rfl (by ring_nf; exact le_refl _)
  have hinst' : (1 - δ) * (η * p n ^ ((3 : ℝ) / 2)) *
        dickmanRho (paperDensityU p ε n) ≤
      ((centralWindowSmooth η p ε n).card : ℝ) := by
    have hbase : (1 - δ) * (p n ^ 2 - (p n ^ 2 - η * p n ^ ((3 : ℝ) / 2))) *
          dickmanRho (paperDensityU p ε n) ≤
        (((topWindowIntegers η p n).filter
          (IsSmoothUpTo (smoothCutoff (paperT p) (paperError ε) n))).card : ℝ) := by
      simpa [topWindowIntegers] using hinst
    have hdiff : p n ^ 2 - (p n ^ 2 - η * p n ^ ((3 : ℝ) / 2)) =
        η * p n ^ ((3 : ℝ) / 2) := by ring
    rw [hdiff] at hbase
    rw [centralWindowSmooth_card_eq_topWindow_filter (p := p) (ε := ε) hp hη]
    exact hbase
  have hgoal : ((1 - δ) * η) * p n ^ ((3 : ℝ) / 2) *
        dickmanRho (paperDensityU p ε n) ≤
      (((centralSmoothOrders p (paperT p) (paperError ε) n).filter
        (fun m : ℕ => p n ^ 2 - η * p n ^ ((3 : ℝ) / 2) < (m : ℝ))).card : ℝ) := by
    calc
      ((1 - δ) * η) * p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n)
          = (1 - δ) * (η * p n ^ ((3 : ℝ) / 2)) *
              dickmanRho (paperDensityU p ε n) := by ring
      _ ≤ ((centralWindowSmooth η p ε n).card : ℝ) := hinst'
      _ = (((centralSmoothOrders p (paperT p) (paperError ε) n).filter
            (fun m : ℕ => p n ^ 2 - η * p n ^ ((3 : ℝ) / 2) < (m : ℝ))).card : ℝ) := by
            rw [centralWindowSmooth]
            congr 1
  simpa [WindowSmoothLower] using hgoal

/-! ## 5. Reductions to the Buchstab targets -/

/-- The smooth numbers in the window that have a prime factor above `√y` form
the *cofactor-window* description of the large-prime Buchstab part.  By
`card_largePrimePairs_window_eq_largePrimeSmoothWindow` they are in bijection
with the Buchstab pairs `(P,a)`, `√y < P ≤ y`, `a` `P`-smooth, with `a P` in the
top window. -/
theorem largePrimeSmoothWindow_subset_windowSmooth
    {p : ℕ → ℝ} {ε : ℝ} {n : ℕ} (T : ℝ) :
    LargePrimeSmoothWindow p (paperT p) (paperError ε) n T ⊆
      (centralSmoothOrders p (paperT p) (paperError ε) n).filter
        (fun m : ℕ => T < (m : ℝ)) := by
  intro m hm
  unfold LargePrimeSmoothWindow at hm
  exact (Finset.mem_filter.mp hm).1

/-- A large-prime window lower bound implies the total-window lower bound with
any smaller constant.  This is the smooth-number form of the fact that the
large-prime Buchstab part is a sub-part of the whole smooth window. -/
theorem windowSmoothLower_of_largePrimeSmoothWindowLower
    {η c C : ℝ} (hcC : C ≤ c) {p : ℕ → ℝ}
    (h : PaperDensityGrowth p) {ε : ℝ}
    (hLP : LargePrimeSmoothWindowLower η c p ε) :
    WindowSmoothLower η C p ε := by
  have hp2 : ∀ᶠ n in atTop, (2 : ℝ) ≤ p n := by
    filter_upwards [h.eventually_sixteen] with n hn
    linarith
  filter_upwards [hLP, hp2] with n hn hp
  have hp0 : (0 : ℝ) < p n := by linarith
  have hX0 : (0 : ℝ) ≤
      p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n) :=
    mul_nonneg (Real.rpow_nonneg hp0.le _) (dickmanRho_nonneg _)
  have hcX : C * (p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n)) ≤
      c * (p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n)) :=
    mul_le_mul_of_nonneg_right hcC hX0
  have key : c * p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n) ≤
      (((centralSmoothOrders p (paperT p) (paperError ε) n).filter
        (fun m : ℕ => p n ^ (2 : ℕ) - η * p n ^ ((3 : ℝ) / 2) < (m : ℝ))).card : ℝ) := by
    refine hn.trans ?_
    exact_mod_cast Finset.card_le_card
      (largePrimeSmoothWindow_subset_windowSmooth
        (p := p) (ε := ε) (n := n) (p n ^ (2 : ℕ) - η * p n ^ ((3 : ℝ) / 2)))
  have hgoal : C * p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n) ≤
      (((centralSmoothOrders p (paperT p) (paperError ε) n).filter
        (fun m : ℕ => p n ^ (2 : ℕ) - η * p n ^ ((3 : ℝ) / 2) < (m : ℝ))).card : ℝ) := by
    calc
      C * p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n)
          = C * (p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n)) := by ring
      _ ≤ c * (p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n)) := hcX
      _ = c * p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n) := by ring
      _ ≤ _ := key
  simpa [WindowSmoothLower] using hgoal

/-- **The positive-proportion sub-interval Buchstab target from the fundamental
lemma and the windowed square-root upper bound.**  The upper bound is the
imported `WindowSqrtSmoothUpper`; the lower bound is supplied by the short-
interval fundamental lemma. -/
theorem buchstabLargePrimeSubIntervalLower_of_shortIntervalSmoothLower
    {η δ D c : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2)
    (hCD : c + D ≤ (1 - δ) * η) {p : ℕ → ℝ}
    (h : PaperDensityGrowth p) {ε : ℝ}
    (hSI : ShortIntervalSmoothLower η δ p ε)
    (hup : WindowSqrtSmoothUpper η D p ε) :
    BuchstabLargePrimeSubIntervalLower η c p ε :=
  buchstabLargePrimeSubIntervalLower_of_window hη0 hCD h
    (windowSmoothLower_of_shortIntervalSmoothLower hη0 hη h hSI) hup

/-- **The large-prime smooth window lower bound** — the purely smooth-number
form of the sub-interval Buchstab target — from the fundamental lemma. -/
theorem largePrimeSmoothWindowLower_of_shortIntervalSmoothLower
    {η δ D c : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2)
    (hCD : c + D ≤ (1 - δ) * η) {p : ℕ → ℝ}
    (h : PaperDensityGrowth p) {ε : ℝ}
    (hSI : ShortIntervalSmoothLower η δ p ε)
    (hup : WindowSqrtSmoothUpper η D p ε) :
    LargePrimeSmoothWindowLower η c p ε :=
  (buchstabLargePrimeSubIntervalLower_iff_largePrimeSmoothWindowLower h).mp
    (buchstabLargePrimeSubIntervalLower_of_shortIntervalSmoothLower
      hη0 hη hCD h hSI hup)

/-- **The full large-prime short-interval Buchstab target from the fundamental
lemma.** -/
theorem buchstabLargePrimeShortIntervalLower_of_shortIntervalSmoothLower
    {η δ D c : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 2)
    (hCD : c + D ≤ (1 - δ) * η) {p : ℕ → ℝ}
    (h : PaperDensityGrowth p) {ε : ℝ}
    (hSI : ShortIntervalSmoothLower η δ p ε)
    (hup : WindowSqrtSmoothUpper η D p ε) :
    BuchstabLargePrimeShortIntervalLower c p ε :=
  buchstabLargePrimeShortIntervalLower_of_subInterval hη0
    (buchstabLargePrimeSubIntervalLower_of_shortIntervalSmoothLower
      hη0 hη hCD h hSI hup)

/-- **Window equidistribution from the fundamental lemma and a sharp global
upper bound.**  This is the exact missing-equidistribution reduction of
`RandomizedL30WindowDyadic`, with the window lower bound furnished by the
short-interval fundamental lemma. -/
theorem windowEquidistribution_of_shortIntervalSmoothLower
    {η δ θ U : ℝ} (hη0 : 0 < η) (hθ : 0 ≤ θ)
    (hθU : θ * U ≤ (1 - δ) * η)
    (hη : η ≤ 1 / 2) {p : ℕ → ℝ} (h : PaperDensityGrowth p) {ε : ℝ}
    (hSI : ShortIntervalSmoothLower η δ p ε)
    (hup : GlobalSmoothUpperSharp U p ε) :
    WindowEquidistribution η θ p ε :=
  windowEquidistribution_of_windowSmoothLower hθ hθU hη h
    (windowSmoothLower_of_shortIntervalSmoothLower hη0 hη h hSI) hup

/-! ## 5b. Relation to `WindowFrequencyClose`

`WindowFrequencyClose η θ δ` of `RandomizedL30WindowVariance` is the two-sided
count-level statement

```
|#(W ∩ S) - (θ/√p) #S| ≤ (δ/√p) #S,
```

whose *lower* half is precisely `WindowSmoothLower`.  The reduction above
supplies that lower half (with `θ = (1-δ)η` after composing with a sharp global
upper bound).  The upper half would require a matching short-interval smooth
*upper* bound in the same window, which is the other Buchstab residual
`WindowSqrtSmoothUpper`; it is not assumed here.  Hence this file proves the
`WindowSmoothLower` and `LargePrimeSmoothWindowLower` forms of the target, and
the frequency-close form follows from the same ingredients together with the
upper half.

-/

/-! ## 6. Why the classical sieve does not supply the lower bound -/

/-- `m` is `y`-rough: it has no prime factor at most `y`.  This is the set
counted by a sieve (Legendre's formula / the fundamental lemma). -/
def IsRoughUpTo (y : ℝ) (m : ℕ) : Prop :=
  ∀ q ∈ m.primeFactors, y < (q : ℝ)

/-- A `y`-rough integer larger than `1` is never `y`-smooth.  Thus the two
sieve-relevant sets are essentially complementary. -/
theorem not_isSmoothUpTo_of_isRoughUpTo {y : ℝ} {m : ℕ} (hm : 1 < m)
    (hr : IsRoughUpTo y m) : ¬ IsSmoothUpTo y m := by
  intro hs
  have hq : m.minFac ∈ m.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m, by omega⟩
  have hsmall := hs _ hq
  have hlarge := hr _ hq
  linarith

/-- A concrete `y`-rough integer which is not `y`-smooth: the prime `3` is
`2`-rough but not `2`-smooth.  This shows that a rough-count lower bound and a
smooth-count lower bound are not interchangeable in general. -/
theorem exists_isRoughUpTo_not_isSmoothUpTo :
    ∃ m : ℕ, 1 < m ∧ IsRoughUpTo 2 m ∧ ¬ IsSmoothUpTo 2 m := by
  refine ⟨3, by norm_num, ?_, ?_⟩
  · intro q hq
    obtain ⟨hqprime, hqdvd, _⟩ := Nat.mem_primeFactors.mp hq
    have hqeq : q = 3 := by
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hqdvd with h | h
      · exact absurd h hqprime.ne_one
      · exact h
    rw [hqeq]
    norm_num
  · intro hs
    have hq : 3 ∈ (3 : ℕ).primeFactors :=
      Nat.Prime.mem_primeFactors_self (by norm_num)
    have hle := hs 3 hq
    norm_num at hle

/-- **Smooth and rough counts are almost complementary.**  In any interval the
number of `y`-smooth integers plus the number of `y`-rough integers is at most
the interval length plus one (only `1` is both).  A lower bound for the rough
count therefore carries no information about the smooth count: the rough set
may exhaust the interval. -/
theorem smoothCount_add_roughCount_le (y : ℝ) (a b : ℕ) :
    ((Finset.Ioc a b).filter (IsSmoothUpTo y)).card +
        ((Finset.Ioc a b).filter (IsRoughUpTo y)).card ≤
      (Finset.Ioc a b).card + 1 := by
  classical
  have hsub : (Finset.Ioc a b).filter (IsSmoothUpTo y) ∩
      (Finset.Ioc a b).filter (IsRoughUpTo y) ⊆ {1} := by
    intro m hm
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hm
    obtain ⟨⟨hmS, hsm⟩, _, hr⟩ := hm
    have hm1 : 1 ≤ m := by
      have := (Finset.mem_Ioc.mp hmS).1
      omega
    rw [Finset.mem_singleton]
    by_contra hne
    exact not_isSmoothUpTo_of_isRoughUpTo (by omega) hr hsm
  have hcard : ((Finset.Ioc a b).filter (IsSmoothUpTo y) ∩
      (Finset.Ioc a b).filter (IsRoughUpTo y)).card ≤ 1 := by
    have hle := Finset.card_le_card hsub
    simpa using hle
  have hunion : ((Finset.Ioc a b).filter (IsSmoothUpTo y) ∪
      (Finset.Ioc a b).filter (IsRoughUpTo y)).card ≤ (Finset.Ioc a b).card :=
    Finset.card_le_card (Finset.union_subset
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hsplit := Finset.card_union_add_card_inter
    ((Finset.Ioc a b).filter (IsSmoothUpTo y))
    ((Finset.Ioc a b).filter (IsRoughUpTo y))
  omega

/-! ## 7. Reading the existing sieve modules

The tree contains a substantial `NearSmoothUpper` / `JointSmoothBulk` /
`SmoothFamilies` sieve apparatus, but it is not a lower-bound fundamental lemma
on the interval `(p² - η p^{3/2}, p²]`.

* `Cogentic.Window.greedy_class_gaussian` and
  `Cogentic.Construction.PrescribedRows.conditional_smooth_upper` are *upper*
  bounds for the probability that a **random coefficient field** is smooth at one
  or two marks.  Their inputs are `PrescribedRows`, `sieveBand`,
  `eulerMass` and Gaussian tails; their conclusions bound a normalized
  probability by `(S/(2 q B))^{α-1} eulerMass J α + Gaussian tail`.
* `many_events_in_box` / `many_smooth_at_marks` / `many_smooth_in_grid_cell`
  are averaging statements: from one-mark lower bounds they extract a *single*
  coefficient tuple that is smooth on a positive fraction of a prescribed finite
  set of marks.  They say nothing about the deterministic count
  `#(globalSmoothOrders ∩ window)`; the "marks" there are indices of a
  randomized construction, not the integers `m` of the Hasse window.
* `smoothCount_rankin_upper` and `smoothReciprocal_rankin_upper` are the only
  deterministic smooth-number *sieve* estimates in the tree.  They are upper
  bounds of Rankin/Euler-product type, and `RandomizedL30BuchstabProof`
  (`eventually_target_le_rankin_smallBound`) shows that the resulting bound is
  eventually *larger* than the target scale, so it cannot certify positivity.
* `joint_bulk_nominal` is an asymptotic evaluation of the random-field second
  moment; `RandomizedL30WindowVariance` explains why a per-element second moment
  of the window indicator is vacuous below density `1/2`.

Consequently no existing module supplies `ShortIntervalSmoothLower`, and the
reduction above is the exact route from that estimate to the Buchstab targets.
This matches the obstruction recorded in `RandomizedL30WindowDyadic`: the
available *global* lower bound is a cardinality statement and does not localise
into a relative-width-`η/√p` sub-interval of the top dyadic block.

## 8. The missing estimate is not vacuous -/

/-- **The short-interval fundamental lemma holds at the small witness.**  At
`p = 9`, `y = 81`, `η = 1/2`, `δ = 1/27`, the only admissible interval is
`(67.5, 81]`, which contains the fourteen integers `68, …, 81`; all of them are
`81`-smooth, and `(1 - 1/27) · (81 - 67.5) = 13 ≤ 14`.  Hence the hypothesis of
the reduction is satisfiable, so the reduction is not vacuous. -/
theorem shortIntervalSmoothLower_smallWitness :
    ShortIntervalSmoothLower (1 / 2) (1 / 27) smallWitnessP smallWitnessEps := by
  refine Filter.Eventually.of_forall (fun n => ?_)
  intro a b hlo hlt hb hlen
  have hP2 : smallWitnessP n ^ 2 = 81 := by norm_num [smallWitnessP]
  have hT : smallWitnessP n ^ ((3 : ℝ) / 2) = 27 := smallWitness_rpow n
  have hρ : dickmanRho (paperDensityU smallWitnessP smallWitnessEps n) = 1 := by
    rw [smallWitness_paperDensityU, dickmanRho_one]
  have hcut : smoothCutoff (paperT smallWitnessP) (paperError smallWitnessEps) n = 81 :=
    smallWitness_cutoff n
  have hlo' : (67.5 : ℝ) ≤ a := by
    have h := hlo
    rw [hP2, hT] at h
    norm_num at h ⊢
    linarith
  have hb' : b ≤ 81 := by
    have h := hb
    rw [hP2] at h
    exact h
  have hlen' : (13.5 : ℝ) ≤ b - a := by
    have h := hlen
    rw [hT] at h
    norm_num at h ⊢
    linarith
  have ha : a = 67.5 := by linarith
  have hb_eq : b = 81 := by linarith
  rw [ha, hb_eq, hρ, hcut]
  have hcard : ((Finset.Ioc ⌊(67.5 : ℝ)⌋₊ ⌊(81 : ℝ)⌋₊).filter
      (IsSmoothUpTo (81 : ℝ))).card = 14 := by
    have hfloor1 : ⌊(67.5 : ℝ)⌋₊ = 67 := by norm_num
    have hfloor2 : ⌊(81 : ℝ)⌋₊ = 81 := by norm_num
    rw [hfloor1, hfloor2]
    have htrue : (Finset.Ioc 67 81).filter (IsSmoothUpTo (81 : ℝ)) = Finset.Ioc 67 81 := by
      apply Finset.filter_true_of_mem
      intro m hm
      rw [Finset.mem_Ioc] at hm
      intro q hq
      have hqle : q ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
      exact_mod_cast (hqle.trans hm.2)
    rw [htrue]
    decide
  rw [hcard]
  norm_num

/-! ## Axiom audit -/

#print axioms mem_topWindowIntegers
#print axioms topWindowIntegers_subset_Ioc_half
#print axioms centralWindowSmooth_eq_topWindow_filter
#print axioms centralWindowSmooth_card_eq_topWindow_filter
#print axioms centralWindowSmooth_card_eq_large_add_small
#print axioms topWindowSmooth_card_le_topWindowIntegers_card
#print axioms largePrimeSmoothWindow_subset_windowSmooth
#print axioms windowSmoothLower_of_largePrimeSmoothWindowLower
#print axioms windowSmoothLower_of_shortIntervalSmoothLower
#print axioms buchstabLargePrimeSubIntervalLower_of_shortIntervalSmoothLower
#print axioms largePrimeSmoothWindowLower_of_shortIntervalSmoothLower
#print axioms buchstabLargePrimeShortIntervalLower_of_shortIntervalSmoothLower
#print axioms windowEquidistribution_of_shortIntervalSmoothLower
#print axioms shortIntervalSmoothLower_smallWitness
#print axioms not_isSmoothUpTo_of_isRoughUpTo
#print axioms exists_isRoughUpTo_not_isSmoothUpTo
#print axioms smoothCount_add_roughCount_le

end

end Cogentic.RandomizedL30WindowSieve
