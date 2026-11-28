import Cogentic.RandomizedL30BuchstabSubInterval

set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

/-!
# L30: the dyadic decomposition of the global smooth count and the top-window
obstruction

`Cogentic.RandomizedL30BuchstabSubInterval` isolated the two window inputs

```
WindowSmoothLower       η C p ε
WindowSqrtSmoothUpper   η D p ε
```

and proved that they imply the large-prime Buchstab target
(`buchstabLargePrimeSubIntervalLower_of_window`).  The present file asks whether
`WindowSmoothLower` can be obtained from the *global* smooth-number lower bound

```
(1/8) p² exp (-(1+ε) t_p) ≤ globalOddSmoothCount p t_p ε
```

of `Cogentic.RandomizedL30SmoothDensity` by a dyadic decomposition of
`[1, p²]`, a monotonicity/summation argument, or a combinatorial injection.

## Answer: no, and this file makes the gap exact

The file proves the following.

* **The exact dyadic decomposition** (`card_eq_sum_dyadicBlock_add_remainder`):
  for every `S ⊆ {1,…,B}` and every `K`, `S` is the disjoint union of the
  dyadic blocks `(B / 2^{k+1}, B / 2^k]`, `k < K`, and a remainder below
  `B / 2^K`.

* **The dyadic pigeonhole** (`exists_dyadicBlock_card_ge`): some dyadic block
  carries at least `(|S| - remainder) / K` elements.  Instantiating with the
  global smooth set and the global lower bound
  (`exists_dyadicBlock_dense_of_globalLower`) shows exactly what summation
  gives: *some* block is dense, with no control over which one.

* **Why this does not reach the top window.**  The top window
  `(p² - η p^{3/2}, p²]` is a sub-interval of the top dyadic block
  `(p²/2, p²]` of relative width `≈ η / √p`
  (`topWindow_smooth_subset_dyadicBlock_zero`), so even a top-block bound has
  to be refined by a factor `1/√p` inside the block.  A bare cardinality lower
  bound cannot do this: `globalLower_cardinality_does_not_localise` exhibits a
  set of size `≈ B/2` — much larger than the global lower bound — with **no**
  elements above `p²/2`.  Thus any proof of `WindowSmoothLower` must use the
  arithmetic of smooth numbers, not only the global count.

* **The combinatorial-injection obstruction**
  (`relativeWidth_le_of_scaling_into_window`,
  `no_interval_scaling_into_topWindow`): multiplication by a fixed smooth number
  preserves relative width, so a source interval which is scaled into the top
  window must already have relative width `≤ h/(X-h) ≈ η/√p`.  A dyadic block
  of non-constant size has relative width bounded below by a positive constant
  (indeed its relative width tends to `1/2` as the block grows), hence cannot be
  scaled into the window once `h/(X-h)` is below that constant.  This rules out
  the natural scaling injection from a dyadic block.

* **The exact missing estimate and the reduction.**  The residual is isolated as
  `WindowEquidistribution η θ p ε`: the top window contains a `θ / √p`
  fraction of the global smooth count.  Together with a *sharp* global lower
  bound `GlobalSmoothLowerSharp B p ε` (the `p² ρ(u)` normalisation, which is
  stronger than the available `p² exp (-(1+ε) t)` bound by the subpolynomial
  factor `exp ((1+ε)t - u log u)`), it implies
  `WindowSmoothLower η (θ * B) p ε`
  (`windowSmoothLower_of_sharpGlobal_of_equidistribution`), hence — by the
  imported transfer — the large-prime Buchstab target.  Conversely
  (`windowEquidistribution_of_windowSmoothLower`), the window lower bound plus a
  sharp global *upper* bound `U p² ρ` gives back the equidistribution estimate,
  so the two are equivalent up to constants once the global Dickman
  normalisation is two-sided.

The sharp global lower bound is *not* proved here; the file records that the
available global bound is too weak to reach the Dickman normalisation, and that
the Rankin upper bound is too lossy to control the complementary tail
(`eventually_target_le_rankin_smallBound` of
`Cogentic.RandomizedL30BuchstabProof`).

No `sorry`, `admit`, `axiom` or `native_decide` is used, no target is assumed,
and no count or mass is set to zero.
-/

namespace Cogentic.RandomizedL30WindowDyadic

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
open Cogentic.Randomized

noncomputable section

/-! ## 1. The dyadic blocks -/

/-- The `k`-th dyadic block `(B / 2^{k+1}, B / 2^k]` of `{1, …, B}`. -/
def dyadicBlock (B k : ℕ) : Finset ℕ :=
  Finset.Ioc (B / 2 ^ (k + 1)) (B / 2 ^ k)

theorem mem_dyadicBlock {B k m : ℕ} :
    m ∈ dyadicBlock B k ↔ B / 2 ^ (k + 1) < m ∧ m ≤ B / 2 ^ k :=
  Finset.mem_Ioc

theorem dyadicBlock_subset_Icc {B k : ℕ} : dyadicBlock B k ⊆ Finset.Icc 1 B := by
  intro m hm
  rw [mem_dyadicBlock] at hm
  rw [Finset.mem_Icc]
  exact ⟨by simpa using Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hm.1),
    hm.2.trans (Nat.div_le_self _ _)⟩

theorem dyadicBlock_disjoint {B k l : ℕ} (hkl : k < l) :
    Disjoint (dyadicBlock B k) (dyadicBlock B l) := by
  rw [Finset.disjoint_left]
  intro m hmk hml
  rw [mem_dyadicBlock] at hmk hml
  have hp : 2 ^ (k + 1) ≤ 2 ^ l :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle : B / 2 ^ l ≤ B / 2 ^ (k + 1) :=
    Nat.div_le_div_left hp (by positivity : 0 < 2 ^ (k + 1))
  omega

/-- The dyadic blocks of levels `< K` fill `(B / 2^K, B]` exactly. -/
theorem biUnion_range_dyadicBlock (B K : ℕ) :
    (Finset.range K).biUnion (dyadicBlock B) = Finset.Ioc (B / 2 ^ K) B := by
  induction K with
  | zero =>
      simp
  | succ K ih =>
      rw [Finset.range_add_one, Finset.biUnion_insert, ih]
      have h1 : B / 2 ^ (K + 1) ≤ B / 2 ^ K :=
        Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega))
          (by positivity : 0 < 2 ^ K)
      have h2 : B / 2 ^ K ≤ B := Nat.div_le_self _ _
      rw [dyadicBlock]
      exact Finset.Ioc_union_Ioc_eq_Ioc h1 h2

/-! ## 2. The exact dyadic card decomposition -/

/-- **Exact dyadic decomposition.**  For `S ⊆ {1,…,B}`, the cardinality of `S`
is the sum of the cardinalities in the dyadic blocks of levels `< K` plus the
cardinality of the remainder below `B / 2^K`. -/
theorem card_eq_sum_dyadicBlock_add_remainder {S : Finset ℕ} {B K : ℕ}
    (hS : S ⊆ Finset.Icc 1 B) :
    S.card = (∑ k ∈ Finset.range K,
        (S.filter (fun m : ℕ => m ∈ dyadicBlock B k)).card)
      + (S.filter (fun m : ℕ => m ≤ B / 2 ^ K)).card := by
  induction K with
  | zero =>
      have hfilter : S.filter (fun m : ℕ => m ≤ B / 2 ^ 0) = S := by
        apply Finset.filter_true_of_mem
        intro m hm
        simpa using (Finset.mem_Icc.mp (hS hm)).2
      rw [hfilter]
      simp
  | succ K ih =>
      have hsplit : S.filter (fun m : ℕ => m ≤ B / 2 ^ K) =
          S.filter (fun m : ℕ => m ∈ dyadicBlock B K) ∪
            S.filter (fun m : ℕ => m ≤ B / 2 ^ (K + 1)) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_union, mem_dyadicBlock]
        constructor
        · rintro ⟨hmS, hmle⟩
          by_cases h : B / 2 ^ (K + 1) < m
          · exact Or.inl ⟨hmS, h, hmle⟩
          · exact Or.inr ⟨hmS, by omega⟩
        · rintro (⟨hmS, hgt, hmle⟩ | ⟨hmS, hle⟩)
          · exact ⟨hmS, hmle⟩
          · refine ⟨hmS, hle.trans ?_⟩
            exact Nat.div_le_div_left
              (Nat.pow_le_pow_right (by norm_num) (by omega))
              (by positivity : 0 < 2 ^ K)
      have hdisj : Disjoint (S.filter (fun m : ℕ => m ∈ dyadicBlock B K))
          (S.filter (fun m : ℕ => m ≤ B / 2 ^ (K + 1))) := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [Finset.mem_filter, mem_dyadicBlock] at hm1 hm2
        omega
      have hcard : (S.filter (fun m : ℕ => m ≤ B / 2 ^ K)).card =
          (S.filter (fun m : ℕ => m ∈ dyadicBlock B K)).card
            + (S.filter (fun m : ℕ => m ≤ B / 2 ^ (K + 1))).card := by
        rw [hsplit, Finset.card_union_of_disjoint hdisj]
      rw [ih, hcard, Finset.sum_range_succ]
      ring

/-- **Finite pigeonhole for an eventual sum lower bound.**  If `T` is at most the
sum of `K ≥ 1` nonnegative pieces, some piece is at least `T / K`. -/
theorem exists_card_ge_of_sum_le {K : ℕ} (hK : 0 < K) {T : ℝ} {f : ℕ → ℝ}
    (hsum : T ≤ ∑ k ∈ Finset.range K, f k) :
    ∃ k ∈ Finset.range K, T / (K : ℝ) ≤ f k := by
  by_contra h
  push Not at h
  have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hK)
  have hlt : ∑ k ∈ Finset.range K, f k < ∑ k ∈ Finset.range K, T / (K : ℝ) := by
    apply Finset.sum_lt_sum
    · intro k hk
      exact (h k hk).le
    · exact ⟨0, by simpa using hK, h 0 (by simpa using hK)⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  have hconst : (K : ℝ) * (T / (K : ℝ)) = T := by field_simp
  rw [hconst] at hlt
  linarith

/-- **Dyadic pigeonhole.**  Some dyadic block of level `< K` contains at least
`(|S| - remainder) / K` elements. -/
theorem exists_dyadicBlock_card_ge {S : Finset ℕ} {B K : ℕ} (hK : 0 < K)
    (hS : S ⊆ Finset.Icc 1 B) :
    ∃ k ∈ Finset.range K,
      ((S.card : ℝ) - ((S.filter (fun m : ℕ => m ≤ B / 2 ^ K)).card : ℝ)) /
          (K : ℝ)
        ≤ ((S.filter (fun m : ℕ => m ∈ dyadicBlock B k)).card : ℝ) := by
  have hdec := card_eq_sum_dyadicBlock_add_remainder (S := S) (B := B) (K := K) hS
  have hsum : ((S.card : ℝ) - ((S.filter (fun m : ℕ => m ≤ B / 2 ^ K)).card : ℝ))
      ≤ ∑ k ∈ Finset.range K,
          ((S.filter (fun m : ℕ => m ∈ dyadicBlock B k)).card : ℝ) := by
    have hcast := congrArg (fun x : ℕ => (x : ℝ)) hdec
    push_cast at hcast
    linarith
  exact exists_card_ge_of_sum_le hK hsum

/-! ## 3. The global smooth lower bound and what summation yields -/

/-- The available global lower bound in the `exp (-(1+ε)t)` normalisation.  It
is the global odd bound of `RandomizedL30SmoothDensity`, transported to the
all-smooth set. -/
def GlobalSmoothLower (B : ℝ) (p : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ᶠ n in atTop,
    B * p n ^ 2 * Real.exp (-(1 + ε) * paperT p n) ≤
      ((globalSmoothOrders p (paperT p) (paperError ε) n).card : ℝ)

/-- The global odd lower bound implies `GlobalSmoothLower`, since the odd
`y`-smooth orders are a subset of all `y`-smooth orders. -/
theorem globalSmoothLower_of_globalOddLower {B : ℝ} {p : ℕ → ℝ} {ε : ℝ}
    (h : ∀ᶠ n in atTop,
      B * p n ^ 2 * Real.exp (-(1 + ε) * paperT p n) ≤
        globalOddSmoothCount p (paperT p) (paperError ε) n) :
    GlobalSmoothLower B p ε := by
  filter_upwards [h] with n hn
  have hle : globalOddSmoothCount p (paperT p) (paperError ε) n ≤
      ((globalSmoothOrders p (paperT p) (paperError ε) n).card : ℝ) := by
    unfold globalOddSmoothCount
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  exact hn.trans hle

/-- `GlobalSmoothLower` is the available paper-regime global lower bound. -/
theorem globalSmoothLower_of_paper (line : DirichletLZerosOnLine)
    (p : ℕ → ℝ) (h : PaperDensityGrowth p) {ε : ℝ} (hε : 0 < ε) :
    GlobalSmoothLower (1 / 8) p ε :=
  globalSmoothLower_of_globalOddLower
    (eventually_globalOddSmoothCount_paperLower line p h hε)

/-- **Dyadic pigeonhole with a lower bound and an explicit remainder.**  If
`L ≤ |S|`, some dyadic block of level `< K` contains at least
`(L - B / 2^K) / K` elements. -/
theorem exists_dyadicBlock_card_ge_of_lower {S : Finset ℕ} {B K : ℕ}
    (hK : 0 < K) (hS : S ⊆ Finset.Icc 1 B) {L : ℝ} (hL : L ≤ (S.card : ℝ)) :
    ∃ k ∈ Finset.range K,
      (L - ((B / 2 ^ K : ℕ) : ℝ)) / (K : ℝ) ≤
        ((S.filter (fun m : ℕ => m ∈ dyadicBlock B k)).card : ℝ) := by
  obtain ⟨k, hk, hkge⟩ := exists_dyadicBlock_card_ge
    (S := S) (B := B) (K := K) hK hS
  refine ⟨k, hk, ?_⟩
  have hsub : S.filter (fun m : ℕ => m ≤ B / 2 ^ K) ⊆
      Finset.Icc 1 (B / 2 ^ K) := by
    intro m hm
    rw [Finset.mem_filter] at hm
    rw [Finset.mem_Icc]
    exact ⟨(Finset.mem_Icc.mp (hS hm.1)).1, hm.2⟩
  have hrem : ((S.filter (fun m : ℕ => m ≤ B / 2 ^ K)).card : ℝ) ≤
      ((B / 2 ^ K : ℕ) : ℝ) := by
    have hc := Finset.card_le_card hsub
    have hnat : (Finset.Icc 1 (B / 2 ^ K)).card = B / 2 ^ K := by
      rw [Nat.card_Icc]
      simp
    calc
      ((S.filter (fun m : ℕ => m ≤ B / 2 ^ K)).card : ℝ)
          ≤ ((Finset.Icc 1 (B / 2 ^ K)).card : ℝ) := by exact_mod_cast hc
      _ = ((B / 2 ^ K : ℕ) : ℝ) := by rw [hnat]
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hnum : L - ((B / 2 ^ K : ℕ) : ℝ) ≤
      (S.card : ℝ) - ((S.filter (fun m : ℕ => m ≤ B / 2 ^ K)).card : ℝ) := by
    linarith
  exact (div_le_div_of_nonneg_right hnum hKpos.le).trans hkge

/-- **What the dyadic decomposition actually gives.**  From the global lower
bound, some dyadic block of level `< K` contains at least
`(global lower bound - B / 2^K) / K` smooth orders.  Nothing here identifies the
block; in particular the top window is not forced. -/
theorem exists_dyadicBlock_dense_of_globalLower {B : ℝ} {p : ℕ → ℝ} {ε : ℝ}
    (hglob : GlobalSmoothLower B p ε) {K : ℕ} (hK : 0 < K) :
    ∀ᶠ n in atTop, ∃ k ∈ Finset.range K,
      (B * p n ^ 2 * Real.exp (-(1 + ε) * paperT p n)
          - ((⌊p n ^ 2⌋₊ / 2 ^ K : ℕ) : ℝ)) / (K : ℝ) ≤
        ((globalSmoothOrders p (paperT p) (paperError ε) n).filter
          (fun m : ℕ => m ∈ dyadicBlock ⌊p n ^ 2⌋₊ k)).card := by
  filter_upwards [hglob] with n hn
  have hS : globalSmoothOrders p (paperT p) (paperError ε) n ⊆
      Finset.Icc 1 ⌊p n ^ 2⌋₊ := by
    intro m hm
    exact (Finset.mem_filter.mp hm).1
  exact exists_dyadicBlock_card_ge_of_lower (S := globalSmoothOrders p
      (paperT p) (paperError ε) n) (B := ⌊p n ^ 2⌋₊) (K := K) hK hS hn

/-! ## 4. The top window, the exact equidistribution input, and its reduction -/

/-- The upper endpoint `p²` and the top-window threshold `p² - η p^{3/2}`. -/
def topWindowThreshold (p : ℕ → ℝ) (η : ℝ) (n : ℕ) : ℝ :=
  p n ^ 2 - η * p n ^ ((3 : ℝ) / 2)

/-- The central `y`-smooth orders lying in the top `η`-window. -/
noncomputable def centralWindowSmooth (η : ℝ) (p : ℕ → ℝ) (ε : ℝ)
    (n : ℕ) : Finset ℕ :=
  (centralSmoothOrders p (paperT p) (paperError ε) n).filter
    (fun m : ℕ => topWindowThreshold p η n < (m : ℝ))

/-- The global `y`-smooth orders lying in the top `η`-window. -/
noncomputable def globalWindowSmooth (η : ℝ) (p : ℕ → ℝ) (ε : ℝ)
    (n : ℕ) : Finset ℕ :=
  (globalSmoothOrders p (paperT p) (paperError ε) n).filter
    (fun m : ℕ => topWindowThreshold p η n < (m : ℝ))

/-- For `η ≤ 1/2` the top window lies inside the central interval, so the
central and global window sets coincide. -/
theorem centralWindowSmooth_eq_globalWindowSmooth {p : ℕ → ℝ} {ε η : ℝ}
    {n : ℕ} (hp : 2 ≤ p n) (hη : η ≤ 1 / 2) :
    centralWindowSmooth η p ε n = globalWindowSmooth η p ε n := by
  unfold centralWindowSmooth globalWindowSmooth
  apply Finset.Subset.antisymm
  · intro m hm
    rw [Finset.mem_filter] at hm ⊢
    refine ⟨?_, hm.2⟩
    simpa [globalSmoothOrders, IsSmoothUpTo] using
      (centralSmoothOrders_subset_global hp hm.1)
  · intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hmg, hmth⟩ := hm
    rw [globalSmoothOrders, Finset.mem_filter] at hmg
    obtain ⟨hmIcc, hmsmooth⟩ := hmg
    rw [Finset.mem_Icc] at hmIcc
    rw [Finset.mem_filter]
    refine ⟨?_, hmth⟩
    rw [centralSmoothOrders, Finset.mem_filter]
    refine ⟨?_, hmsmooth⟩
    rw [centralOrderInterval, Finset.mem_Icc]
    refine ⟨?_, hmIcc.2⟩
    have hp0 : (0 : ℝ) < p n := by linarith
    have hpow_nonneg : 0 ≤ p n ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hp0.le _
    have hLle : p n ^ 2 - p n ^ ((3 : ℝ) / 2) / 2 ≤
        topWindowThreshold p η n := by
      unfold topWindowThreshold
      have hmul : η * p n ^ ((3 : ℝ) / 2) ≤
          (1 / 2) * p n ^ ((3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hη hpow_nonneg
      linarith
    have hLm : p n ^ 2 - p n ^ ((3 : ℝ) / 2) / 2 ≤ (m : ℝ) :=
      hLle.trans (le_of_lt hmth)
    exact Nat.ceil_le.mpr hLm

/-- The top window is contained in the top dyadic block `(p²/2, p²]`. -/
theorem topWindow_smooth_subset_dyadicBlock_zero {p : ℕ → ℝ} {ε η : ℝ}
    {n : ℕ} (hp : 2 ≤ p n) (hη : η ≤ 1 / 2) :
    globalWindowSmooth η p ε n ⊆ dyadicBlock ⌊p n ^ 2⌋₊ 0 := by
  intro m hm
  rw [globalWindowSmooth, Finset.mem_filter] at hm
  obtain ⟨hmg, hmth⟩ := hm
  rw [globalSmoothOrders, Finset.mem_filter] at hmg
  obtain ⟨hmIcc, _⟩ := hmg
  rw [Finset.mem_Icc] at hmIcc
  rw [mem_dyadicBlock]
  constructor
  · have hp0 : (0 : ℝ) < p n := by linarith
    have hp1 : (1 : ℝ) ≤ p n := by linarith
    have hpow_le : p n ^ ((3 : ℝ) / 2) ≤ p n ^ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le hp1
        (by norm_num : ((3 : ℝ) / 2) ≤ (2 : ℝ))
      simpa [Real.rpow_natCast] using h
    have hth_ge : p n ^ 2 / 2 ≤ topWindowThreshold p η n := by
      unfold topWindowThreshold
      have hnonneg : 0 ≤ p n ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hp0.le _
      have hmul : η * p n ^ ((3 : ℝ) / 2) ≤
          (1 / 2) * p n ^ ((3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hη hnonneg
      linarith
    have hBhalf : ((⌊p n ^ 2⌋₊ / 2 : ℕ) : ℝ) ≤ p n ^ 2 / 2 := by
      have h := Nat.div_mul_le_self ⌊p n ^ 2⌋₊ 2
      have h' : ((⌊p n ^ 2⌋₊ / 2 : ℕ) : ℝ) * 2 ≤ (⌊p n ^ 2⌋₊ : ℝ) := by
        exact_mod_cast h
      have hB : (⌊p n ^ 2⌋₊ : ℝ) ≤ p n ^ 2 := Nat.floor_le (by positivity)
      nlinarith
    have hlt : ((⌊p n ^ 2⌋₊ / 2 : ℕ) : ℝ) < (m : ℝ) :=
      lt_of_le_of_lt hBhalf (lt_of_le_of_lt hth_ge hmth)
    have hnat : (⌊p n ^ 2⌋₊ / 2 : ℕ) < m := by exact_mod_cast hlt
    simpa using hnat
  · simpa using hmIcc.2

/-- **The exact missing estimate (top-window equidistribution).**  The top
`η`-window contains a `θ / √p` fraction of the global smooth count.  This is the
equidistribution statement that the global count alone does not supply. -/
def WindowEquidistribution (η θ : ℝ) (p : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ᶠ n in atTop,
    θ / Real.sqrt (p n) *
        ((globalSmoothOrders p (paperT p) (paperError ε) n).card : ℝ) ≤
      ((globalWindowSmooth η p ε n).card : ℝ)

/-- **The sharp global lower bound.**  The `y`-smooth count up to `p²` is at
least `B p² ρ(u)`.  This is the Dickman-normalised global lower bound; the
available bound `p² exp (-(1+ε)t)` is weaker by the factor
`exp ((1+ε)t - u log u)`. -/
def GlobalSmoothLowerSharp (B : ℝ) (p : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ᶠ n in atTop,
    B * p n ^ 2 * dickmanRho (paperDensityU p ε n) ≤
      ((globalSmoothOrders p (paperT p) (paperError ε) n).card : ℝ)

/-- **The sharp global upper bound.**  The `y`-smooth count up to `p²` is at
most `U p² ρ(u)`.  Together with `GlobalSmoothLowerSharp` it says that the global
Dickman normalisation is exact up to constants. -/
def GlobalSmoothUpperSharp (U : ℝ) (p : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ᶠ n in atTop,
    ((globalSmoothOrders p (paperT p) (paperError ε) n).card : ℝ) ≤
      U * p n ^ 2 * dickmanRho (paperDensityU p ε n)

/-- **Reduction of the window lower bound to the exact missing estimate.**
A sharp global lower bound with constant `B` and a top-window equidistribution
with constant `θ` give `WindowSmoothLower η (θ * B)`. -/
theorem windowSmoothLower_of_sharpGlobal_of_equidistribution {η θ B : ℝ}
    (hθ : 0 ≤ θ) (hη : η ≤ 1 / 2) {p : ℕ → ℝ} (h : PaperDensityGrowth p)
    {ε : ℝ} (hglob : GlobalSmoothLowerSharp B p ε)
    (hequi : WindowEquidistribution η θ p ε) :
    WindowSmoothLower η (θ * B) p ε := by
  have hp2 : ∀ᶠ n in atTop, (2 : ℝ) ≤ p n := by
    filter_upwards [h.eventually_sixteen] with n hn
    linarith
  filter_upwards [hglob, hequi, hp2] with n hg he hp
  have hp0 : (0 : ℝ) < p n := by linarith
  have hspos : 0 < Real.sqrt (p n) := Real.sqrt_pos.mpr hp0
  have hsq : Real.sqrt (p n) * Real.sqrt (p n) = p n := Real.mul_self_sqrt hp0.le
  have hpow : p n ^ ((3 : ℝ) / 2) = p n * Real.sqrt (p n) :=
    Cogentic.RandomizedL30CentralCount.rpow_three_halves_eq (p n) hp0
  have hcoef : 0 ≤ θ / Real.sqrt (p n) := div_nonneg hθ (Real.sqrt_nonneg _)
  have h1 : (θ / Real.sqrt (p n)) *
        (B * p n ^ 2 * dickmanRho (paperDensityU p ε n)) ≤
      ((globalWindowSmooth η p ε n).card : ℝ) :=
    (mul_le_mul_of_nonneg_left hg hcoef).trans he
  have hpdiv : p n ^ 2 / Real.sqrt (p n) = p n * Real.sqrt (p n) := by
    rw [div_eq_iff hspos.ne']
    nlinarith
  have h2 : (θ / Real.sqrt (p n)) *
        (B * p n ^ 2 * dickmanRho (paperDensityU p ε n)) =
      (θ * B) * p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n) := by
    calc
      (θ / Real.sqrt (p n)) * (B * p n ^ 2 * dickmanRho (paperDensityU p ε n))
          = (θ * B * dickmanRho (paperDensityU p ε n)) *
              (p n ^ 2 / Real.sqrt (p n)) := by ring
      _ = (θ * B * dickmanRho (paperDensityU p ε n)) *
              (p n * Real.sqrt (p n)) := by rw [hpdiv]
      _ = (θ * B) * p n ^ ((3 : ℝ) / 2) *
              dickmanRho (paperDensityU p ε n) := by
            rw [hpow]
            ring
  rw [h2] at h1
  have heq := centralWindowSmooth_eq_globalWindowSmooth
    (p := p) (ε := ε) (η := η) (n := n) hp hη
  rw [← heq] at h1
  change (θ * B) * p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n) ≤
    ((centralWindowSmooth η p ε n).card : ℝ)
  exact h1

/-- **The missing estimate is exact.**  Conversely, a window lower bound
`WindowSmoothLower η C` together with a sharp global upper bound `U p² ρ` gives
the equidistribution estimate with any `θ U ≤ C`.  Thus
`WindowEquidistribution` and `WindowSmoothLower` are equivalent up to constants
once the global Dickman normalisation is two-sided. -/
theorem windowEquidistribution_of_windowSmoothLower {η θ C U : ℝ}
    (hθ : 0 ≤ θ) (hθU : θ * U ≤ C) (hη : η ≤ 1 / 2)
    {p : ℕ → ℝ} (h : PaperDensityGrowth p) {ε : ℝ}
    (hlow : WindowSmoothLower η C p ε)
    (hup : GlobalSmoothUpperSharp U p ε) :
    WindowEquidistribution η θ p ε := by
  have hp2 : ∀ᶠ n in atTop, (2 : ℝ) ≤ p n := by
    filter_upwards [h.eventually_sixteen] with n hn
    linarith
  filter_upwards [hlow, hup, hp2] with n hl hu hp
  have hp0 : (0 : ℝ) < p n := by linarith
  have hspos : 0 < Real.sqrt (p n) := Real.sqrt_pos.mpr hp0
  have hcoef : 0 ≤ θ / Real.sqrt (p n) := div_nonneg hθ (Real.sqrt_nonneg _)
  have h1 : θ / Real.sqrt (p n) *
        ((globalSmoothOrders p (paperT p) (paperError ε) n).card : ℝ) ≤
      θ / Real.sqrt (p n) *
        (U * p n ^ 2 * dickmanRho (paperDensityU p ε n)) :=
    mul_le_mul_of_nonneg_left hu hcoef
  have hpdiv : p n ^ 2 / Real.sqrt (p n) = p n * Real.sqrt (p n) := by
    rw [div_eq_iff hspos.ne']
    nlinarith [Real.mul_self_sqrt hp0.le]
  have h2 : θ / Real.sqrt (p n) *
        (U * p n ^ 2 * dickmanRho (paperDensityU p ε n)) =
      (θ * U) * p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n) := by
    have hpow : p n ^ ((3 : ℝ) / 2) = p n * Real.sqrt (p n) :=
      Cogentic.RandomizedL30CentralCount.rpow_three_halves_eq (p n) hp0
    calc
      θ / Real.sqrt (p n) *
          (U * p n ^ 2 * dickmanRho (paperDensityU p ε n))
          = (θ * U * dickmanRho (paperDensityU p ε n)) *
              (p n ^ 2 / Real.sqrt (p n)) := by ring
      _ = (θ * U * dickmanRho (paperDensityU p ε n)) *
              (p n * Real.sqrt (p n)) := by rw [hpdiv]
      _ = (θ * U) * p n ^ ((3 : ℝ) / 2) *
              dickmanRho (paperDensityU p ε n) := by
            rw [hpow]
            ring
  have h3 : (θ * U) * p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n) ≤
      C * p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n) := by
    apply mul_le_mul_of_nonneg_right _ (dickmanRho_nonneg _)
    exact mul_le_mul_of_nonneg_right hθU (Real.rpow_nonneg hp0.le _)
  have h4 : C * p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n) ≤
      ((centralWindowSmooth η p ε n).card : ℝ) := by
    change C * p n ^ ((3 : ℝ) / 2) * dickmanRho (paperDensityU p ε n) ≤
      (((centralSmoothOrders p (paperT p) (paperError ε) n).filter
        (fun m : ℕ => p n ^ 2 - η * p n ^ ((3 : ℝ) / 2) < (m : ℝ))).card : ℝ)
    exact hl
  have heq := centralWindowSmooth_eq_globalWindowSmooth
    (p := p) (ε := ε) (η := η) (n := n) hp hη
  calc
    θ / Real.sqrt (p n) *
        ((globalSmoothOrders p (paperT p) (paperError ε) n).card : ℝ)
        ≤ θ / Real.sqrt (p n) *
            (U * p n ^ 2 * dickmanRho (paperDensityU p ε n)) := h1
    _ = (θ * U) * p n ^ ((3 : ℝ) / 2) *
            dickmanRho (paperDensityU p ε n) := h2
    _ ≤ C * p n ^ ((3 : ℝ) / 2) *
            dickmanRho (paperDensityU p ε n) := h3
    _ ≤ ((centralWindowSmooth η p ε n).card : ℝ) := h4
    _ = ((globalWindowSmooth η p ε n).card : ℝ) := by rw [heq]

/-- The full large-prime Buchstab target follows from the exact missing
estimate and the sharp global lower bound, through the imported window
transfer. -/
theorem buchstabLargePrimeShortIntervalLower_of_sharpGlobal_of_equidistribution
    {η θ B D c : ℝ} (hθ : 0 ≤ θ) (hη0 : 0 < η) (hη : η ≤ 1 / 2)
    (hCD : c + D ≤ θ * B) {p : ℕ → ℝ} (h : PaperDensityGrowth p) {ε : ℝ}
    (hglob : GlobalSmoothLowerSharp B p ε)
    (hequi : WindowEquidistribution η θ p ε)
    (hup : WindowSqrtSmoothUpper η D p ε) :
    BuchstabLargePrimeShortIntervalLower c p ε :=
  buchstabLargePrimeShortIntervalLower_of_window hη0 hCD h
    (windowSmoothLower_of_sharpGlobal_of_equidistribution hθ hη h hglob hequi)
    hup

/-! ## 5. The combinatorial-injection obstruction -/

/-- **Scaling preserves relative width.**  If `q > 0` and the interval `(a,b]`
is scaled into the window `(X - h, X]`, then its relative width is at most
`h / (X - h)`. -/
theorem relativeWidth_le_of_scaling_into_window {q X h a b : ℝ} (hq : 0 < q)
    (hh : 0 ≤ h) (hXh : 0 < X - h) (hab : a < b) (hb : q * b ≤ X)
    (ha : X - h < q * a) :
    (b - a) / b ≤ h / (X - h) := by
  have hapos : 0 < a := by
    have hpos : 0 < q * a := lt_of_lt_of_le hXh ha.le
    exact pos_of_mul_pos_right hpos hq.le
  have hbpos : 0 < b := lt_trans hapos hab
  have hqa_lt_qb : q * a < q * b := mul_lt_mul_of_pos_left hab hq
  have hqb_gt : X - h < q * b := lt_trans ha hqa_lt_qb
  have hdiff : b - a ≤ h / q := by
    rw [le_div_iff₀ hq]
    nlinarith
  have step1 : (b - a) / b ≤ (h / q) / b :=
    div_le_div_of_nonneg_right hdiff hbpos.le
  have step2 : (h / q) / b = h / (q * b) := by field_simp
  have step3 : h / (q * b) ≤ h / (X - h) :=
    div_le_div_of_nonneg_left hh hXh hqb_gt.le
  calc
    (b - a) / b ≤ (h / q) / b := step1
    _ = h / (q * b) := step2
    _ ≤ h / (X - h) := step3

/-- **No wide interval scales into the top window.**  A source interval of
relative width at least `1/3` cannot be carried into the top window by a fixed
multiplier once `h / (X - h) < 1/3`.  A dyadic block of non-constant size has
relative width bounded below by a positive constant (indeed its relative width
tends to `1/2` as the block grows), so once `h / (X - h)` drops below that
constant the same obstruction applies. -/
theorem no_interval_scaling_into_topWindow {q X h a b : ℝ} (hq : 0 < q)
    (hh : 0 ≤ h) (hXh : 0 < X - h) (hab : a < b) (hb : q * b ≤ X)
    (ha : X - h < q * a) (hrel : (1 : ℝ) / 3 ≤ (b - a) / b)
    (hsmall : h / (X - h) < (1 : ℝ) / 3) :
    False := by
  have hle := relativeWidth_le_of_scaling_into_window hq hh hXh hab hb ha
  linarith

/-! ## 6. A bare cardinality bound cannot be localised -/

/-- **Cardinality lower bounds do not localise.**  For every paper-scale `p`
there is a subset of `{1,…,⌊p²⌋}` of cardinality at least the global lower
bound `(1/8) p² exp (-(1+ε)t)` yet with **no** element above `p²/2`.  Hence the
global lower bound, viewed only as a cardinality statement, is compatible with
an empty top window; the smooth-number arithmetic is indispensable. -/
theorem globalLower_cardinality_does_not_localise {p : ℕ → ℝ}
    (h : PaperDensityGrowth p) {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ᶠ n in atTop,
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 ⌊p n ^ 2⌋₊ ∧
        ((1 / 8) * p n ^ 2 * Real.exp (-(1 + ε) * paperT p n) ≤
          (S.card : ℝ)) ∧
        (∀ m ∈ S, (m : ℝ) ≤ p n ^ 2 / 2) := by
  filter_upwards [h.eventually_sixteen] with n hp
  refine ⟨Finset.Icc 1 (⌊p n ^ 2⌋₊ / 2), ?_, ?_, ?_⟩
  · intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    exact ⟨hm.1, hm.2.trans (Nat.div_le_self _ _)⟩
  · have hcard : ((Finset.Icc 1 (⌊p n ^ 2⌋₊ / 2)).card : ℝ) =
        ((⌊p n ^ 2⌋₊ / 2 : ℕ) : ℝ) := by
      rw [Nat.card_Icc]
      simp
    rw [hcard]
    have hp2 : (2 : ℝ) ≤ p n := by linarith
    have hp0 : (0 : ℝ) < p n := by linarith
    have hp2sq : (4 : ℝ) ≤ p n ^ 2 := by
      have hmul : (2 : ℝ) * 2 ≤ p n * p n :=
        mul_le_mul hp2 hp2 (by norm_num) (by linarith)
      nlinarith
    have hBge : p n ^ 2 - 1 ≤ (⌊p n ^ 2⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (p n ^ 2)
      linarith
    have hdiv : (⌊p n ^ 2⌋₊ : ℝ) / 2 - 1 / 2 ≤
        ((⌊p n ^ 2⌋₊ / 2 : ℕ) : ℝ) := by
      have hbase := Nat.div_add_mod ⌊p n ^ 2⌋₊ 2
      have hcast : 2 * ((⌊p n ^ 2⌋₊ / 2 : ℕ) : ℝ) +
          ((⌊p n ^ 2⌋₊ % 2 : ℕ) : ℝ) = (⌊p n ^ 2⌋₊ : ℝ) := by
        have hcast' := congrArg (fun x : ℕ => (x : ℝ)) hbase
        push_cast at hcast'
        linarith
      have hmod : ((⌊p n ^ 2⌋₊ % 2 : ℕ) : ℝ) ≤ 1 := by
        have hlt := Nat.mod_lt ⌊p n ^ 2⌋₊ (by norm_num : 0 < 2)
        have hle : ⌊p n ^ 2⌋₊ % 2 ≤ 1 := by omega
        exact_mod_cast hle
      nlinarith
    have hexp_le : Real.exp (-(1 + ε) * paperT p n) ≤ 1 := by
      calc
        Real.exp (-(1 + ε) * paperT p n) ≤ Real.exp 0 := by
          apply Real.exp_le_exp.mpr
          have ht : 0 ≤ paperT p n := Real.sqrt_nonneg _
          have hone : (0 : ℝ) ≤ 1 + ε := by linarith
          nlinarith [mul_nonneg hone ht]
        _ = 1 := Real.exp_zero
    have hstep1 : (1 / 8) * p n ^ 2 * Real.exp (-(1 + ε) * paperT p n) ≤
        (1 / 8) * p n ^ 2 := by
      calc
        (1 / 8) * p n ^ 2 * Real.exp (-(1 + ε) * paperT p n)
            ≤ (1 / 8) * p n ^ 2 * 1 := by
              apply mul_le_mul_of_nonneg_left hexp_le
              positivity
        _ = (1 / 8) * p n ^ 2 := by ring
    have hstep2 : (1 / 8) * p n ^ 2 ≤ ((⌊p n ^ 2⌋₊ / 2 : ℕ) : ℝ) := by
      nlinarith [hBge, hdiv, hp2sq]
    exact hstep1.trans hstep2
  · intro m hm
    rw [Finset.mem_Icc] at hm
    have hmle : (m : ℝ) ≤ ((⌊p n ^ 2⌋₊ / 2 : ℕ) : ℝ) := by exact_mod_cast hm.2
    have hBdiv : ((⌊p n ^ 2⌋₊ / 2 : ℕ) : ℝ) ≤ p n ^ 2 / 2 := by
      have h := Nat.div_mul_le_self ⌊p n ^ 2⌋₊ 2
      have h' : ((⌊p n ^ 2⌋₊ / 2 : ℕ) : ℝ) * 2 ≤ (⌊p n ^ 2⌋₊ : ℝ) := by
        exact_mod_cast h
      have hB : (⌊p n ^ 2⌋₊ : ℝ) ≤ p n ^ 2 := Nat.floor_le (by positivity)
      nlinarith
    linarith

/-! ## 7. The available global bound is weaker than the sharp normalisation -/

/-- **The available global lower bound is not sharp.**  The factor
`exp (-(1+ε)t)` is at most `ρ(u)` by the paper-schedule inequality
`(1+ε) u log u ≤ t`, so `GlobalSmoothLower` gives only the discounted
normalisation.  In particular it cannot, on its own, feed the sharp reduction
above. -/
theorem exp_neg_mul_le_dickmanRho_of_paper {p : ℕ → ℝ} {ε : ℝ}
    (h : PaperDensityGrowth p) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      Real.exp (-(1 + ε) * paperT p n) ≤
        dickmanRho (paperDensityU p ε n) := by
  have hu : ∀ᶠ n in atTop, 1 < paperDensityU p ε n :=
    eventually_paperDensityU_gt_one_of_tendsto
      (tendsto_paperDensityU_of_growth h hε)
  filter_upwards [eventually_paperDensityU_mul_log_le_paperT h hε, hu] with n hn hu1
  have hone : (0 : ℝ) < 1 + ε := by positivity
  have hulog_nonneg : 0 ≤ paperDensityU p ε n * Real.log (paperDensityU p ε n) :=
    mul_nonneg (zero_lt_one.trans hu1).le (Real.log_pos hu1).le
  have ht_nonneg : 0 ≤ paperT p n := Real.sqrt_nonneg _
  unfold dickmanRho
  apply Real.exp_le_exp.mpr
  nlinarith [hn, hone, hulog_nonneg, ht_nonneg]

/-! ## Axiom audit -/

#print axioms mem_dyadicBlock
#print axioms dyadicBlock_subset_Icc
#print axioms dyadicBlock_disjoint
#print axioms biUnion_range_dyadicBlock
#print axioms card_eq_sum_dyadicBlock_add_remainder
#print axioms exists_card_ge_of_sum_le
#print axioms exists_dyadicBlock_card_ge
#print axioms globalSmoothLower_of_globalOddLower
#print axioms globalSmoothLower_of_paper
#print axioms exists_dyadicBlock_dense_of_globalLower
#print axioms centralWindowSmooth_eq_globalWindowSmooth
#print axioms topWindow_smooth_subset_dyadicBlock_zero
#print axioms windowSmoothLower_of_sharpGlobal_of_equidistribution
#print axioms windowEquidistribution_of_windowSmoothLower
#print axioms buchstabLargePrimeShortIntervalLower_of_sharpGlobal_of_equidistribution
#print axioms relativeWidth_le_of_scaling_into_window
#print axioms no_interval_scaling_into_topWindow
#print axioms globalLower_cardinality_does_not_localise
#print axioms exp_neg_mul_le_dickmanRho_of_paper

end

end Cogentic.RandomizedL30WindowDyadic
