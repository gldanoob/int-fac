import Mathlib
import GroundTheory.GlobalFields.TateThesis.PrimeSumBounded
import Cogentic.RandomizedL34ChebotarevTree
import Cogentic.RandomizedL34EffectiveChebotarev

namespace Cogentic.RandomizedL34ChebError

open scoped BigOperators
open Filter Real
open Cogentic.RandomizedL34ChebotarevTree
open Cogentic.RandomizedL34Analytic
open Cogentic.RandomizedL34EffectiveChebotarev
open Cogentic.RandomizedL34ChebotarevSides
open GroundTheory.Global

noncomputable section

/-
# L34: the tree's prime-sum bound is qualitative and cannot give the Chebotarev error

The pinned `tree` package proves
`GroundTheory.Global.HeckeCharacter.isBoundedUnder_norm_primeSum`
(`GroundTheory/GlobalFields/TateThesis/PrimeSumBounded.lean`): if the Hecke
`L`-function has a nonzero limit at `s = 1`, then the analytic prime sum
`χ.primeSum s = ∑_𝔭 χ.coeffTerm(s, 𝔭)` is bounded as `s → 1⁺`.  The conclusion
is an `IsBoundedUnder` statement: an *existential* bound, with no numerical
constant, no uniformity in the field, and no rate.  It says nothing about a
cumulative count at a finite cutoff.

The L34 residual (`Cogentic.RandomizedL34ChebotarevSides.ChebotarevResidualInput`)
is a pointwise bound on the *cumulative* count
`|count n - ½(Li x n - Li x^{β₀} n)| ≤ lagariasOdlyzkoError C cZ x degree n`.
Passing from the analytic sum at `s = 1` to such a cumulative bound is a
Tauberian/partial-summation step.  A Tauberian theorem of the required strength
needs an explicit zero-free region and a Perron/contour argument.  The tree
contains neither: its only analytic input is nonvanishing at `1`.

This file proves that the gap is real, not merely a missing convenience lemma.

* `PrimeSumBounded` restates the tree conclusion verbatim, and
  `primeSumBounded_iff_exists_bound` exposes that it is only an existential
  bound.  `primeSumBounded_not_imply_leadingError` records the immediate
  logical consequence: the tree hypothesis does not mention the cumulative
  count, so it cannot imply `LeadingErrorBound` for an arbitrary count.

* The toy construction `blockCount`/`toyPrimeSum`/`toyCumulative` is a
  Dirichlet series of exactly the tree's shape: at "norm" `2^k` there are
  `⌈D 2^k / (k+1)^A⌉` primes, all with coefficient `1`.  Its analytic sum is
  uniformly bounded for every `s ≥ 1` (`toyPrimeSum_bounded`), while
  `toyCumulative D A K`, the genuine count of toy primes of norm at most
  `2^{K+1}`, is at least `D 2^K / (K+1)^A` (`toyCumulative_lower`).

* `bounded_analytic_sum_no_polylog_error`: for every `A ≥ 2` and every
  `C > 0`, some such bounded series has cumulative count exceeding
  `C x / (log x)^A` at *every* cutoff `x = 2^{K+1}`.  Hence no error bound of
  the form `x / log^A x`, with any constant, follows from boundedness of the
  analytic sum.

* `bounded_analytic_sum_no_LO_error`: the same construction beats the
  Lagarias–Odlyzko envelope `C x exp(-c sqrt(log x / 2))` for every choice of
  the constants.  In particular, no `LeadingErrorBound (1/2) C cZ ...` follows
  from the qualitative analytic bound.

* `polylog_bound_not_imply_LO` and `polylog_bound_not_imply_leadingError`:
  even if one *postulated* an `x / (log x)^A` bound, it would not imply the L34
  residual: at suitable cutoffs the `x / (log x)^A` envelope is strictly larger
  than the Lagarias–Odlyzko one.

* `EffectiveCharacterSumBound` isolates the exact minimal effective input: a
  pointwise Lagarias–Odlyzko bound on the cumulative character partial sums.
  `leadingErrorBound_iff_characterSumBound` and
  `residual_iff_characterSumBound` prove that this input is *equivalent* to
  the L34 residual, not merely sufficient.  The missing analytic work is
  therefore exactly the production of this cumulative bound from an explicit
  zero-free region; the tree's `s = 1` nonvanishing is not enough.

The toy series is not claimed to be a Hecke `L`-function.  It is a member of
the class to which the tree's *stated* conclusion applies (a Dirichlet series
with coefficients of modulus at most one, bounded at `s = 1`).  The no-go
theorems therefore show that the Tauberian inference from that stated
conclusion is invalid in general; recovering the L34 count needs the additional
arithmetic of an effective zero-free region, not just boundedness at `1`.

No `sorry`, `admit`, `axiom`, or `native_decide` is used.  Nothing here asserts
the L34 error term; the no-go statements are unconditional theorems about the
class of Dirichlet series of the tree's shape.
-/

/-! ## 1. The tree's qualitative prime-sum bound -/

def PrimeSumBounded {K : Type*} [Field K] [NumberField K]
    (χ : GroundTheory.Global.HeckeCharacter K) : Prop :=
  IsBoundedUnder (· ≤ ·) (nhdsWithin (1 : ℝ) (Set.Ioi 1)) fun s => ‖χ.primeSum s‖

theorem primeSumBounded_of_LFunction_limit {K : Type*} [Field K] [NumberField K]
    (χ : GroundTheory.Global.HeckeCharacter K) {L₁ : ℂ} (hL₁ : L₁ ≠ 0)
    (hL : Tendsto (fun s : ℝ => χ.LFunction s) (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds L₁)) :
    PrimeSumBounded χ :=
  GroundTheory.Global.HeckeCharacter.isBoundedUnder_norm_primeSum χ hL₁ hL

theorem primeSumBounded_of_pow_eq_one {K : Type*} [Field K] [NumberField K]
    (χ : GroundTheory.Global.HeckeCharacter K) {n : ℕ} (hn : n ≠ 0)
    (hχn : χ ^ n = 1) (hχ : χ ≠ 1) : PrimeSumBounded χ :=
  GroundTheory.Global.HeckeCharacter.isBoundedUnder_norm_primeSum_of_pow_eq_one χ hn hχn hχ

theorem primeSumBounded_iff_exists_bound {K : Type*} [Field K] [NumberField K]
    (χ : GroundTheory.Global.HeckeCharacter K) :
    PrimeSumBounded χ ↔
      ∃ B : ℝ, ∀ᶠ s : ℝ in nhdsWithin (1 : ℝ) (Set.Ioi 1), ‖χ.primeSum s‖ ≤ B :=
  Iff.rfl

/-- **The tree hypothesis alone does not imply `LeadingErrorBound` for an
arbitrary count.**  The conclusion of `isBoundedUnder_norm_primeSum` does not
mention the cumulative count sequence, so the failing-count witness of
`exists_failing_leadingError` applies verbatim. -/
theorem primeSumBounded_not_imply_leadingError
    {K : Type*} [Field K] [NumberField K]
    (χ : GroundTheory.Global.HeckeCharacter K) (_hχ : PrimeSumBounded χ) :
    ¬ ∀ (C cZ : ℝ) (x degree count liX liBeta0 : ℕ → ℝ),
        LeadingErrorBound (1 / 2) C cZ x degree count liX liBeta0 := by
  intro h
  obtain ⟨C, cZ, x, degree, count, liX, liBeta0, -, -, hfail⟩ :=
    exists_failing_leadingError
  exact hfail (h C cZ x degree count liX liBeta0)

/-! ## 2. A toy prime set with bounded analytic sum but large cumulative count -/

def blockCount (D : ℝ) (A k : ℕ) : ℕ :=
  Nat.ceil (D * (2 : ℝ) ^ k / ((k : ℝ) + 1) ^ A)

theorem blockCount_lower (D : ℝ) (A k : ℕ) :
    D * (2 : ℝ) ^ k / ((k : ℝ) + 1) ^ A ≤ (blockCount D A k : ℝ) :=
  Nat.le_ceil _

theorem blockCount_upper {D : ℝ} (hD : 0 ≤ D) (A k : ℕ) :
    (blockCount D A k : ℝ) < D * (2 : ℝ) ^ k / ((k : ℝ) + 1) ^ A + 1 :=
  Nat.ceil_lt_add_one (by positivity)

theorem blockCount_nonneg (D : ℝ) (A k : ℕ) : (0 : ℝ) ≤ (blockCount D A k : ℝ) := by
  positivity

def toyPrimeSum (D : ℝ) (A : ℕ) (s : ℝ) : ℝ :=
  ∑' k : ℕ, (blockCount D A k : ℝ) * (((2 : ℝ) ^ k) ^ (-s))

def toyCount (D : ℝ) (A K : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (K + 1), blockCount D A k

theorem toyCount_cast_eq (D : ℝ) (A K : ℕ) :
    (toyCount D A K : ℝ) =
      ∑ k ∈ Finset.range (K + 1), (blockCount D A k : ℝ) := by
  unfold toyCount
  push_cast
  rfl

theorem toyCount_ge_block (D : ℝ) (A K : ℕ) :
    (blockCount D A K : ℝ) ≤ (toyCount D A K : ℝ) := by
  rw [toyCount_cast_eq]
  refine Finset.single_le_sum (fun k _ => blockCount_nonneg D A k) ?_
  simp

theorem toyCount_lower (D : ℝ) (A K : ℕ) :
    D * (2 : ℝ) ^ K / ((K : ℝ) + 1) ^ A ≤ (toyCount D A K : ℝ) :=
  (blockCount_lower D A K).trans (toyCount_ge_block D A K)

/-- The genuine cumulative count at `2^{K+1}`: all blocks of index `≤ K+1`
have norm `2^k ≤ 2^{K+1}`. -/
def toyCumulative (D : ℝ) (A K : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (K + 2), blockCount D A k

theorem toyCount_le_cumulative (D : ℝ) (A K : ℕ) :
    toyCount D A K ≤ toyCumulative D A K := by
  unfold toyCount toyCumulative
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  · intro x _ _
    exact Nat.zero_le _

theorem toyCumulative_lower (D : ℝ) (A K : ℕ) :
    D * (2 : ℝ) ^ K / ((K : ℝ) + 1) ^ A ≤ (toyCumulative D A K : ℝ) := by
  refine (toyCount_lower D A K).trans ?_
  exact_mod_cast toyCount_le_cumulative D A K

theorem inv_succ_pow_summable (A : ℕ) (hA : 2 ≤ A) :
    Summable fun k : ℕ => ((k : ℝ) + 1) ^ (-(A : ℝ)) := by
  have hbase : Summable fun k : ℕ => ((k : ℝ) + 1) ^ (-(2 : ℝ)) := by
    have h := (Real.summable_nat_rpow (p := -(2 : ℝ))).mpr (by norm_num)
    have hshift : Summable fun k : ℕ => ((k : ℝ) + 1) ^ (-(2 : ℝ)) := by
      have := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) 1).mpr h
      simpa using this
    exact hshift
  exact Summable.of_nonneg_of_le (fun k => by positivity) (fun k => by
    have hbase1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hexp : (-(A : ℝ)) ≤ (-(2 : ℝ)) := by
      have : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      linarith
    exact Real.rpow_le_rpow_of_exponent_le hbase1 hexp) hbase

theorem two_rpow_neg_summable :
    Summable fun k : ℕ => ((2 : ℝ) ^ k) ^ (-1 : ℝ) := by
  have h : Summable fun k : ℕ => ((1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine h.congr fun k => ?_
  rw [Real.rpow_neg_one, ← inv_pow]
  norm_num

theorem block_majorant_summable {D : ℝ} (hD : 0 ≤ D) (A : ℕ) (hA : 2 ≤ A) :
    Summable fun k : ℕ => (blockCount D A k : ℝ) * ((2 : ℝ) ^ k) ^ (-1 : ℝ) := by
  set f : ℕ → ℝ := fun k => D * ((k : ℝ) + 1) ^ (-(A : ℝ)) +
    ((2 : ℝ) ^ k) ^ (-1 : ℝ)
  have hf : Summable f :=
    ((inv_succ_pow_summable A hA).mul_left D).add two_rpow_neg_summable
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hf
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hupper := blockCount_upper hD A k
  have hdiv : (D * (2 : ℝ) ^ k / ((k : ℝ) + 1) ^ A) * ((2 : ℝ) ^ k) ^ (-1 : ℝ)
      = D * ((k : ℝ) + 1) ^ (-(A : ℝ)) := by
    calc (D * (2 : ℝ) ^ k / ((k : ℝ) + 1) ^ A) * ((2 : ℝ) ^ k) ^ (-1 : ℝ)
        = D * (((2 : ℝ) ^ k) * ((2 : ℝ) ^ k) ^ (-1 : ℝ)) /
            ((k : ℝ) + 1) ^ A := by ring
      _ = D * 1 / ((k : ℝ) + 1) ^ A := by
          rw [Real.rpow_neg_one, mul_inv_cancel₀ (ne_of_gt h2k)]
      _ = D * ((k : ℝ) + 1) ^ (-(A : ℝ)) := by
          rw [mul_one, div_eq_mul_inv, ← Real.rpow_natCast ((k : ℝ) + 1) A]
          rw [← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
  calc (blockCount D A k : ℝ) * ((2 : ℝ) ^ k) ^ (-1 : ℝ)
      ≤ (D * (2 : ℝ) ^ k / ((k : ℝ) + 1) ^ A + 1) *
          ((2 : ℝ) ^ k) ^ (-1 : ℝ) := by
        exact mul_le_mul_of_nonneg_right hupper.le (by positivity)
    _ = (D * (2 : ℝ) ^ k / ((k : ℝ) + 1) ^ A) * ((2 : ℝ) ^ k) ^ (-1 : ℝ)
          + ((2 : ℝ) ^ k) ^ (-1 : ℝ) := by ring
    _ = f k := by rw [hdiv]

theorem toyPrimeSum_summable {D : ℝ} (hD : 0 ≤ D) (A : ℕ) (hA : 2 ≤ A)
    {s : ℝ} (hs : 1 ≤ s) :
    Summable fun k : ℕ => (blockCount D A k : ℝ) * (((2 : ℝ) ^ k) ^ (-s)) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (block_majorant_summable hD A hA)
  have hbase : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hmono : ((2 : ℝ) ^ k) ^ (-s) ≤ ((2 : ℝ) ^ k) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  exact mul_le_mul_of_nonneg_left hmono (by positivity)

theorem toyPrimeSum_bounded {D : ℝ} (hD : 0 ≤ D) (A : ℕ) (hA : 2 ≤ A)
    {s : ℝ} (hs : 1 ≤ s) :
    toyPrimeSum D A s ≤ ∑' k : ℕ,
      (blockCount D A k : ℝ) * ((2 : ℝ) ^ k) ^ (-1 : ℝ) := by
  unfold toyPrimeSum
  exact Summable.tsum_le_tsum (fun k => by
    have hbase : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hmono : ((2 : ℝ) ^ k) ^ (-s) ≤ ((2 : ℝ) ^ k) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
    exact mul_le_mul_of_nonneg_left hmono (by positivity))
    (toyPrimeSum_summable hD A hA hs) (block_majorant_summable hD A hA)

theorem toyPrimeSum_nonneg (D : ℝ) (A : ℕ) (s : ℝ) :
    0 ≤ toyPrimeSum D A s := by
  unfold toyPrimeSum
  exact tsum_nonneg fun k => by positivity

/-! ## 3. The analytic sum-to-count gap -/

theorem eventually_gt_exp_sqrt
    (C c : ℝ) (hC : 0 < C) (hc : 0 < c) (A : ℕ) :
    ∀ᶠ u : ℝ in atTop, C * u ^ A < Real.exp (c * Real.sqrt u) := by
  have h1 : (fun v : ℝ => v ^ (2 * A)) =o[atTop] (fun v => Real.exp (c * v)) :=
    isLittleO_pow_exp_pos_mul_atTop (2 * A) hc
  have h3 : (fun u : ℝ => (Real.sqrt u) ^ (2 * A)) =o[atTop]
      (fun u => Real.exp (c * Real.sqrt u)) :=
    h1.comp_tendsto Real.tendsto_sqrt_atTop
  have h4 : (fun u : ℝ => u ^ A) =o[atTop] (fun u => Real.exp (c * Real.sqrt u)) := by
    refine h3.congr' ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      rw [show (Real.sqrt u) ^ (2 * A) = ((Real.sqrt u) ^ 2) ^ A by ring]
      rw [Real.sq_sqrt hu]
    · rfl
  have ht := h4.tendsto_div_nhds_zero
  have hev : ∀ᶠ u : ℝ in atTop, u ^ A / Real.exp (c * Real.sqrt u) < 1 / C :=
    ht.eventually_lt_const (by positivity)
  filter_upwards [hev] with u hu
  have hexp : 0 < Real.exp (c * Real.sqrt u) := Real.exp_pos _
  rw [div_lt_iff₀ hexp] at hu
  have hmul : C * u ^ A < C * ((1 / C) * Real.exp (c * Real.sqrt u)) :=
    mul_lt_mul_of_pos_left hu hC
  calc C * u ^ A < C * ((1 / C) * Real.exp (c * Real.sqrt u)) := hmul
    _ = Real.exp (c * Real.sqrt u) := by field_simp

theorem exists_nat_gt_exp_sqrt
    (C c : ℝ) (hC : 0 < C) (hc : 0 < c) (A : ℕ) :
    ∃ K : ℕ, C * ((K : ℝ) + 1) ^ A < Real.exp (c * Real.sqrt ((K : ℝ) + 1)) := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp (eventually_gt_exp_sqrt C c hC hc A)
  refine ⟨Nat.ceil U, ?_⟩
  have h1 : U ≤ (Nat.ceil U : ℝ) := Nat.le_ceil U
  exact hU _ (by linarith)

theorem exists_K_gt_lagarias
    (C0 cZ : ℝ) (hC0 : 0 < C0) (hcZ : 0 < cZ) :
    ∃ K : ℕ,
      C0 * (2:ℝ)^(K+1) *
        Real.exp (-(cZ * Real.sqrt (((K:ℝ)+1) * Real.log 2 / 2))) <
      ((2:ℝ)^K / ((K:ℝ)+1)^2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < cZ * Real.sqrt (Real.log 2 / 2) := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt_exp_sqrt (2 * C0) (cZ * Real.sqrt (Real.log 2 / 2))
    (by positivity) hc 2
  refine ⟨K, ?_⟩
  set u : ℝ := (K:ℝ) + 1 with hu
  have hu0 : 0 < u := by positivity
  have hsqrt : (cZ * Real.sqrt (Real.log 2 / 2)) * Real.sqrt u =
      cZ * Real.sqrt (u * Real.log 2 / 2) := by
    rw [mul_assoc, ← Real.sqrt_mul (by positivity : (0:ℝ) ≤ Real.log 2 / 2)]
    congr 2
    ring
  have hstep : C0 * (2:ℝ)^(K+1) *
      Real.exp (-(cZ * Real.sqrt (u * Real.log 2 / 2))) < (2:ℝ)^K / u^2 := by
    rw [hsqrt] at hK
    have hexp : 0 < Real.exp (cZ * Real.sqrt (u * Real.log 2 / 2)) := Real.exp_pos _
    rw [show (2:ℝ)^(K+1) = 2 * (2:ℝ)^K by rw [pow_succ]; ring]
    rw [Real.exp_neg]
    rw [show C0 * (2 * (2:ℝ)^K) * (Real.exp (cZ * Real.sqrt (u * Real.log 2 / 2)))⁻¹
        = (2 * C0 * u^2) * ((2:ℝ)^K / u^2) *
            (Real.exp (cZ * Real.sqrt (u * Real.log 2 / 2)))⁻¹ by
      field_simp [hu0.ne']]
    calc (2 * C0 * u ^ 2) * ((2:ℝ)^K / u^2) *
          (Real.exp (cZ * Real.sqrt (u * Real.log 2 / 2)))⁻¹
        < Real.exp (cZ * Real.sqrt (u * Real.log 2 / 2)) * ((2:ℝ)^K / u^2) *
            (Real.exp (cZ * Real.sqrt (u * Real.log 2 / 2)))⁻¹ := by
          gcongr
      _ = (2:ℝ)^K / u^2 := by field_simp [hexp.ne']
  simpa [hu] using hstep

/-! ## 4. The counterexample to `LeadingErrorBound` -/

def toyX (K : ℕ) : ℕ → ℝ := fun _ => (2 : ℝ) ^ (K + 1)
def toyDegree : ℕ → ℝ := fun _ => 1
def toyCountSeq (D : ℝ) (K : ℕ) : ℕ → ℝ := fun _ => (toyCumulative D 2 K : ℝ)
def toyZero : ℕ → ℝ := fun _ => 0

theorem toy_lagarias_eq (C0 cZ : ℝ) (K : ℕ) :
    lagariasOdlyzkoError C0 cZ (toyX K) toyDegree 0 =
      C0 * (2 : ℝ) ^ (K + 1) *
        Real.exp (-(cZ * Real.sqrt (((K : ℝ) + 1) * Real.log 2 / 2))) := by
  unfold lagariasOdlyzkoError toyX toyDegree
  simp only [Real.log_pow]
  norm_num

theorem toy_not_leadingErrorBound
    {D C0 cZ : ℝ} (hC0 : 0 < C0) (hcZ : 0 < cZ) (hD : 0 < D) :
    ∃ K : ℕ, ¬ LeadingErrorBound (1 / 2) C0 cZ (toyX K) toyDegree
      (toyCountSeq D K) toyZero toyZero := by
  obtain ⟨K, hK⟩ := exists_K_gt_lagarias (C0 / D) cZ (div_pos hC0 hD) hcZ
  refine ⟨K, ?_⟩
  intro h
  have h0 := h 0
  have hlo := toy_lagarias_eq C0 cZ K
  rw [hlo] at h0
  have hcount : |toyCountSeq D K 0 - (1 / 2) * (toyZero 0 - toyZero 0)| =
      (toyCumulative D 2 K : ℝ) := by
    simp only [toyCountSeq, toyZero, sub_self, mul_zero, sub_zero]
    exact abs_of_nonneg (by exact_mod_cast Nat.zero_le (toyCumulative D 2 K))
  rw [hcount] at h0
  have hlower : D * (2 : ℝ) ^ K / ((K : ℝ) + 1) ^ 2 ≤ (toyCumulative D 2 K : ℝ) :=
    toyCumulative_lower D 2 K
  have hDpos : 0 < D * (2 : ℝ) ^ K / ((K : ℝ) + 1) ^ 2 := by positivity
  -- hK has the constant 1; scale it by D > 0
  have hKD : C0 * (2 : ℝ) ^ (K + 1) *
      Real.exp (-(cZ * Real.sqrt (((K : ℝ) + 1) * Real.log 2 / 2))) <
      D * (2 : ℝ) ^ K / ((K : ℝ) + 1) ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left hK hD
    have hC0eq : D * (C0 / D) = C0 := by field_simp [hD.ne']
    calc C0 * (2 : ℝ) ^ (K + 1) *
          Real.exp (-(cZ * Real.sqrt (((K : ℝ) + 1) * Real.log 2 / 2)))
        = (D * (C0 / D)) * (2 : ℝ) ^ (K + 1) *
            Real.exp (-(cZ * Real.sqrt (((K : ℝ) + 1) * Real.log 2 / 2))) := by
          rw [hC0eq]
      _ = D * ((C0 / D) * (2 : ℝ) ^ (K + 1) *
            Real.exp (-(cZ * Real.sqrt (((K : ℝ) + 1) * Real.log 2 / 2)))) := by ring
      _ < D * ((2 : ℝ) ^ K / ((K : ℝ) + 1) ^ 2) := hmul
      _ = D * (2 : ℝ) ^ K / ((K : ℝ) + 1) ^ 2 := by ring
  nlinarith [h0, hlower, hKD]

/-! ## 4b. The minimal effective input -/

/-- **The minimal effective input.**  A pointwise Lagarias–Odlyzko bound on the
cumulative partial sums `S` of the Dirichlet coefficients.  This is exactly the
Tauberian/partial-summation output that the qualitative analytic bound does not
provide. -/
def EffectiveCharacterSumBound (C cZ : ℝ) (x degree S : ℕ → ℝ) : Prop :=
  ∀ n, |S n| ≤ lagariasOdlyzkoError C cZ x degree n

theorem leadingErrorBound_of_characterSumBound
    {C cZ : ℝ} {x degree count liX liBeta0 S : ℕ → ℝ}
    (hdecomp : ∀ n, count n - mainOf liX liBeta0 n = S n)
    (hS : EffectiveCharacterSumBound C cZ x degree S) :
    LeadingErrorBound (1 / 2) C cZ x degree count liX liBeta0 := by
  intro n
  have h := hS n
  have hd := hdecomp n
  unfold mainOf at hd
  rw [hd]
  exact h

theorem characterSumBound_of_leadingErrorBound
    {C cZ : ℝ} {x degree count liX liBeta0 : ℕ → ℝ}
    (h : LeadingErrorBound (1 / 2) C cZ x degree count liX liBeta0) :
    EffectiveCharacterSumBound C cZ x degree
      (fun n => count n - mainOf liX liBeta0 n) := by
  intro n
  have := h n
  unfold mainOf
  simpa using this

/-- The two forms are exactly equivalent: `LeadingErrorBound` is a bound on the
cumulative character partial sums, not on the analytic sum at `s = 1`. -/
theorem leadingErrorBound_iff_characterSumBound
    {C cZ : ℝ} {x degree count liX liBeta0 : ℕ → ℝ} :
    LeadingErrorBound (1 / 2) C cZ x degree count liX liBeta0 ↔
      EffectiveCharacterSumBound C cZ x degree
        (fun n => count n - mainOf liX liBeta0 n) :=
  ⟨characterSumBound_of_leadingErrorBound, fun h =>
    leadingErrorBound_of_characterSumBound (fun _ => rfl) h⟩

/-- **The minimal effective input implies the L34 residual.**  Once the count is
decomposed as `main + S` and the cumulative partial sums `S` satisfy the
Lagarias–Odlyzko envelope, `ChebotarevResidualInput` follows with the same
constants. -/
theorem residual_of_characterSumBound
    {C cZ : ℝ} {x degree count liX liBeta0 S : ℕ → ℝ}
    (hC : 0 < C) (hcZ : 0 < cZ)
    (hdecomp : ∀ n, count n - mainOf liX liBeta0 n = S n)
    (hS : EffectiveCharacterSumBound C cZ x degree S) :
    ChebotarevResidualInput C cZ x degree count liX liBeta0 :=
  (residual_iff_leadingError (δ := 1 / 2) rfl).mpr
    ⟨hC, hcZ, leadingErrorBound_of_characterSumBound hdecomp hS⟩

theorem residual_iff_characterSumBound
    {C cZ : ℝ} {x degree count liX liBeta0 : ℕ → ℝ} :
    ChebotarevResidualInput C cZ x degree count liX liBeta0 ↔
      0 < C ∧ 0 < cZ ∧
        EffectiveCharacterSumBound C cZ x degree
          (fun n => count n - mainOf liX liBeta0 n) := by
  rw [residual_iff_leadingError (δ := 1 / 2) rfl,
    leadingErrorBound_iff_characterSumBound]

/-! ## 5. No polylogarithmic error can follow -/

theorem toyCount_exceeds_polylog
    (A : ℕ) (C : ℝ) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ K : ℕ,
      C * ((2 : ℝ) ^ (K + 1) / (Real.log ((2 : ℝ) ^ (K + 1))) ^ A) <
        (toyCumulative D A K : ℝ) := by
  refine ⟨4 * C / (Real.log 2) ^ A, by positivity, fun K => ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogA : 0 < (Real.log 2) ^ A := pow_pos hlog2 A
  have hcompare : C * ((2 : ℝ) ^ (K + 1) /
        (Real.log ((2 : ℝ) ^ (K + 1))) ^ A) <
      (4 * C / (Real.log 2) ^ A) * (2 : ℝ) ^ K / ((K : ℝ) + 1) ^ A := by
    rw [Real.log_pow]
    have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hden : 0 < ((K : ℝ) + 1) ^ A * (Real.log 2) ^ A := by positivity
    rw [mul_pow]
    field_simp
    ring_nf
    have h2K : 0 < (2 : ℝ) ^ K := by positivity
    nlinarith [h2K, mul_pos hC hlogA]
  exact hcompare.trans_le (toyCumulative_lower (4 * C / (Real.log 2) ^ A) A K)

theorem bounded_analytic_sum_no_polylog_error
    (A : ℕ) (hA : 2 ≤ A) (C : ℝ) (hC : 0 < C) :
    ∃ (D : ℝ) (M : ℝ),
      0 < D ∧ 0 ≤ M ∧
      (∀ s : ℝ, 1 ≤ s → toyPrimeSum D A s ≤ M) ∧
      ∀ K : ℕ,
        C * ((2 : ℝ) ^ (K + 1) / (Real.log ((2 : ℝ) ^ (K + 1))) ^ A) <
          (toyCumulative D A K : ℝ) := by
  obtain ⟨D, hD, hcount⟩ := toyCount_exceeds_polylog A C hC
  refine ⟨D, ∑' k : ℕ, (blockCount D A k : ℝ) * ((2 : ℝ) ^ k) ^ (-1 : ℝ),
    hD, ?_, ?_, hcount⟩
  · exact tsum_nonneg fun k => by positivity
  · intro s hs
    exact toyPrimeSum_bounded hD.le A hA hs

theorem bounded_analytic_sum_no_LO_error
    (C0 cZ : ℝ) (hC0 : 0 < C0) (hcZ : 0 < cZ) :
    ∃ (D : ℝ) (K : ℕ) (M : ℝ),
      0 < D ∧ 0 ≤ M ∧
      (∀ s : ℝ, 1 ≤ s → toyPrimeSum D 2 s ≤ M) ∧
      ¬ LeadingErrorBound (1 / 2) C0 cZ (toyX K) toyDegree
        (toyCountSeq D K) toyZero toyZero := by
  refine ⟨1, ?_⟩
  obtain ⟨K, hK⟩ := toy_not_leadingErrorBound (D := 1) hC0 hcZ one_pos
  refine ⟨K, ∑' k : ℕ, (blockCount 1 2 k : ℝ) * ((2 : ℝ) ^ k) ^ (-1 : ℝ), one_pos, ?_, ?_, hK⟩
  · exact tsum_nonneg fun k => by positivity
  · intro s hs
    exact toyPrimeSum_bounded (D := 1) zero_le_one 2 (by norm_num) hs

/-- **A polylogarithmic bound does not imply the Lagarias–Odlyzko residual.**
For every `A`, every proposed constant `C1`, and every Lagarias–Odlyzko pair
`C2, cZ`, there is a cutoff at which the `x / (log x)^A` envelope is strictly
larger than the Lagarias–Odlyzko envelope.  Hence a bound by `x / (log x)^A`
alone cannot imply `LeadingErrorBound`. -/
theorem polylog_bound_not_imply_LO
    (A : ℕ) (C1 C2 cZ : ℝ) (hC1 : 0 < C1) (hC2 : 0 < C2) (hcZ : 0 < cZ) :
    ∃ K : ℕ,
      lagariasOdlyzkoError C2 cZ (toyX K) toyDegree 0 <
        C1 * ((2 : ℝ) ^ (K + 1) / (Real.log ((2 : ℝ) ^ (K + 1))) ^ A) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogA : 0 < (Real.log 2) ^ A := pow_pos hlog2 A
  have hc : 0 < cZ * Real.sqrt (Real.log 2 / 2) := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt_exp_sqrt ((C2 / C1) * (Real.log 2) ^ A)
    (cZ * Real.sqrt (Real.log 2 / 2)) (by positivity) hc A
  refine ⟨K, ?_⟩
  rw [toy_lagarias_eq]
  set u : ℝ := (K : ℝ) + 1 with hu
  have hu0 : 0 < u := by positivity
  have hsqrt : (cZ * Real.sqrt (Real.log 2 / 2)) * Real.sqrt u =
      cZ * Real.sqrt (u * Real.log 2 / 2) := by
    rw [mul_assoc, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ Real.log 2 / 2)]
    congr 2
    ring
  rw [hsqrt] at hK
  rw [Real.log_pow]
  have hcast : ((K + 1 : ℕ) : ℝ) = u := by rw [hu]; push_cast; ring
  rw [hcast]
  rw [mul_pow]
  have h2K : 0 < (2 : ℝ) ^ (K + 1) := by positivity
  rw [Real.exp_neg]
  have hexp : 0 < Real.exp (cZ * Real.sqrt (u * Real.log 2 / 2)) := Real.exp_pos _
  rw [← mul_div_assoc]
  rw [lt_div_iff₀ (by positivity : 0 < u ^ A * (Real.log 2) ^ A)]
  have hK' : (C2 / C1) * (Real.log 2) ^ A * u ^ A <
      Real.exp (cZ * Real.sqrt (u * Real.log 2 / 2)) := hK
  have hmain : C2 * (2 : ℝ) ^ (K + 1) *
        (Real.exp (cZ * Real.sqrt (u * Real.log 2 / 2)))⁻¹ *
        (u ^ A * (Real.log 2) ^ A) < C1 * (2 : ℝ) ^ (K + 1) := by
    have hmul := mul_lt_mul_of_pos_left hK' (mul_pos hC1 h2K)
    have hEq : C1 * (2 : ℝ) ^ (K + 1) * ((C2 / C1) * (Real.log 2) ^ A * u ^ A) =
        C2 * (2 : ℝ) ^ (K + 1) * (u ^ A * (Real.log 2) ^ A) := by
      field_simp [hC1.ne']
    rw [hEq] at hmul
    calc C2 * (2 : ℝ) ^ (K + 1) *
          (Real.exp (cZ * Real.sqrt (u * Real.log 2 / 2)))⁻¹ *
          (u ^ A * (Real.log 2) ^ A)
        = (C2 * (2 : ℝ) ^ (K + 1) * (u ^ A * (Real.log 2) ^ A)) /
            Real.exp (cZ * Real.sqrt (u * Real.log 2 / 2)) := by ring
      _ < C1 * (2 : ℝ) ^ (K + 1) := by
          rw [div_lt_iff₀ hexp]
          exact hmul
  exact hmain

/-- **Formal non-implication.**  The pointwise `x / (log x)^A` envelope does not
imply the Lagarias–Odlyzko error at the same cutoff. -/
theorem polylog_bound_not_imply_leadingError
    (A : ℕ) (C1 C2 cZ : ℝ) (hC1 : 0 < C1) (hC2 : 0 < C2) (hcZ : 0 < cZ) :
    ∃ K : ℕ,
      ¬ (∀ n : ℕ,
        |C1 * (toyX K n / (Real.log (toyX K n)) ^ A)| ≤
          lagariasOdlyzkoError C2 cZ (toyX K) toyDegree n) := by
  obtain ⟨K, hK⟩ := polylog_bound_not_imply_LO A C1 C2 cZ hC1 hC2 hcZ
  refine ⟨K, ?_⟩
  intro h
  have h0 := h 0
  have hx : 0 < (2 : ℝ) ^ (K + 1) := by positivity
  have hl : 0 < Real.log ((2 : ℝ) ^ (K + 1)) := by
    apply Real.log_pos
    exact one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero K)
  have hpos : 0 ≤ C1 * ((2 : ℝ) ^ (K + 1) /
      (Real.log ((2 : ℝ) ^ (K + 1))) ^ A) := by positivity
  simp only [toyX] at h0
  rw [abs_of_nonneg hpos] at h0
  linarith

/-- **Summary of the obstruction.**  Every `A ≥ 2` and every constant `C > 0`
admit a toy prime set of the tree's Dirichlet-series shape whose analytic sum is
uniformly bounded on `s ≥ 1`, while its cumulative count exceeds
`C x / (log x)^A` at every cutoff.  In particular, no Lagarias–Odlyzko-shaped
cumulative error follows from the qualitative boundedness supplied by
`isBoundedUnder_norm_primeSum`. -/
theorem tree_qualitative_input_insufficient :
    (∀ (A : ℕ), 2 ≤ A → ∀ C : ℝ, 0 < C →
      ∃ (D M : ℝ), 0 < D ∧ 0 ≤ M ∧
        (∀ s : ℝ, 1 ≤ s → toyPrimeSum D A s ≤ M) ∧
        ∀ K : ℕ,
          C * ((2 : ℝ) ^ (K + 1) / (Real.log ((2 : ℝ) ^ (K + 1))) ^ A) <
            (toyCumulative D A K : ℝ)) ∧
    (∀ C0 cZ : ℝ, 0 < C0 → 0 < cZ →
      ∃ (D : ℝ) (K : ℕ) (M : ℝ),
        0 < D ∧ 0 ≤ M ∧
        (∀ s : ℝ, 1 ≤ s → toyPrimeSum D 2 s ≤ M) ∧
        ¬ LeadingErrorBound (1 / 2) C0 cZ (toyX K) toyDegree
          (toyCountSeq D K) toyZero toyZero) :=
  ⟨fun A hA C hC => bounded_analytic_sum_no_polylog_error A hA C hC,
   fun C0 cZ hC0 hcZ => bounded_analytic_sum_no_LO_error C0 cZ hC0 hcZ⟩

/-! ## Axiom audit -/

#check PrimeSumBounded
#check primeSumBounded_of_LFunction_limit
#check EffectiveCharacterSumBound
#check leadingErrorBound_of_characterSumBound
#check residual_of_characterSumBound
#check bounded_analytic_sum_no_polylog_error
#check bounded_analytic_sum_no_LO_error
#check tree_qualitative_input_insufficient

#print axioms primeSumBounded_of_LFunction_limit
#print axioms primeSumBounded_of_pow_eq_one
#print axioms primeSumBounded_not_imply_leadingError
#print axioms toyPrimeSum_bounded
#print axioms toyCount_lower
#print axioms toyCumulative_lower
#print axioms toyCount_le_cumulative
#print axioms exists_K_gt_lagarias
#print axioms toy_not_leadingErrorBound
#print axioms leadingErrorBound_iff_characterSumBound
#print axioms residual_iff_characterSumBound
#print axioms toyCount_exceeds_polylog
#print axioms bounded_analytic_sum_no_polylog_error
#print axioms bounded_analytic_sum_no_LO_error
#print axioms tree_qualitative_input_insufficient

end
end Cogentic.RandomizedL34ChebError
