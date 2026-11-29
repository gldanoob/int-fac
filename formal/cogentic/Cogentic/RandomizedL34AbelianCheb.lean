import Mathlib
import GroundTheory.GlobalFields.AnalyticClassNumber.DirichletHecke
import GroundTheory.GlobalFields.TateThesis.ChebotarevAbelian
import GroundTheory.GlobalFields.TateThesis.PrimeSumBounded
import Cogentic.CharacterEstimate
import Cogentic.Window
import Cogentic.RandomizedL34ChebError
import Cogentic.RandomizedL34ChebotarevTree

/-!
# L34: the abelian Chebotarev residual from GRH

This file isolates the *abelian* case of the L34 `cheb` residual.  In an abelian
extension the relevant `L`-functions are Hecke characters, and the tree package
identifies the Hecke `L`-function of a primitive Dirichlet character `χ` with
the Dirichlet `L`-function `DirichletCharacter.LFunction χ`
(`GroundTheory.Global.DirichletHecke.LFunction_heckeCharacter`, together with
the continuation statement `continuedLFunction_heckeCharacter`).  Thus the only
analytic input in the abelian case is GRH for Dirichlet `L`-functions,
`DirichletLZerosOnLine` from the tree's `Statements`.

The main content here is a *proved* reduction from that GRH input to the
cumulative character-sum estimate `EffectiveCharacterSumBound` of
`Cogentic.RandomizedL34ChebError`, and then to the L34 `LeadingErrorBound`.

The route is:

1. `progression_residual_bound`: the cumulative count of primes in a reduced
   residue class modulo `q`, minus the principal-character main term, is bounded
   by the sum of the nontrivial character prime counts.  This is the finite
   abelian orthogonality expansion (`Cogentic.Window.uniform_progression_bound`)
   together with the GRH prime-count bound
   `Cogentic.Window.nonprincipal_prime_count_from_critical_line`.
2. `exists_lagariasOdlyzko_dominates`: the resulting
   `K (1 + log (3 q x))² √x` envelope is dominated, with the explicit constant
   `max 1 (K (2 (1 + log (3q))² + 128) exp 2)`, by the Lagarias–Odlyzko
   envelope `C x exp (-(1/2) √(log x / 2))`.  Only elementary real analysis is
   used.
3. `progression_characterSumBound`: the pointwise estimate is exactly
   `EffectiveCharacterSumBound`.
4. `quadratic_progression_leadingError`: for the quadratic modulus `q = 3`
   (`φ(3) = 2`, so the density is `1/2`) this is the L34
   `LeadingErrorBound (1/2)`, with the actual cumulative arithmetic count and
   the exact principal main term `(1/2) π(x)`.
5. `quadratic_progression_residual`: the corresponding `ChebotarevResidualInput`
   / `cheb` instance.

The hypothesis `DirichletLZerosOnLine` is the standard GRH statement; it is never
asserted.  No `sorry`, `admit`, `axiom`, or `native_decide` is used.

## Analytic provenance

The GRH-to-prime-count step is not assumed here: it is the already-proved
theorem `Cogentic.Window.nonprincipal_prime_count_from_critical_line`
(`Cogentic/CharacterEstimate.lean`).  Its proof uses

* the explicit formula `GlobalTheory.T.norm_psi0_add_zsum_le`, i.e. the residue
  sum of `-L'/L` over the zeros,
* the GRH zero-count bound (`zero_sums`), which is exactly the use of
  `DirichletLZerosOnLine`: all zeros have `Re = 1/2`, so the reciprocal zero
  sum is `O(log (q x)^2)`,
* the prime-power removal `Cogentic.Window.prime_power_tail`, and
* the Abel/partial-summation step `Cogentic.Window.prime_count_from_theta`.

The truncated Perron identity `GlobalTheory.PerronPsi.truncated_perron_psi`
(`Development/AbelianVarietyTheory/.../TruncatedPerronPsi.lean`) is available in
the tree, but it is not needed as an additional hypothesis: the explicit-formula
route above gives the stronger `√x log²(qx)` error unconditionally in the
truncation.  The only point where this file adds an analytic input is the GRH
statement itself.

The qualitative bound `HeckeCharacter.isBoundedUnder_norm_primeSum` from
`GroundTheory/GlobalFields/TateThesis/PrimeSumBounded.lean` is also not used:
it controls the prime sum only as `s → 1⁺` and gives no error term;
`Cogentic.RandomizedL34ChebError.primeSumBounded_not_imply_leadingError` proves
that no such qualitative statement can imply `LeadingErrorBound`.

For a general finite abelian extension the same orthogonality expansion is
indexed by the characters of the ray class group rather than by
`DirichletCharacter ℂ q`; the tree's Hecke/Dirichlet identification is the first
step of that reduction.  The cyclotomic quadratic case `q = 3` below is the
concrete instance with density `1/φ(3) = 1/2` consumed by L34, and it is proved
here without any extra hypothesis beyond GRH.
-/

namespace Cogentic.RandomizedL34AbelianCheb

open Filter Real
open Cogentic.RandomizedL34
open Cogentic.RandomizedL34Analytic
open Cogentic.RandomizedL34ChebError
open Cogentic.RandomizedL34ChebotarevSides
open Cogentic.RandomizedL34ChebotarevTree

noncomputable section

/-! ## 1. Hecke and Dirichlet `L`-functions -/

/-- **The tree identifies Hecke and Dirichlet `L`-functions.**  This is
`GroundTheory.Global.DirichletHecke.LFunction_heckeCharacter`: for a primitive
Dirichlet character `χ` and `Re s > 1`, the Hecke `L`-function attached to
`heckeCharacter χ` equals `DirichletCharacter.LFunction χ`. -/
theorem hecke_LFunction_eq_dirichlet {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) {s : ℂ} (hs : 1 < s.re) :
    (GroundTheory.Global.DirichletHecke.heckeCharacter χ).LFunction s =
      DirichletCharacter.LFunction χ s :=
  GroundTheory.Global.DirichletHecke.LFunction_heckeCharacter χ hχ hs

/-- **The continued Hecke `L`-function is the Dirichlet `L`-function.**  This is
the form needed in the critical strip: on `s ≠ 1` (or for `χ ≠ 1`), the analytic
continuation of the Hecke `L`-function agrees with the Dirichlet `L`-function. -/
theorem hecke_continuedLFunction_eq_dirichlet {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) {s : ℂ}
    (hs : s ≠ 1 ∨ χ ≠ 1) :
    (GroundTheory.Global.DirichletHecke.heckeCharacter χ).continuedLFunction s =
      DirichletCharacter.LFunction χ s :=
  GroundTheory.Global.DirichletHecke.continuedLFunction_heckeCharacter χ hχ hs

/-- **GRH transfers to the Hecke side.**  If all nontrivial zeros of Dirichlet
`L`-functions in the critical strip lie on `Re s = 1/2`, then every zero of the
continued Hecke `L`-function of a primitive Dirichlet character in the critical
strip also lies on `Re s = 1/2`.

This is the only place where the tree's Hecke/Dirichlet identification is used
analytically; the counting estimate below uses the Dirichlet statement
directly. -/
theorem hecke_continued_zero_re_of_grh (line : DirichletLZerosOnLine)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    {s : ℂ} (h0 : (GroundTheory.Global.DirichletHecke.heckeCharacter χ).continuedLFunction s = 0)
    (hre0 : 0 < s.re) (hre1 : s.re < 1) : s.re = 1 / 2 := by
  have hs : s ≠ 1 ∨ χ ≠ 1 := by
    left
    intro hs1
    subst hs1
    norm_num at hre1
  rw [hecke_continuedLFunction_eq_dirichlet χ hχ hs] at h0
  exact line N χ s hre0 hre1 h0

/-! ## 2. The abelian orthogonality expansion -/

/-- The finite support of primes up to `x`. -/
def primeSupport (x : ℝ) : Finset ℕ := (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime

/-- The cumulative count of primes up to `x` in the residue class of the unit
`a` modulo `q`, as a complex number (it is in fact real). -/
def progressionCount {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (x : ℝ) : ℂ :=
  Cogentic.Window.classMass (primeSupport x) (fun _ => 1) a

/-- On the prime support, the `Window.twist` is exactly the ordinary Dirichlet
character prime count `Window.primeCount`. -/
theorem twist_primeSupport {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) :
    Cogentic.Window.twist (primeSupport x) (fun _ => 1) χ =
      Cogentic.Window.primeCount χ x := by
  classical
  simp [Cogentic.Window.twist, Cogentic.Window.primeCount, primeSupport,
    Finset.sum_filter, mul_comm]

/-- **The cumulative abelian character-sum bound.**  Under GRH for Dirichlet
`L`-functions, for every modulus `q` and every reduced residue `a`, the
difference between the cumulative prime count in the class of `a` and the
principal-character main term `π(x)/φ(q)` is bounded by the explicit
Lagarias–Odlyzko-shaped envelope `K (1 + log (3 q B))² √x`, uniformly for
`x ≤ B`.

The proof is the finite abelian orthogonality expansion: `φ(q)` times the class
count is the sum of `χ(a)⁻¹ π_χ(x)` over all characters, so subtracting the
principal term leaves the sum over the nontrivial characters; each nontrivial
term is bounded by the GRH prime-count estimate, and there are `φ(q)` of them,
exactly cancelling the normalisation. -/
theorem progression_residual_bound (line : DirichletLZerosOnLine) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (B x : ℝ),
      2 ≤ x → x ≤ B →
      ‖progressionCount a x -
        (1 / (q.totient : ℝ) : ℂ) *
          Cogentic.Window.primeCount (1 : DirichletCharacter ℂ q) x‖ ≤
        K * (1 + Real.log (3 * (q : ℝ) * B)) ^ 2 * Real.sqrt x := by
  obtain ⟨K, hK, hcount⟩ := Cogentic.Window.nonprincipal_prime_count_from_critical_line line
  refine ⟨K, hK, ?_⟩
  intro q _ a B x hx hxB
  classical
  let S := primeSupport x
  let ε : ℝ := K * (1 + Real.log (3 * (q : ℝ) * B)) ^ 2 * Real.sqrt x
  have hε : 0 ≤ ε := by positivity
  have hχ : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖Cogentic.Window.twist S (fun _ => 1) χ‖ ≤ ε := by
    intro χ hχ
    rw [twist_primeSupport]
    have h := hcount q χ hχ B x hx hxB
    simpa [ε, Real.sqrt_eq_rpow] using h
  have h := Cogentic.Window.uniform_progression_bound S (fun _ => 1) ε hε hχ a
  have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have htot : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hrewrite :
      (q : ℂ) * progressionCount a x -
        (q : ℂ) / (q.totient : ℂ) *
          Cogentic.Window.twist S (fun _ => 1) (1 : DirichletCharacter ℂ q) =
        (q : ℂ) * (progressionCount a x -
          (1 / (q.totient : ℝ) : ℂ) *
            Cogentic.Window.primeCount (1 : DirichletCharacter ℂ q) x) := by
    rw [twist_primeSupport]
    push_cast
    field_simp
  change ‖(q : ℂ) * progressionCount a x -
      (q : ℂ) / (q.totient : ℂ) *
        Cogentic.Window.twist S (fun _ => 1) (1 : DirichletCharacter ℂ q)‖ ≤
    (q : ℝ) * ε at h
  rw [hrewrite] at h
  simp only [norm_mul, Complex.norm_natCast] at h
  exact (mul_le_mul_iff_right₀ hqpos).mp h

/-! ## 3. Absorbing the logarithmic loss into the L34 envelope -/

/-- The elementary estimate `(log x)² ≤ 64 x^{1/4}` for `x ≥ 1`. -/
theorem log_sq_le_rpow (x : ℝ) (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 64 * x ^ (1 / 4 : ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog : Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
    have h := Real.log_le_rpow_div (le_of_lt hx0) (by norm_num : (0 : ℝ) < 1 / 8)
    calc Real.log x ≤ x ^ (1 / 8 : ℝ) / (1 / 8 : ℝ) := h
      _ = 8 * x ^ (1 / 8 : ℝ) := by field_simp
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hsq := pow_le_pow_left₀ hlog0 hlog 2
  have hrpow : (x ^ (1 / 8 : ℝ)) ^ 2 = x ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hsq' : (8 * x ^ (1 / 8 : ℝ)) ^ 2 = 64 * x ^ (1 / 4 : ℝ) := by
    rw [mul_pow, hrpow]
    norm_num
  rwa [hsq'] at hsq

/-- The exponential factor `exp ((1/2) √(log x / 2))` is at most
`exp 2 · x^{1/8}` for `x ≥ 1`.  This is the standard `√y ≤ y/8 + 2` estimate. -/
theorem exp_half_sqrt_le (x : ℝ) (hx : 1 ≤ x) :
    Real.exp ((1 / 2) * Real.sqrt (Real.log x / 2)) ≤
      Real.exp 2 * x ^ (1 / 8 : ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hy0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hsq : Real.log x ≤ (Real.log x / 8 + 2) ^ 2 := by
    nlinarith [sq_nonneg (Real.log x - 16)]
  have hsqrt : Real.sqrt (Real.log x) ≤ Real.log x / 8 + 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hsqrt' : Real.sqrt (Real.log x / 2) ≤ Real.sqrt (Real.log x) := by
    apply Real.sqrt_le_sqrt
    nlinarith [hy0]
  have harg : (1 / 2) * Real.sqrt (Real.log x / 2) ≤ Real.log x / 8 + 2 := by
    nlinarith [Real.sqrt_nonneg (Real.log x / 2)]
  have hexp : Real.exp ((1 / 2) * Real.sqrt (Real.log x / 2)) ≤
      Real.exp (Real.log x / 8 + 2) := Real.exp_le_exp.mpr harg
  have hrpow : Real.exp (Real.log x / 8) = x ^ (1 / 8 : ℝ) := by
    rw [Real.rpow_def_of_pos hx0]
    congr 1
    ring
  calc Real.exp ((1 / 2) * Real.sqrt (Real.log x / 2))
      ≤ Real.exp (Real.log x / 8 + 2) := hexp
    _ = Real.exp (Real.log x / 8) * Real.exp 2 := by rw [Real.exp_add]
    _ = x ^ (1 / 8 : ℝ) * Real.exp 2 := by rw [hrpow]
    _ = Real.exp 2 * x ^ (1 / 8 : ℝ) := by ring

/-- **The Lagarias–Odlyzko envelope absorbs the GRH prime-count envelope.**
There is an explicit constant `C` (depending only on `K` and `q`) such that
`K (1 + log (3 q x))² √x ≤ C x exp (-(1/2) √(log x / 2))` for every `x ≥ 1`.

The constant is `max 1 (K (2 (1 + log (3q))² + 128) exp 2)`. -/
theorem exists_lagariasOdlyzko_dominates
    (K : ℝ) (hK : 0 ≤ K) (q : ℕ) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      K * (1 + Real.log (3 * (q : ℝ) * x)) ^ 2 * Real.sqrt x ≤
        C * x * Real.exp (-(1 / 2) * Real.sqrt (Real.log x / 2)) := by
  let A : ℝ := 1 + Real.log (3 * (q : ℝ))
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hA0 : 0 ≤ A := by
    dsimp [A]
    have h3 : (1 : ℝ) ≤ 3 * (q : ℝ) := by nlinarith
    have : 0 ≤ Real.log (3 * (q : ℝ)) := Real.log_nonneg h3
    linarith
  refine ⟨max 1 (K * (2 * A ^ 2 + 128) * Real.exp 2),
    lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogeq : Real.log (3 * (q : ℝ) * x) = Real.log (3 * (q : ℝ)) + Real.log x := by
    rw [Real.log_mul (by positivity) hx0.ne']
  have hbase : 1 + Real.log (3 * (q : ℝ) * x) = A + Real.log x := by
    rw [hlogeq]
    dsimp [A]
    ring
  have hlogsq : (Real.log x) ^ 2 ≤ 64 * x ^ (1 / 4 : ℝ) := log_sq_le_rpow x hx
  have hsquares : (A + Real.log x) ^ 2 ≤ 2 * A ^ 2 + 2 * (Real.log x) ^ 2 := by
    nlinarith [sq_nonneg (A - Real.log x)]
  have hquarter1 : 1 ≤ x ^ (1 / 4 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hquad : (A + Real.log x) ^ 2 ≤ (2 * A ^ 2 + 128) * x ^ (1 / 4 : ℝ) := by
    have h1 : 2 * A ^ 2 ≤ 2 * A ^ 2 * x ^ (1 / 4 : ℝ) := by
      nlinarith [mul_nonneg (sq_nonneg A) (sub_nonneg.mpr hquarter1)]
    have h2 : 128 ≤ 128 * x ^ (1 / 4 : ℝ) := by nlinarith
    nlinarith [hsquares, hlogsq, h1, h2]
  have hbase_sq : (1 + Real.log (3 * (q : ℝ) * x)) ^ 2 ≤
      (2 * A ^ 2 + 128) * x ^ (1 / 4 : ℝ) := by
    rwa [hbase]
  have hexp := exp_half_sqrt_le x hx
  have hsqrt_rpow : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  have hxpow : x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ) = x ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hx0]
    norm_num
  have hxpow' : x ^ (3 / 4 : ℝ) = x * x ^ (-(1 / 4) : ℝ) := by
    calc x ^ (3 / 4 : ℝ) = x ^ ((1 : ℝ) + (-(1 / 4))) := by norm_num
      _ = x ^ (1 : ℝ) * x ^ (-(1 / 4) : ℝ) := by rw [Real.rpow_add hx0]
      _ = x * x ^ (-(1 / 4) : ℝ) := by rw [Real.rpow_one]
  have hratio : x ^ (-(1 / 4) : ℝ) ≤
      Real.exp 2 * Real.exp (-(1 / 2) * Real.sqrt (Real.log x / 2)) := by
    have hx18 : x ^ (-(1 / 4) : ℝ) *
        Real.exp ((1 / 2) * Real.sqrt (Real.log x / 2)) ≤ Real.exp 2 := by
      have hmul : x ^ (-(1 / 4) : ℝ) *
            Real.exp ((1 / 2) * Real.sqrt (Real.log x / 2)) ≤
          x ^ (-(1 / 4) : ℝ) * (Real.exp 2 * x ^ (1 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hx0.le _)
      have hpow : x ^ (-(1 / 4) : ℝ) * x ^ (1 / 8 : ℝ) = x ^ (-(1 / 8) : ℝ) := by
        rw [← Real.rpow_add hx0]
        ring_nf
      have hle1 : x ^ (-(1 / 8) : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
      calc x ^ (-(1 / 4) : ℝ) * Real.exp ((1 / 2) * Real.sqrt (Real.log x / 2))
          ≤ x ^ (-(1 / 4) : ℝ) * (Real.exp 2 * x ^ (1 / 8 : ℝ)) := hmul
        _ = Real.exp 2 * (x ^ (-(1 / 4) : ℝ) * x ^ (1 / 8 : ℝ)) := by ring
        _ = Real.exp 2 * x ^ (-(1 / 8) : ℝ) := by rw [hpow]
        _ ≤ Real.exp 2 * 1 := by gcongr
        _ = Real.exp 2 := by ring
    have := mul_le_mul_of_nonneg_right hx18
      (Real.exp_pos (-(1 / 2) * Real.sqrt (Real.log x / 2))).le
    rwa [mul_assoc, ← Real.exp_add, show (1 / 2) * Real.sqrt (Real.log x / 2) +
      (-(1 / 2) * Real.sqrt (Real.log x / 2)) = 0 by ring, Real.exp_zero,
      mul_one] at this
  have hfinal : K * (1 + Real.log (3 * (q : ℝ) * x)) ^ 2 * Real.sqrt x ≤
      K * (2 * A ^ 2 + 128) * x * x ^ (-(1 / 4) : ℝ) := by
    calc K * (1 + Real.log (3 * (q : ℝ) * x)) ^ 2 * Real.sqrt x
        = K * ((1 + Real.log (3 * (q : ℝ) * x)) ^ 2 * Real.sqrt x) := by ring
      _ ≤ K * ((2 * A ^ 2 + 128) * x ^ (1 / 4 : ℝ) * Real.sqrt x) := by gcongr
      _ = K * (2 * A ^ 2 + 128) * (x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ)) := by
        rw [hsqrt_rpow]; ring
      _ = K * (2 * A ^ 2 + 128) * x ^ (3 / 4 : ℝ) := by rw [hxpow]
      _ = K * (2 * A ^ 2 + 128) * x * x ^ (-(1 / 4) : ℝ) := by rw [hxpow']; ring
  calc K * (1 + Real.log (3 * (q : ℝ) * x)) ^ 2 * Real.sqrt x
      ≤ K * (2 * A ^ 2 + 128) * x * x ^ (-(1 / 4) : ℝ) := hfinal
    _ ≤ K * (2 * A ^ 2 + 128) * x *
        (Real.exp 2 * Real.exp (-(1 / 2) * Real.sqrt (Real.log x / 2))) := by
          gcongr
    _ ≤ max 1 (K * (2 * A ^ 2 + 128) * Real.exp 2) * x *
        Real.exp (-(1 / 2) * Real.sqrt (Real.log x / 2)) := by
          have hcoef : K * (2 * A ^ 2 + 128) * Real.exp 2 ≤
              max 1 (K * (2 * A ^ 2 + 128) * Real.exp 2) := le_max_right _ _
          have hnonneg : 0 ≤ x * Real.exp (-(1 / 2) * Real.sqrt (Real.log x / 2)) := by
            positivity
          nlinarith

/-! ## 4. The pointwise character-sum estimate -/

/-- **`EffectiveCharacterSumBound` from GRH in the abelian case.**  For the
cumulative prime count in a reduced residue class modulo `q`, the residual after
the principal-character main term `π(x)/φ(q)` satisfies the L34
Lagarias–Odlyzko envelope with explicit constants `C` and `cZ = 1/2`, uniformly
for cutoff sequences `x` with `x n ≥ 2`. -/
theorem progression_characterSumBound (line : DirichletLZerosOnLine) :
    ∀ (q : ℕ) [NeZero q], ∃ C : ℝ, 0 < C ∧
      ∀ (a : (ZMod q)ˣ) (x : ℕ → ℝ), (∀ n, 2 ≤ x n) →
        EffectiveCharacterSumBound C (1 / 2) x (fun _ => 1)
          (fun n => (progressionCount a (x n) -
            (1 / (q.totient : ℝ) : ℂ) *
              Cogentic.Window.primeCount (1 : DirichletCharacter ℂ q) (x n)).re) := by
  intro q _
  obtain ⟨K, hK, hbound⟩ := progression_residual_bound line
  have hq1 : 1 ≤ q := NeZero.one_le
  obtain ⟨C, hC, hdom⟩ := exists_lagariasOdlyzko_dominates K hK q hq1
  refine ⟨C, hC, ?_⟩
  intro a x hx n
  have hb := hbound q a (x n) (x n) (hx n) le_rfl
  have hd := hdom (x n) (le_trans (by norm_num : (1 : ℝ) ≤ 2) (hx n))
  have hnorm : |(progressionCount a (x n) -
        (1 / (q.totient : ℝ) : ℂ) *
          Cogentic.Window.primeCount (1 : DirichletCharacter ℂ q) (x n)).re| ≤
      K * (1 + Real.log (3 * (q : ℝ) * (x n))) ^ 2 * Real.sqrt (x n) :=
    (Complex.abs_re_le_norm _).trans hb
  exact hnorm.trans (by simpa [lagariasOdlyzkoError] using hd)

/-- **The `LeadingErrorBound` for an arbitrary reduced residue class.**  This is
the general cyclotomic abelian case: with density `δ = 1/φ(q)` and principal
main term `π(x)/φ(q)`, the residual is exactly the character sum bounded in
`progression_characterSumBound`. -/
theorem progression_leadingError (line : DirichletLZerosOnLine) :
    ∀ (q : ℕ) [NeZero q], ∃ C : ℝ, 0 < C ∧
      ∀ (a : (ZMod q)ˣ) (x : ℕ → ℝ), (∀ n, 2 ≤ x n) →
        LeadingErrorBound (1 / (q.totient : ℝ)) C (1 / 2) x (fun _ => 1)
          (fun n => (progressionCount a (x n)).re)
          (fun n => (Cogentic.Window.primeCount (1 : DirichletCharacter ℂ q) (x n)).re)
          (fun _ => 0) := by
  intro q _
  obtain ⟨C, hC, hS⟩ := progression_characterSumBound line q
  refine ⟨C, hC, ?_⟩
  intro a x hx n
  change |(progressionCount a (x n)).re -
      (1 / (q.totient : ℝ)) *
        ((Cogentic.Window.primeCount (1 : DirichletCharacter ℂ q) (x n)).re - 0)| ≤
    lagariasOdlyzkoError C (1 / 2) x (fun _ => 1) n
  have hEq : (progressionCount a (x n)).re -
      (1 / (q.totient : ℝ)) *
        ((Cogentic.Window.primeCount (1 : DirichletCharacter ℂ q) (x n)).re - 0) =
      (progressionCount a (x n) -
        ((1 / (q.totient : ℝ) : ℝ) : ℂ) *
          Cogentic.Window.primeCount (1 : DirichletCharacter ℂ q) (x n)).re := by
    have hφ : (q.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero]
    ring
  rw [hEq]
  simpa using hS a x hx n

/-! ## 5. The quadratic L34 `cheb` residual with `δ = 1/2` -/

/-- The actual cumulative count of primes in the class `1 mod 3`, at the cutoff
sequence `x`.  Since `φ(3) = 2`, its Dirichlet density is `1/2`. -/
def quadraticProgressionCount (x : ℕ → ℝ) : ℕ → ℝ :=
  fun n => (progressionCount (1 : (ZMod 3)ˣ) (x n)).re

/-- The exact principal main term `(1/2) π(x)`.  It is `mainOf liX 0` for the
choice `liX = π` below. -/
def quadraticMainTerm (x : ℕ → ℝ) : ℕ → ℝ :=
  fun n => (1 / 2 : ℝ) *
    (Cogentic.Window.primeCount (1 : DirichletCharacter ℂ 3) (x n)).re

/-- The corresponding L34 `Li x` input, chosen so that
`mainOf liX 0 = (1/2) π(x)`. -/
def quadraticLiX (x : ℕ → ℝ) : ℕ → ℝ :=
  fun n => (Cogentic.Window.primeCount (1 : DirichletCharacter ℂ 3) (x n)).re

/-- **The L34 `LeadingErrorBound` at `δ = 1/2` for the quadratic abelian
progression.**  Under GRH, the cumulative prime count in a residue class modulo
`3` is within the Lagarias–Odlyzko envelope of the principal main term
`(1/2) π(x)`, with the explicit constants produced above.

The count is the genuine arithmetic cumulative count; the main term is the exact
principal term, not a placeholder. -/
theorem quadratic_progression_leadingError (line : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℕ → ℝ), (∀ n, 2 ≤ x n) →
      LeadingErrorBound (1 / 2) C (1 / 2) x (fun _ => 1)
        (quadraticProgressionCount x) (quadraticLiX x) (fun _ => 0) := by
  obtain ⟨C, hC, hLE⟩ := progression_leadingError line 3
  refine ⟨C, hC, ?_⟩
  intro x hx
  have htot3 : Nat.totient 3 = 2 := by decide
  change LeadingErrorBound (1 / 2) C (1 / 2) x (fun _ => 1)
    (fun n => (progressionCount (1 : (ZMod 3)ˣ) (x n)).re)
    (fun n => (Cogentic.Window.primeCount (1 : DirichletCharacter ℂ 3) (x n)).re)
    (fun _ => 0)
  simpa [htot3] using hLE (1 : (ZMod 3)ˣ) x hx

/-- **The L34 `cheb` residual in the quadratic abelian case.**  Combining the
`LeadingErrorBound` with the explicit positivity of the constants and the
definitional identity `mainOf`, this is the `ChebotarevResidualInput` consumed by
the L34 ledger, with `liX = π` and `liBeta0 = 0`. -/
theorem quadratic_progression_residual (line : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℕ → ℝ), (∀ n, 2 ≤ x n) →
      ChebotarevResidualInput C (1 / 2) x (fun _ => 1)
        (quadraticProgressionCount x) (quadraticLiX x) (fun _ => 0) := by
  obtain ⟨C, hC, hLE⟩ := quadratic_progression_leadingError line
  refine ⟨C, hC, ?_⟩
  intro x hx
  exact (residual_iff_leadingError (δ := 1 / 2) rfl).mpr
    ⟨hC, by norm_num, hLE x hx⟩

end
end Cogentic.RandomizedL34AbelianCheb
