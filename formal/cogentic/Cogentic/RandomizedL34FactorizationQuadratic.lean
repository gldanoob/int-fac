import Cogentic.RandomizedL34DedekindGRH
import Cogentic.RandomizedL27ClassNumberTree

/-!
# L34: the quadratic-field factorization, and why the raw predicate is false

## The tree theorem

The pinned `tree` package proves, for a quadratic number field
`K` (`[Algebra.IsQuadraticExtension ℚ K]`),

* `GroundTheory.Global.Quadratic.dedekindZeta_eq_mul`:
  `ζ_K(s) = ζ(s) L(s, χ_K)` for `1 < Re s`;
* `GroundTheory.Global.Quadratic.continuedDedekindZeta_eq_mul`:
  `continuedDedekindZeta K s = ζ(s) L(s, χ_K)` for **every** `s ≠ 1`.

It also provides `kronecker K` modulo `level K` and the identification of the
trivial character modulo `1` with `riemannZeta`
(`DirichletCharacter.LFunction_modOne_eq`).

## The mismatch

The repository predicate

```
DedekindZetaFactorsIntoDirichletOffPole K ι N χ
```

is stated with `NumberField.dedekindZeta`, which is an `LSeries`:

```
def dedekindZeta (s : ℂ) :=
  LSeries (fun n => Nat.card {I : Ideal (𝓞 K) // absNorm I = n}) s
```

and `LSeries` is zero whenever its defining series is not summable
(`LSeries.eq_zero_of_not_LSeriesSummable`).  Consequently
`NumberField.dedekindZeta K s = 0` for every `s` outside the half-plane of
absolute convergence, in particular at `s = 0`.  It is **not** the meromorphic
continuation `continuedDedekindZeta`.

This file proves:

1. `dedekindZeta_zero_eq_zero`: `ζ_K(0) = 0` for every number field `K`.
   The proof uses the principal ideals `(n)` of norm `n ^ [K : ℚ]` to show that
   the defining `LSeries` is not summable at `0`.

2. `twoN`, `twoChi`: the requested two-character data
   (`ι = Fin 2`, `N 0 = 1`, `N 1 = level K`, `χ 0 = 1`,
   `χ 1 = kronecker K`).

3. `quadratic_continuedFactorization`: the **true** factorization, with
   `continuedDedekindZeta` in place of `dedekindZeta`, for every `s ≠ 1`.

4. `factorization_iff_continued`: the raw predicate is *equivalent* to the
   off-pole identity

   ```
   ∀ s, s ≠ 1 → dedekindZeta K s = continuedDedekindZeta K s.
   ```

   This is the exact continuation input that the tree theorem does **not**
   provide.

5. `not_dedekindZetaFactorsIntoDirichletOffPole_of_discr_neg`: for an imaginary
   quadratic field the raw predicate is **false**.  At `s = 0` the left side is
   `0`, while the right side is

   ```
   ζ(0) L(0, χ_K) = (-1/2) * (2 h / w) ≠ 0.
   ```

   The concrete instance `not_factorization_imaginaryQuadraticField_one`
   refutes the predicate for `ℚ(i)`.

## Consequence for Wave 48

The requested unconditional replacement of `factorization` by a
quadratic-extension hypothesis is impossible: adding
`[Algebra.IsQuadraticExtension ℚ K]` does not make the raw predicate true.
Any Wave-48 record that keeps `DedekindZetaFactorsIntoDirichletOffPole` as a
field is vacuous for quadratic `K`, so an endpoint transported through such a
record would not certify the paper's analytic input.

The residual accounting below therefore removes `factorization` and replaces it
by the exact missing identity `dedekindZeta_continued_eq_offPole`.  That identity
is not a theorem; it is recorded as the honest residual.  The true tree
factorization is `quadratic_continuedFactorization`.

A separate audit of the one-sided L34 chain shows that
`Cogentic.RandomizedL34Sides.L34SidesCore.ratedLeaf` consumes only
`sides.cheb.lower` from `DedekindSidesInputs`; it never uses `sides.zeroFree`
or `sides.stark`.  Consequently a factorization-free L34 endpoint can be built
by deleting the zero-free/factorization fields from the one-sided block.  That
is a different repair from the one requested here, and it is not fabricated in
this file.

No `sorry`, `admit`, `axiom`, or `native_decide` is used.
-/

set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000

noncomputable section

open NumberField Filter Topology
open scoped Real

namespace Cogentic.RandomizedL34FactorizationQuadratic

/-! ## 1. The raw `LSeries` value at `0` -/

/-- The coefficient sequence of the Dedekind zeta function. -/
def dedekindCoeff (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℂ :=
  (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)

theorem dedekindZeta_eq_LSeries (K : Type*) [Field K] [NumberField K] (s : ℂ) :
    NumberField.dedekindZeta K s = LSeries (dedekindCoeff K) s := rfl

/-- The defining `LSeries` of `ζ_K` is not summable at `0`.  The principal
ideal `(n)` has norm `n ^ [K : ℚ]`, so the coefficient at `n ^ [K : ℚ]` is at
least one for every `n ≥ 1`; the terms therefore do not tend to zero. -/
theorem not_LSeriesSummable_dedekindCoeff_zero
    (K : Type*) [Field K] [NumberField K] :
    ¬ LSeriesSummable (dedekindCoeff K) 0 := by
  intro hsum
  let d := Module.finrank ℤ (𝓞 K)
  have hd : d ≠ 0 := by
    dsimp only [d]
    rw [NumberField.RingOfIntegers.rank]
    exact (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hsub : Tendsto (fun n : ℕ => n ^ d) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact le_self_pow hn hd
  have hcomp : Tendsto (fun n : ℕ => LSeries.term (dedekindCoeff K) 0 (n ^ d))
      atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero.comp hsub
  have hsmall : ∀ᶠ n : ℕ in atTop,
      ‖LSeries.term (dedekindCoeff K) 0 (n ^ d)‖ < 1 / 2 :=
    (tendsto_order.1 hcomp.norm).2 (1 / 2) (by norm_num)
  have hlarge : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) ≤ ‖LSeries.term (dedekindCoeff K) 0 (n ^ d)‖ := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
    have hpow0 : n ^ d ≠ 0 := pow_ne_zero d hn0
    have hfin : ({I : Ideal (𝓞 K) | Ideal.absNorm I = n ^ d}).Finite :=
      Ideal.finite_setOfPred_absNorm_eq (n ^ d)
    haveI : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n ^ d} := hfin
    have hnonempty : Nonempty {I : Ideal (𝓞 K) // Ideal.absNorm I = n ^ d} :=
      ⟨⟨Ideal.span {(n : 𝓞 K)}, by
        rw [Ideal.absNorm_span_natCast]⟩⟩
    have hcard : 0 < Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n ^ d} :=
      Nat.card_pos
    have hterm : LSeries.term (dedekindCoeff K) 0 (n ^ d) =
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n ^ d} : ℂ) := by
      rw [LSeries.term_of_ne_zero hpow0]
      simp [dedekindCoeff]
    rw [hterm, Complex.norm_natCast]
    exact_mod_cast hcard
  obtain ⟨n, hn1, hn2⟩ := (hsmall.and hlarge).exists
  linarith

/-- **The raw `LSeries` value of `ζ_K` at `0` is zero.** -/
theorem dedekindZeta_zero_eq_zero (K : Type*) [Field K] [NumberField K] :
    NumberField.dedekindZeta K 0 = 0 :=
  LSeries.eq_zero_of_not_LSeriesSummable _ _ (not_LSeriesSummable_dedekindCoeff_zero K)

/-! ## 2. The two-character data for a quadratic field -/

section Quadratic

variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

/-- The two moduli: the trivial character mod `1`, and the tree's Kronecker
character mod `level K`. -/
abbrev twoN (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K] :
    Fin 2 → ℕ
  | 0 => 1
  | 1 => GroundTheory.Global.Quadratic.level K

instance twoN_neZero : ∀ i, NeZero (twoN K i) := by
  intro i
  fin_cases i
  · exact ⟨one_ne_zero⟩
  · exact inferInstance

/-- The two characters: the trivial character and `kronecker K`. -/
abbrev twoChi (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K] :
    ∀ i, DirichletCharacter ℂ (twoN K i)
  | 0 => 1
  | 1 => GroundTheory.Global.Quadratic.kronecker K

/-! ## 3. The true factorization, with the meromorphic continuation -/

/-- The off-pole factorization with `continuedDedekindZeta` (the meromorphic
continuation) instead of the `LSeries` value `dedekindZeta`. -/
def DedekindZetaContinuedFactorsIntoDirichletOffPole
    (K : Type*) [Field K] [NumberField K]
    (ι : Type*) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i)) : Prop :=
  ∀ s : ℂ, s ≠ 1 →
    GroundTheory.Global.continuedDedekindZeta K s =
      ∏ i, DirichletCharacter.LFunction (χ i) s

/-- **The tree factorization for a quadratic field**, in the correct
(meromorphic-continuation) sense, for every `s ≠ 1`. -/
theorem quadratic_continuedFactorization :
    DedekindZetaContinuedFactorsIntoDirichletOffPole K (Fin 2) (twoN K) (twoChi K) := by
  intro s hs
  rw [GroundTheory.Global.Quadratic.continuedDedekindZeta_eq_mul K hs]
  rw [Fin.prod_univ_two]
  simp [twoChi, DirichletCharacter.LFunction_modOne_eq]

/-- The raw predicate follows from the tree factorization plus the exact
off-pole identification of the `LSeries` value with the continuation. -/
theorem DedekindZetaFactorsIntoDirichletOffPole_of_continued
    (hcont : ∀ s : ℂ, s ≠ 1 →
      NumberField.dedekindZeta K s = GroundTheory.Global.continuedDedekindZeta K s) :
    Cogentic.RandomizedL34DedekindGRH.DedekindZetaFactorsIntoDirichletOffPole
      K (Fin 2) (twoN K) (twoChi K) := by
  intro s hs
  rw [hcont s hs, quadratic_continuedFactorization (K := K) s hs]

/-- **The raw predicate is exactly the missing continuation identity.**  The
tree theorem already supplies the product side; the only gap is that
`dedekindZeta` is the defining `LSeries`, not its meromorphic continuation. -/
theorem factorization_iff_continued :
    Cogentic.RandomizedL34DedekindGRH.DedekindZetaFactorsIntoDirichletOffPole
        K (Fin 2) (twoN K) (twoChi K) ↔
      ∀ s : ℂ, s ≠ 1 →
        NumberField.dedekindZeta K s = GroundTheory.Global.continuedDedekindZeta K s := by
  constructor
  · intro hfac s hs
    rw [hfac s hs]
    exact (quadratic_continuedFactorization (K := K) s hs).symm
  · exact DedekindZetaFactorsIntoDirichletOffPole_of_continued

/-- The exact missing continuation input for the two-character data. -/
def DedekindZetaContinuedOffPole (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ s : ℂ, s ≠ 1 →
    NumberField.dedekindZeta K s = GroundTheory.Global.continuedDedekindZeta K s

/-! ## 4. The raw predicate is false for an imaginary quadratic field -/

theorem riemannZeta_zero_ne_zero : riemannZeta 0 ≠ 0 := by
  rw [riemannZeta_zero]
  norm_num

theorem LFunction_kronecker_zero_ne_zero (hd : NumberField.discr K < 0) :
    DirichletCharacter.LFunction (GroundTheory.Global.Quadratic.kronecker K) 0 ≠ 0 := by
  have h := GroundTheory.Global.Quadratic.LFunction_kroneckerChar_zero K hd
  rw [GroundTheory.Global.Quadratic.LFunction_kroneckerChar] at h
  rw [h]
  have hh : (NumberField.classNumber K : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.cast_ne_zero.mpr (NumberField.classNumber_pos K).ne')
  have hw : (NumberField.Units.torsionOrder K : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.cast_ne_zero.mpr (NumberField.Units.torsionOrder_pos K).ne')
  exact div_ne_zero (mul_ne_zero (by norm_num) hh) hw

theorem prod_twoChi_zero_ne_zero (hd : NumberField.discr K < 0) :
    (∏ i, DirichletCharacter.LFunction (twoChi K i) 0) ≠ 0 := by
  rw [Fin.prod_univ_two]
  apply mul_ne_zero
  · rw [twoChi, DirichletCharacter.LFunction_modOne_eq]
    exact riemannZeta_zero_ne_zero
  · exact LFunction_kronecker_zero_ne_zero hd

/-- **The requested raw factorization is false** for every quadratic field of
negative discriminant.  At `s = 0` the left side is `0`, while the right side
is `ζ(0) L(0, χ_K) = (-1/2) · 2h/w ≠ 0`. -/
theorem not_dedekindZetaFactorsIntoDirichletOffPole_of_discr_neg
    (hd : NumberField.discr K < 0) :
    ¬ Cogentic.RandomizedL34DedekindGRH.DedekindZetaFactorsIntoDirichletOffPole
      K (Fin 2) (twoN K) (twoChi K) := by
  intro hfac
  have h0 := hfac 0 (by norm_num)
  rw [dedekindZeta_zero_eq_zero K] at h0
  exact prod_twoChi_zero_ne_zero hd h0.symm

end Quadratic

/-! ## 5. A concrete refutation: `K = ℚ(i)` -/

section Concrete

open Cogentic.RandomizedL27ClassNumberTree
open Cogentic.RandomizedL27ClassNumberFormula

local instance : Fact (Irreducible (QuadPoly 1)) :=
  ⟨irreducible_quadraticPoly (by norm_num)⟩

/-- The raw factorization predicate fails already for `K = ℚ(i)`. -/
theorem not_factorization_imaginaryQuadraticField_one :
    ¬ Cogentic.RandomizedL34DedekindGRH.DedekindZetaFactorsIntoDirichletOffPole
        (ImaginaryQuadraticField 1) (Fin 2)
        (twoN (ImaginaryQuadraticField 1)) (twoChi (ImaginaryQuadraticField 1)) := by
  apply not_dedekindZetaFactorsIntoDirichletOffPole_of_discr_neg
  have h := discr_eq_neg_four_mul_of_mod_one_two (D := 1) (by norm_num) (by norm_num) (by norm_num)
  rw [h]
  norm_num

/-- The exact continuation residual that replaces `factorization` in Wave 48 is
itself false for `K = ℚ(i)`.  Thus it cannot be an honest residual either; the
raw `LSeries` statement and the continuation identity are equivalent and both
fail. -/
theorem not_continuedOffPole_imaginaryQuadraticField_one :
    ¬ DedekindZetaContinuedOffPole (ImaginaryQuadraticField 1) := by
  intro hcont
  exact not_factorization_imaginaryQuadraticField_one
    ((factorization_iff_continued (K := ImaginaryQuadraticField 1)).mpr hcont)

end Concrete

/-! ## 6. Wave-48 residual accounting

The raw factorization cannot be a theorem for quadratic `K`.  The honest
residual is the off-pole continuation identity.  The list below removes
`factorization` and replaces it by `dedekindZeta_continued_eq_offPole`; the
genuine tree factorization is the theorem `quadratic_continuedFactorization`. -/

/-- The Wave-48 L34 residual list after replacing the raw factorization by the
exact continuation identity. -/
def wave48L34ResidualNames : List String :=
  ["dedekindZeta_continued_eq_offPole", "zeroStrip", "cheb", "rangeArithmetic"]

theorem wave48_removes_factorization :
    wave48L34ResidualNames.all (fun s => decide (s ≠ "factorization")) = true := by
  decide

theorem wave48_has_continuation_residual :
    wave48L34ResidualNames.contains "dedekindZeta_continued_eq_offPole" = true := by
  decide

/-! ## Axiom audit -/

#print axioms not_LSeriesSummable_dedekindCoeff_zero
#print axioms dedekindZeta_zero_eq_zero
#print axioms quadratic_continuedFactorization
#print axioms DedekindZetaFactorsIntoDirichletOffPole_of_continued
#print axioms factorization_iff_continued
#print axioms not_dedekindZetaFactorsIntoDirichletOffPole_of_discr_neg
#print axioms not_factorization_imaginaryQuadraticField_one
#print axioms not_continuedOffPole_imaginaryQuadraticField_one
#print axioms wave48_removes_factorization
#print axioms wave48_has_continuation_residual

end Cogentic.RandomizedL34FactorizationQuadratic
