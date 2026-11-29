import Cogentic.RandomizedL27LOneSiegel
import Cogentic.RandomizedL27HurwitzDefined
import GroundTheory.GlobalFields.TateThesis.Nonvanishing
import GroundTheory.GlobalFields.TateThesis.NonvanishingLandau
import GroundTheory.GlobalFields.TateThesis.NonvanishingPrimes
import GroundTheory.GlobalFields.TateThesis.NonvanishingDivisorSum
import GroundTheory.GlobalFields.TateThesis.PrimeSumBounded
import GroundTheory.GlobalFields.TateThesis.DegreeOneDensity
import GroundTheory.GlobalFields.TateThesis.DegreeOnePrimes
import Development.AutomorphicArithmetic.DedekindLFunctions.LandauTheorems.LFunctionConj
import Development.AutomorphicArithmetic.DedekindLFunctions.LandauTheorems.LandauDichotomy
import Development.AutomorphicArithmetic.DedekindLFunctions.LandauTheorems.ZeroFreeOfRpowWindow
import Development.AutomorphicArithmetic.DedekindLFunctions.LandauTheorems.CharFamilyLFunctionNeZeroOfOneLeRe
import GroundTheory.GlobalFields.AnalyticClassNumber.Quadratic

/-!
# L27: what the pinned `tree` package does and does not give for `L(1, χ_D)`

The L27 Siegel leaf is the uniform lower bound `SiegelLOneLower` of
`Cogentic.RandomizedL27LOneSiegel`, consumed by the `siegelLower` residual of
`Cogentic.RandomizedL27HurwitzDefined`.  This file surveys the analytic number
theory in the pinned `tree` package and records, theorem by theorem, the exact
residual it reaches.

## Summary

The `tree` package contains no Siegel, Brauer–Siegel, Landau–Page, effective
zero-free, or explicit PNT/Chebotarev error theorem.  Aside from the quadratic
class-number formula, which yields only the polynomial loss `c/√|D|`, its
analytic number theory is qualitative: pointwise nonvanishing at `re s ≥ 1`, a
Landau zero-free criterion conditional on an unproved growth hypothesis, and
Dirichlet-density limits without error terms.  Consequently **no theorem in the
package discharges `SiegelLOneLower`**.  The file proves the precise obstruction
for each theorem shape, and also records the exact extra hypothesis that would
make each shape sufficient.

## Table

| `tree` theorem | What it gives for `L(1, χ_D)` | Residual outcome |
| --- | --- | --- |
| `GroundTheory.Global.HeckeCharacter.continuation_ne_zero_of_one_le_re` (`Nonvanishing.lean`) | `G 1 ≠ 0` for a continuation `G` of a Hecke `L`-function, pointwise in the character. | Only `PointwiseLOneNonzero`; insufficient (`pointwise_insufficient`, `pointwise_implies_siegel_false`). |
| `GroundTheory.Global.HeckeCharacter.continuation_ne_zero_of_sq_eq_one` (`NonvanishingLandau.lean`) | Same pointwise nonvanishing, by Landau's positivity argument on divisor sums. | Same: no uniformity in conductor; insufficient. |
| `GroundTheory.Global.HeckeCharacter.one_le_norm_dedekindZeta_pow_mul` (`NonvanishingPrimes.lean`) | The Euler-product inequality `1 ≤ ‖ζ^3 L^4 L(χ²)‖` on `re s > 1`. | Qualitative; gives no lower bound at `s = 1`; insufficient. |
| `GroundTheory.Global.divisorSum_nonneg`, `divisorSumCoeff_nonneg` (`NonvanishingDivisorSum.lean`) | Nonnegativity of the divisor-sum coefficients. | A positivity input to nonvanishing only; no quantitative lower bound; insufficient. |
| `GroundTheory.Global.HeckeCharacter.isBoundedUnder_norm_primeSum` (`PrimeSumBounded.lean`) | `‖Σ_p χ(p)/p^{s}‖` is bounded as `s → 1⁺`. | An upper bound; implies no pole, not a lower bound; insufficient (`boundedPrimeSum_insufficient`). |
| `GroundTheory.Global.hasDirichletDensity_degreeOnePrimes`, `hasDirichletDensity_setOf_splitsCompletely` (`DegreeOneDensity.lean`, `DegreeOnePrimes.lean`) | Dirichlet density `1` (resp. `1/[L:K]`) for degree-one (resp. split) primes. | Leading-term density only, no error/rate and no `L`-value content; insufficient (`leadingTermDensity_arbitrary_deficit`, `density_does_not_bound_L1`). |
| `Deduction.landau_dichotomy` (`LandauTheorems/LandauDichotomy.lean`) | Localizes the zeros in a strip to either a gap or one real exceptional zero. | The value-level analogue is `LandauPageAlternative`, which *would* discharge the residual with positivity (`landauPage_iff_siegel_of_positive`), but the tree supplies no zero-to-value transfer; a fixed-width zero-free family can have values tending to `0` (`fixedWidthZeroFree_insufficient`). |
| `Deduction.zeroFree_of_rpow_window` (`LandauTheorems/ZeroFreeOfRpowWindow.lean`) | `ZeroFree F θ` for every `θ < 1`, *conditional* on an unproved `WindowHyp`/`rpow` growth hypothesis and for a fixed finite character family. | Fixed-width, finite-family zero-freeness; no value bound and no uniformity in conductor; insufficient. |
| `Deduction.LFunction_conj` (`LandauTheorems/LFunctionConj.lean`) | `L(χ⁻¹, \bar s) = \overline{L(χ,s)}`; at `s = 1` and `χ⁻¹ = χ` this makes `L(1,χ)` real. | Reality only; no sign and no uniformity; insufficient. |
| `Deduction.charFamily_LFunction_ne_zero_of_one_le_re` (`LandauTheorems/CharFamilyLFunctionNeZeroOfOneLeRe.lean`) | Pointwise nonvanishing for a finite family of Dirichlet characters on `re s ≥ 1`; a finite infimum gives a positive bound for that one family (`tree_finite_family_lower`). | Only a finite-family bound.  Finite Frobenius support would suffice (`siegel_of_finite_support`) but the support is infinite (`frobeniusSupport_infinite`), so this does not reach `SiegelLOneLower`. |
| `GroundTheory.Global.Quadratic.classNumber_eq_of_discr_neg` (`AnalyticClassNumber/Quadratic.lean`) | The quadratic class-number formula at `s = 1`; with `classNumber ≥ 1` it gives `L(1, χ_K) ≥ 2π/(w_K√|disc_K|)` for imaginary quadratic `K` (`tree_quadratic_LOne_torsionLower`), and `2π/(W√|D|)` under any torsion bound `w_K ≤ W` (`tree_quadratic_LOne_sqrtLower_of_torsionBound`).  With the package's separate `torsionOrder ≤ 2[K:ℚ]² = 8` this is `π/(4√|D|)`. | A genuine quantitative lower bound, but with polynomial loss `√|D|`; insufficient for the constant target (`quadratic_sqrtModulus_insufficient`). |
| Siegel / Brauer–Siegel / Landau–Page / effective zero-free / explicit PNT or Chebotarev error | **Not present in the package.** | The `ε`-loss and `c/log D` forms are proved insufficient in `Cogentic.RandomizedL27LOneSiegel`; this file adds the general unbounded-modulus obstruction `unboundedModulus_insufficient`. |

## Positive bridges

* `siegel_of_finite_support`: pointwise positivity plus *finite* Frobenius
  support implies `SiegelLOneLower`.  This is the exact compactness step; the
  only reason the tree's pointwise nonvanishing does not close the leaf is that
  the support is infinite.
* `landauPage_iff_siegel_of_positive`: a value-level one-exception alternative
  (the value analogue of Landau's dichotomy) is equivalent to the residual in
  the presence of pointwise positivity.
* `siegelLowerResidual_of_siegelLOneLower`: any future value-level Siegel input
  fills the `siegelLower` field of `HurwitzDefinedResiduals`.

No `sorry`, `admit`, `axiom`, or `native_decide` is used, and no loss, count,
or error is set to zero.
-/

namespace Cogentic.RandomizedL27SiegelTree

open Filter Real NumberField IsDedekindDomain
open scoped Topology
open Cogentic.RandomizedL27LOneSiegel
open Cogentic.RandomizedL27Siegel
open Cogentic.RandomizedL27ClassNumber
open Cogentic.RandomizedL27HurwitzDefined

noncomputable section

/-! ## 0. The residual, and the pointwise shadow of qualitative nonvanishing -/

/-- Pointwise nonvanishing at `s = 1`.  This is the *entire* `L`-value content
of a qualitative nonvanishing theorem: it says every value is nonzero, but
gives no uniform positive lower bound. -/
def PointwiseLOneNonzero (L1 : ℤ → ℝ) : Prop :=
  ∀ D : ℤ, IsFrobeniusDiscriminant D → L1 D ≠ 0

/-- Pointwise positivity at `s = 1`, the weakest form that can feed a lower
bound.  The class-number formula supplies it, but it still gives no uniformity. -/
def PointwiseLOnePositive (L1 : ℤ → ℝ) : Prop :=
  ∀ D : ℤ, IsFrobeniusDiscriminant D → 0 < L1 D

theorem pointwiseNonzero_of_pointwisePositive {L1 : ℤ → ℝ}
    (h : PointwiseLOnePositive L1) : PointwiseLOneNonzero L1 :=
  fun D hD => (h D hD).ne'

theorem pointwisePositive_of_siegelLOneLower {L1 : ℤ → ℝ}
    (h : SiegelLOneLower L1) : PointwiseLOnePositive L1 := by
  obtain ⟨c, hc, hbound⟩ := h
  exact fun D hD => lt_of_lt_of_le hc (hbound D hD)

/-- The residual is strictly stronger than the pointwise shadow: the
logarithmically decaying model is positive and nonzero everywhere on the
Frobenius support, yet has no positive uniform lower bound. -/
theorem pointwise_insufficient :
    ∃ L1 : ℤ → ℝ, PointwiseLOnePositive L1 ∧ ¬ SiegelLOneLower L1 :=
  ⟨logDecayModel, fun _ hD => logDecayModel_pos hD, logDecayModel_not_constant⟩

/-- The same model has an actual exceptional sequence, so pointwise positivity
is also insufficient for `NoExceptionalLOneSequence`. -/
theorem pointwise_insufficient_noExceptional :
    ∃ L1 : ℤ → ℝ, PointwiseLOnePositive L1 ∧ ¬ NoExceptionalLOneSequence L1 := by
  refine ⟨logDecayModel, fun D hD => logDecayModel_pos hD, ?_⟩
  intro hno
  exact logDecayModel_not_constant
    (siegelLOneLower_of_noExceptional (fun D hD => logDecayModel_pos hD) hno)

/-- No implication from the pointwise shadow to the residual can hold. -/
theorem pointwise_implies_siegel_false :
    ¬ (∀ L1 : ℤ → ℝ, PointwiseLOnePositive L1 → SiegelLOneLower L1) := by
  intro h
  exact logDecayModel_not_constant (h logDecayModel fun D hD => logDecayModel_pos hD)

/-! ## 1. The exact compactness step: finite support would suffice -/

/-- **Pointwise positivity plus finite Frobenius support gives the residual.**
The finite minimum of the positive values is the constant.  This isolates the
only missing ingredient of the tree's pointwise theorems: not positivity, but
finiteness/uniformity. -/
theorem siegel_of_finite_support {L1 : ℤ → ℝ} {S : Finset ℤ}
    (hS : ∀ D : ℤ, IsFrobeniusDiscriminant D → D ∈ S)
    (hpos : PointwiseLOnePositive L1) : SiegelLOneLower L1 := by
  classical
  have h4 : IsFrobeniusDiscriminant (4 * (1 : ℤ)) :=
    isFrobeniusDiscriminant_four_mul 1 one_pos
  let T : Finset ℤ := S.filter (fun D => IsFrobeniusDiscriminant D)
  have hTne : T.Nonempty := by
    refine ⟨4 * (1 : ℤ), ?_⟩
    exact Finset.mem_filter.mpr ⟨hS _ h4, h4⟩
  refine ⟨T.inf' hTne L1, ?_, ?_⟩
  · exact (Finset.lt_inf'_iff hTne).2 fun D hD =>
      hpos D (Finset.mem_filter.mp hD).2
  · intro D hD
    exact Finset.inf'_le L1 (Finset.mem_filter.mpr ⟨hS D hD, hD⟩)

/-- The Frobenius discriminants `4(n+1)` are pairwise distinct. -/
theorem frobeniusSupport_infinite :
    Set.Infinite {D : ℤ | IsFrobeniusDiscriminant D} := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 4 * ((n : ℤ) + 1)) ?_ ?_
  · intro a b hab
    have h' : (a : ℤ) + 1 = (b : ℤ) + 1 :=
      mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) hab
    have h'' : (a : ℤ) = (b : ℤ) := by omega
    exact_mod_cast h''
  · intro n
    have h := isFrobeniusDiscriminant_four_mul (n + 1) (by omega)
    simpa [Nat.cast_add, Nat.cast_one, mul_add] using h

/-- There is no finite Finset containing every Frobenius discriminant.  Thus
the finite-support compactness route of `siegel_of_finite_support` is not
available to the tree's pointwise nonvanishing theorems. -/
theorem frobeniusSupport_not_finite :
    ¬ ∃ S : Finset ℤ, ∀ D : ℤ, IsFrobeniusDiscriminant D → D ∈ S := by
  rintro ⟨S, hS⟩
  exact frobeniusSupport_infinite (S.finite_toSet.subset hS)

/-! ## 2. The tree's qualitative nonvanishing, and why it stops at pointwise -/

/-- A `CharFamily` has a finite index type.  This is the structural reason its
nonvanishing/zero-free conclusions cannot be uniform over the infinite
Frobenius support. -/
theorem tree_charFamily_finite_index (F : Deduction.CharFamily) : Finite F.ι :=
  Finite.of_fintype F.ι

/-- The tree's finite-family nonvanishing theorem, in the exact form used here:
every character in a `CharFamily` has nonzero `L`-value at `1`. -/
theorem tree_charFamily_LFunction_ne_zero
    (F : Deduction.CharFamily) (i : F.ι) :
    DirichletCharacter.LFunction (F.χ i) 1 ≠ 0 :=
  Deduction.charFamily_LFunction_ne_zero_of_one_le_re F i 1 le_rfl

/-- **The strongest positive statement the tree's finite-family nonvanishing
gives:** a positive lower bound for the finitely many values in one
`CharFamily`.  No continuity is needed: a finite infimum of positive norms is
positive.  The failure of the residual is exactly the passage from this finite
index type to the infinite Frobenius support. -/
theorem tree_finite_family_lower (F : Deduction.CharFamily) :
    ∃ c : ℝ, 0 < c ∧ ∀ i : F.ι,
      c ≤ ‖DirichletCharacter.LFunction (F.χ i) 1‖ := by
  classical
  rcases isEmpty_or_nonempty F.ι with hem | hne
  · exact ⟨1, one_pos, fun i => (hem.false i).elim⟩
  · have hne' : (Finset.univ : Finset F.ι).Nonempty :=
      hne.elim fun i => ⟨i, Finset.mem_univ i⟩
    let g : F.ι → ℝ := fun i => ‖DirichletCharacter.LFunction (F.χ i) 1‖
    have hg : ∀ i, 0 < g i :=
      fun i => norm_pos_iff.mpr (tree_charFamily_LFunction_ne_zero F i)
    refine ⟨Finset.univ.inf' hne' g, ?_, ?_⟩
    · exact (Finset.lt_inf'_iff hne').2 fun i _ => hg i
    · intro i
      exact Finset.inf'_le g (Finset.mem_univ i)

/-- The tree's zero-free conclusion contains only pointwise nonvanishing at
`1` for each character of the family. -/
theorem tree_zeroFree_gives_pointwise (F : Deduction.CharFamily) {θ : ℝ}
    (hθ : θ < 1) (h : Deduction.ZeroFree F θ) (i : F.ι) :
    DirichletCharacter.LFunction (F.χ i) 1 ≠ 0 :=
  h i 1 (by simpa using hθ)

/-- The Hecke-character nonvanishing theorem of `Nonvanishing.lean`, restated
with the continuation and the value at `1` exposed. -/
theorem tree_hecke_continuation_ne_zero {K : Type*} [Field K] [NumberField K]
    (χ : GroundTheory.Global.HeckeCharacter K)
    (hχ : ¬ ∃ τ : ℝ, ∀ x : GroundTheory.Global.IdeleGroup K,
      (χ.toIdele x : ℂ) = ((GroundTheory.Global.IdeleGroup.ideleModule K x : ℝ) : ℂ) ^
        ((τ : ℂ) * Complex.I))
    {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hGL : ∀ s : ℂ, 1 < s.re → G s = χ.LFunction s) :
    G 1 ≠ 0 :=
  GroundTheory.Global.HeckeCharacter.continuation_ne_zero_of_one_le_re
    χ hχ hG hGL (s := 1) le_rfl

/-- The Landau-positivity form of nonvanishing from
`NonvanishingLandau.lean`. -/
theorem tree_continuation_ne_zero_of_sq_eq_one {K : Type*} [Field K] [NumberField K]
    (χ : GroundTheory.Global.HeckeCharacter K) (t : ℝ)
    (hsq : ∀ x : GroundTheory.Global.IdeleGroup K,
      ((χ.toIdele x : ℂ) *
        ((GroundTheory.Global.IdeleGroup.ideleModule K x : ℝ) : ℂ) ^
          ((t : ℂ) * Complex.I)) ^ 2 = 1)
    {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hGL : ∀ s : ℂ, 1 < s.re → G s = χ.LFunction s) :
    G (1 + t * Complex.I) ≠ 0 :=
  GroundTheory.Global.HeckeCharacter.continuation_ne_zero_of_sq_eq_one
    χ t hsq hG hGL

/-- The Euler-product inequality of `NonvanishingPrimes.lean`. -/
theorem tree_one_le_norm_dedekindZeta_pow_mul {K : Type*} [Field K] [NumberField K]
    (χ : GroundTheory.Global.HeckeCharacter K) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖dedekindZeta K σ ^ 3 * χ.LFunction (σ + t * Complex.I) ^ 4 *
      (χ ^ 2).LFunction (σ + 2 * t * Complex.I)‖ :=
  GroundTheory.Global.HeckeCharacter.one_le_norm_dedekindZeta_pow_mul χ hσ t

/-- The nonnegativity of divisor sums from `NonvanishingDivisorSum.lean`. -/
theorem tree_divisorSum_nonneg {K : Type*} [Field K] [NumberField K]
    {ψ : Ideal (𝓞 K) → ℝ}
    (hψ : ∀ A B, ψ (A * B) = ψ A * ψ B)
    (hψ1 : ψ ⊤ = 1) (hψb : ∀ A, |ψ A| ≤ 1) (I : Ideal (𝓞 K)) :
    0 ≤ GroundTheory.Global.divisorSum ψ I :=
  GroundTheory.Global.divisorSum_nonneg hψ hψ1 hψb I

/-- The bounded prime sum of `PrimeSumBounded.lean`, in the finite-order
character case in which it is stated. -/
theorem tree_primeSum_bounded {K : Type*} [Field K] [NumberField K]
    (χ : GroundTheory.Global.HeckeCharacter K) {n : ℕ} (hn : n ≠ 0)
    (hχn : χ ^ n = 1) (hχ : χ ≠ 1) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] (1 : ℝ)) (fun s => ‖χ.primeSum s‖) :=
  GroundTheory.Global.HeckeCharacter.isBoundedUnder_norm_primeSum_of_pow_eq_one
    χ hn hχn hχ

/-- Conjugate symmetry of Dirichlet `L`-functions, from `LFunctionConj.lean`. -/
theorem tree_LFunction_conj {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (s : ℂ) :
    DirichletCharacter.LFunction χ⁻¹ ((starRingEnd ℂ) s) =
      (starRingEnd ℂ) (DirichletCharacter.LFunction χ s) :=
  Deduction.LFunction_conj χ s

/-- At `s = 1`, conjugate symmetry makes the value of a self-inverse (real)
character real.  This is the only consequence of `LFunctionConj` for the
`L`-one leaf. -/
theorem tree_LFunction_one_real_of_self_inv {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ⁻¹ = χ) :
    (DirichletCharacter.LFunction χ 1).im = 0 := by
  have h := Deduction.LFunction_conj χ 1
  simp only [map_one] at h
  rw [hχ] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- The tree's pointwise nonvanishing is compatible with the failure of the
residual: the log-decay model has every value positive but no uniform lower
bound.  This is the precise sense in which `Nonvanishing*` is insufficient. -/
theorem tree_pointwise_shape_insufficient :
    ∃ L1 : ℤ → ℝ,
      (∀ D : ℤ, IsFrobeniusDiscriminant D → L1 D ≠ 0) ∧
      ¬ SiegelLOneLower L1 :=
  ⟨logDecayModel, fun _ hD => (logDecayModel_pos hD).ne', logDecayModel_not_constant⟩

/-! ## 3. Bounded prime sums are an upper bound, not a lower bound -/

/-- `PrimeSumBounded.lean` proves that `‖Σ_p χ(p)/p^s‖` is bounded as
`s → 1⁺`.  Boundedness is an upper bound; it is compatible with the residual
failing.  The witness below is the identically zero prime sum. -/
theorem boundedPrimeSum_insufficient :
    ∃ (primeSum : ℝ → ℂ) (L1 : ℤ → ℝ),
      IsBoundedUnder (· ≤ ·) (𝓝[>] (1 : ℝ)) (fun s => ‖primeSum s‖) ∧
      PointwiseLOnePositive L1 ∧ ¬ SiegelLOneLower L1 :=
  ⟨fun _ => 0, logDecayModel,
    isBoundedUnder_const,
    fun _ hD => logDecayModel_pos hD,
    logDecayModel_not_constant⟩

/-! ## 4. Leading-term density without an error term -/

/-- The `x / log x` leading-term shape of a prime-counting asymptotic. -/
def LeadingTermDensity (N : ℝ → ℝ) (δ : ℝ) : Prop :=
  Tendsto (fun x : ℝ => N x / (x / Real.log x)) atTop (𝓝 δ)

/-- **A leading-term asymptotic imposes no rate.**  For any prescribed positive
relative deficit `r x → 0`, there is a counting function with density `1` whose
value is *exactly* `(1 - r x)` times the main term at every `x`.  Hence the
density conclusion alone cannot supply an effective error term or a threshold. -/
theorem leadingTermDensity_arbitrary_deficit
    (r : ℝ → ℝ) (_hrpos : ∀ x : ℝ, 0 < r x) (_hrlt : ∀ x : ℝ, r x < 1)
    (hrt : Tendsto r atTop (𝓝 0)) :
    ∃ N : ℝ → ℝ, LeadingTermDensity N 1 ∧
      ∀ x : ℝ, N x = (1 - r x) * (x / Real.log x) := by
  refine ⟨fun x => (1 - r x) * (x / Real.log x), ?_, fun x => rfl⟩
  have heq : (fun x : ℝ => (1 - r x) * (x / Real.log x) / (x / Real.log x))
      =ᶠ[atTop] fun x : ℝ => 1 - r x := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hlog : Real.log x ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
    have hxdiv : x / Real.log x ≠ 0 := div_ne_zero (by linarith) hlog
    field_simp
  have h1 : Tendsto (fun x : ℝ => 1 - r x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub hrt)
  exact h1.congr' heq.symm

/-- The tree's degree-one density theorem (with its full field hypotheses). -/
theorem tree_degreeOnePrimes_density {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] :
    NumberField.Set.HasDirichletDensity (GroundTheory.Global.degreeOnePrimes K L) 1 :=
  GroundTheory.Global.hasDirichletDensity_degreeOnePrimes K L

/-- The tree's Chebotarev split-prime density theorem: the set of primes
splitting completely has Dirichlet density `1/[L:K]`.  This is again a
leading-term density statement with no error term. -/
theorem tree_splitsCompletely_density {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    NumberField.Set.HasDirichletDensity
      {v : HeightOneSpectrum (𝓞 K) | GroundTheory.Global.SplitsCompletely L v}
      (1 / (Module.finrank K L : ℝ)) :=
  GroundTheory.Global.hasDirichletDensity_setOf_splitsCompletely K L

/-- **Dirichlet density cannot imply the residual uniformly in `L1`.**  The
density statement does not mention the `L`-values at all, so any derivation of
`SiegelLOneLower` from it alone would have to work for every `L1`; the
log-decay model refutes that.  A genuine bridge needs the (unformalised)
explicit formula with an effective error term. -/
theorem density_does_not_bound_L1 {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] :
    ¬ (∀ L1 : ℤ → ℝ,
        NumberField.Set.HasDirichletDensity (GroundTheory.Global.degreeOnePrimes K L) 1 →
          SiegelLOneLower L1) := by
  intro h
  exact logDecayModel_not_constant
    (h logDecayModel (tree_degreeOnePrimes_density (K := K) (L := L)))

/-- Positivity does not repair the density gap: even adding the pointwise
positivity supplied by the class-number formula, density alone does not imply
the residual. -/
theorem density_and_positivity_insufficient {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] :
    ¬ (∀ L1 : ℤ → ℝ, PointwiseLOnePositive L1 →
        NumberField.Set.HasDirichletDensity (GroundTheory.Global.degreeOnePrimes K L) 1 →
          SiegelLOneLower L1) := by
  intro h
  exact logDecayModel_not_constant
    (h logDecayModel (fun D hD => logDecayModel_pos hD)
      (tree_degreeOnePrimes_density (K := K) (L := L)))

/-- The tree's density theorem and the failure of the residual hold
simultaneously, on the same Frobenius support.  This records that density is
not even a statement about `L`-values. -/
theorem tree_density_and_residual_failure {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] :
    NumberField.Set.HasDirichletDensity (GroundTheory.Global.degreeOnePrimes K L) 1 ∧
      ¬ SiegelLOneLower logDecayModel :=
  ⟨tree_degreeOnePrimes_density (K := K) (L := L), logDecayModel_not_constant⟩

/-! ## 5. Landau's dichotomy: the right shape, but no zero-to-value transfer -/

/-- Landau's dichotomy from `LandauTheorems/LandauDichotomy.lean`: in a strip,
the zeros are either separated from `σ` or concentrated in a single real
exceptional zero. -/
theorem tree_landau_dichotomy {Z : Set ℂ}
    (hiso : ∀ z : ℂ, 0 < z.re → ∀ᶠ w in 𝓝[≠] z, w ∉ Z)
    {σ θ : ℝ} (hle : ∀ ρ ∈ Z, ρ.re < σ) (hθ : 0 < θ) (hθσ : θ < σ)
    {ρ₀ : ℂ} (h₀ : ρ₀ ∈ Z) (hρ₀ : θ < ρ₀.re) :
    (∃ D : ℝ, D ≤ σ - θ ∧ (∀ w ∈ Z, w ∉ Metric.ball (σ : ℂ) D) ∧
      ∃ ρ₁ ∈ Z, σ - ρ₁.re < D) ∨
    (∃ β : ℝ, (β : ℂ) ∈ Z ∧ θ < β ∧ ∃ r : ℝ, σ - β < r ∧ r ≤ σ - θ ∧
      ∀ w ∈ Z, w ∈ Metric.ball (σ : ℂ) r → w = β) :=
  Deduction.landau_dichotomy hiso hle hθ hθσ h₀ hρ₀

/-- The value-level analogue of Landau's dichotomy (a single exceptional
discriminant, uniform bound away from it) is exactly `LandauPageAlternative`.
With pointwise positivity it is equivalent to the residual.  Thus *if* the
tree's zero dichotomy could be lifted to values, it would discharge the leaf. -/
theorem landauPage_iff_siegel_of_positive {L1 : ℤ → ℝ}
    (hpos : PointwiseLOnePositive L1) :
    LandauPageAlternative L1 ↔ SiegelLOneLower L1 :=
  landauPageAlternative_iff_siegelLOneLower hpos

/-- A full zero-free half-plane (`Z = ∅` is the strongest possible zero-set
statement) plus pointwise positivity does not give the value-level one-exception
alternative.  The missing ingredient is a *quantitative* zero-to-value transfer,
not the existence of at most one exceptional zero. -/
theorem zeroFreeShape_not_landauPage :
    ∃ (Z : Set ℂ) (L1 : ℤ → ℝ),
      (∀ z ∈ Z, z.re < 1) ∧ PointwiseLOnePositive L1 ∧
        ¬ LandauPageAlternative L1 := by
  refine ⟨∅, logDecayModel, by simp, fun D hD => logDecayModel_pos hD, ?_⟩
  intro hLP
  have hpos : PointwiseLOnePositive logDecayModel := fun D hD => logDecayModel_pos hD
  exact logDecayModel_not_constant
    ((landauPage_iff_siegel_of_positive (L1 := logDecayModel) hpos).mp hLP)

/-- A zero-free right half-plane. -/
def ZeroFreeAbove (f : ℂ → ℂ) (θ : ℝ) : Prop :=
  ∀ s : ℂ, θ < s.re → f s ≠ 0

/-- **Even a fixed-width zero-free region does not bound the value at `1`.**
For every `θ < 1` there is a family of entire, zero-free-in-`{re > θ}` functions
whose values at `1` are positive and tend to `0`.  The witness is
`exp (((s - θ)/(1 - θ)) * log δ_n)` with `δ_n = 1/(n+1)`.  What rules this out
for genuine `L`-functions is the Euler product, functional equation and growth,
none of which is quantified by the tree's zero-free statements. -/
theorem fixedWidthZeroFree_insufficient (θ : ℝ) (hθ : θ < 1) :
    ∃ (f : ℕ → ℂ → ℂ) (L1 : ℕ → ℝ),
      (∀ n, ZeroFreeAbove (f n) θ) ∧
      (∀ n, 0 < L1 n) ∧
      Tendsto L1 atTop (𝓝 0) ∧
      (∀ n, f n 1 = (L1 n : ℂ)) := by
  let L1 : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let f : ℕ → ℂ → ℂ := fun n s =>
    Complex.exp (((s - (θ : ℂ)) / (((1 - θ : ℝ) : ℂ))) * (Real.log (L1 n) : ℂ))
  have hL1pos : ∀ n, 0 < L1 n := by
    intro n
    unfold L1
    positivity
  have hL1tend : Tendsto L1 atTop (𝓝 0) := by
    simpa [L1] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hden : ((1 - θ : ℝ) : ℂ) ≠ 0 := by
    have : (1 - θ : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  refine ⟨f, L1, ?_, hL1pos, hL1tend, ?_⟩
  · intro n s hs
    exact Complex.exp_ne_zero _
  · intro n
    have harg : ((1 : ℂ) - (θ : ℂ)) = ((1 - θ : ℝ) : ℂ) := by
      push_cast
      ring
    have hratio : ((1 : ℂ) - (θ : ℂ)) / ((1 - θ : ℝ) : ℂ) = 1 := by
      rw [harg, div_self hden]
    calc
      f n 1 = Complex.exp ((((1 : ℂ) - (θ : ℂ)) / ((1 - θ : ℝ) : ℂ)) *
          (Real.log (L1 n) : ℂ)) := rfl
      _ = Complex.exp (Real.log (L1 n) : ℂ) := by rw [hratio, one_mul]
      _ = (L1 n : ℂ) := by
        rw [← Complex.ofReal_exp, Real.exp_log (hL1pos n)]

/-- The tree's conditional zero-free theorem, restated: any `θ < 1` follows
from the unproved `rpow` window hypothesis on `Gm`.  The conclusion is a
fixed-width zero-free statement for a fixed finite `CharFamily`, and by
`fixedWidthZeroFree_insufficient` it cannot by itself bound the value at `1`. -/
theorem tree_zeroFree_of_rpow_window (F : Deduction.CharFamily)
    {θ δ C : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hδ : 0 < δ)
    (h : ∀ Y₀ : ℝ, ∃ Y : ℝ, Y₀ ≤ Y ∧
      ∀ y ∈ Set.Icc Y (Y ^ (1 + δ)), Deduction.Gm F y ≤ C * y ^ θ) :
    Deduction.ZeroFree F θ :=
  Deduction.zeroFree_of_rpow_window F hθ0 hθ1 hδ h

/-! ## 6. The one genuine quantitative bound in the package: quadratic class numbers -/

/-- **The quadratic class-number formula gives a genuine, but only polynomial,
lower bound.**  For an imaginary quadratic field `K`,
`L(1, χ_K) ≥ 2π / (w_K √|disc_K|)`, where `w_K` is the number of roots of unity
(`torsionOrder K`).  The ingredients are the tree's
`Quadratic.classNumber_eq_of_discr_neg` (the class-number formula at `s = 1`)
and Mathlib's `classNumber_pos`.  Since `w_K ≤ 8` for a quadratic field, this is
a bound with polynomial loss `√|D|`; it is still far from the constant required
by L27. -/
theorem tree_quadratic_LOne_torsionLower (K : Type) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] (hd : discr K < 0) :
    2 * Real.pi /
        ((NumberField.Units.torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)|) ≤
      (DirichletCharacter.LFunction (GroundTheory.Global.Quadratic.kronecker K) 1).re := by
  let L : ℝ :=
    (DirichletCharacter.LFunction (GroundTheory.Global.Quadratic.kronecker K) 1).re
  have hpos := GroundTheory.Global.Quadratic.LFunction_kronecker_one_pos K
  have hLpos : 0 < L := hpos.1
  have hLc : DirichletCharacter.LFunction (GroundTheory.Global.Quadratic.kronecker K) 1 =
      (L : ℂ) := by
    apply Complex.ext
    · simp [L]
    · simpa [L] using hpos.2
  have hformula := GroundTheory.Global.Quadratic.classNumber_eq_of_discr_neg K hd
  have hformula' : (classNumber K : ℂ) =
      (((NumberField.Units.torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)| * L /
        (2 * Real.pi)) : ℂ) := by
    rw [hformula, hLc]
    push_cast
    ring
  have hrealEq : (classNumber K : ℝ) =
      (NumberField.Units.torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)| * L /
        (2 * Real.pi) := by
    rw [← Complex.ofReal_inj]
    simpa using hformula'
  have hclass : (1 : ℝ) ≤ (classNumber K : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (NumberField.classNumber_pos K)
  have hsqrt : 0 < Real.sqrt |(discr K : ℝ)| := by
    have hD : (discr K : ℝ) ≠ 0 := by
      exact_mod_cast NumberField.discr_ne_zero K
    exact Real.sqrt_pos.mpr (abs_pos.mpr hD)
  have hwpos : 0 < (NumberField.Units.torsionOrder K : ℝ) := by
    exact_mod_cast NumberField.Units.torsionOrder_pos K
  have hlow : 2 * Real.pi ≤
      (NumberField.Units.torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)| * L := by
    have h2π : 0 < 2 * Real.pi := by positivity
    have hge : (1 : ℝ) ≤
        (NumberField.Units.torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)| * L /
          (2 * Real.pi) := by
      rw [← hrealEq]
      exact hclass
    have := (le_div_iff₀ h2π).mp hge
    simpa using this
  have hL : 2 * Real.pi /
      ((NumberField.Units.torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)|) ≤ L := by
    have hden : 0 < (NumberField.Units.torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)| :=
      mul_pos hwpos hsqrt
    rw [div_le_iff₀ hden]
    nlinarith [hlow]
  exact hL

/-- A torsion bound `w_K ≤ W` turns the previous theorem into an explicit
`2π / (W √|D|)` lower bound.  The tree's separate torsion bound
`torsionOrder ≤ 2 · [K:ℚ]^2` gives `W = 8` for a quadratic field. -/
theorem tree_quadratic_LOne_sqrtLower_of_torsionBound (K : Type) [Field K]
    [NumberField K] [Algebra.IsQuadraticExtension ℚ K] (hd : discr K < 0)
    {W : ℝ} (hw : (NumberField.Units.torsionOrder K : ℝ) ≤ W) :
    2 * Real.pi / (W * Real.sqrt |(discr K : ℝ)|) ≤
      (DirichletCharacter.LFunction (GroundTheory.Global.Quadratic.kronecker K) 1).re := by
  have hsqrt : 0 < Real.sqrt |(discr K : ℝ)| := by
    have hD : (discr K : ℝ) ≠ 0 := by
      exact_mod_cast NumberField.discr_ne_zero K
    exact Real.sqrt_pos.mpr (abs_pos.mpr hD)
  have hwpos : 0 < (NumberField.Units.torsionOrder K : ℝ) := by
    exact_mod_cast NumberField.Units.torsionOrder_pos K
  have h1 : 2 * Real.pi / (W * Real.sqrt |(discr K : ℝ)|) ≤
      2 * Real.pi /
        ((NumberField.Units.torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)|) :=
    div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (mul_pos hwpos hsqrt) (mul_le_mul_of_nonneg_right hw hsqrt.le)
  exact h1.trans (tree_quadratic_LOne_torsionLower K hd)

/-! ## 7. Unbounded denominators cannot be sufficient -/

/-- A lower bound with an explicit positive denominator `f D`.  The `ε`-loss
form has `f D = D^ε`, the Brauer–Siegel form has `f D = log (D+2)`. -/
def LOneLowerWithModulus (L1 : ℤ → ℝ) (f : ℤ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ D : ℤ, IsFrobeniusDiscriminant D → c / f D ≤ L1 D

/-- **Any unbounded denominator is insufficient.**  If `f` is positive on the
Frobenius support and unbounded there, then `D ↦ 1 / f D` satisfies the
modulus bound with constant `1` but has no positive uniform lower bound.  This
is the general form of the `ε`-loss and Brauer–Siegel obstructions: a loss that
grows without bound cannot be upgraded to a positive constant. -/
theorem unboundedModulus_insufficient (f : ℤ → ℝ)
    (hfpos : ∀ D : ℤ, IsFrobeniusDiscriminant D → 0 < f D)
    (hfunb : ∀ B : ℝ, ∃ D : ℤ, IsFrobeniusDiscriminant D ∧ B < f D) :
    ∃ L1 : ℤ → ℝ, LOneLowerWithModulus L1 f ∧ ¬ SiegelLOneLower L1 := by
  let L1 : ℤ → ℝ := fun D => 1 / f D
  have hmod : LOneLowerWithModulus L1 f := by
    refine ⟨1, one_pos, ?_⟩
    intro D _
    rfl
  refine ⟨L1, hmod, ?_⟩
  rintro ⟨c, hc, hbound⟩
  obtain ⟨D, hD, hfD⟩ := hfunb (1 / c)
  have hlt : L1 D < c := by
    unfold L1
    rw [div_lt_iff₀ (hfpos D hD)]
    have hmul := mul_lt_mul_of_pos_left hfD hc
    have hc' : c * (1 / c) = 1 := by field_simp
    linarith
  have hle := hbound D hD
  linarith

/-- The logarithmic modulus is unbounded, so even the Brauer–Siegel shape is
insufficient.  This re-derives `brauerSiegelLOneLower_not_imply_noExceptional`
from the general unbounded-modulus obstruction. -/
theorem logModulus_insufficient :
    ∃ L1 : ℤ → ℝ,
      LOneLowerWithModulus L1 (fun D => Real.log ((D : ℝ) + 2)) ∧
      ¬ SiegelLOneLower L1 := by
  refine unboundedModulus_insufficient (fun D => Real.log ((D : ℝ) + 2)) ?_ ?_
  · intro D hD
    have hD1 := isFrobeniusDiscriminant_one_le hD
    have hD1R : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
    exact Real.log_pos (by linarith)
  · intro B
    obtain ⟨p, hp⟩ := exists_nat_gt (Real.exp B)
    have hp0 : 0 < p := by
      have hexp : (0 : ℝ) < Real.exp B := Real.exp_pos _
      have hpR : (0 : ℝ) < (p : ℝ) := lt_trans hexp hp
      exact_mod_cast hpR
    refine ⟨4 * (p : ℤ), isFrobeniusDiscriminant_four_mul p hp0, ?_⟩
    rw [cast_four_mul]
    have hpR : Real.exp B < (p : ℝ) := hp
    have harg : Real.exp B < ((4 : ℝ) * (p : ℝ)) + 2 := by
      nlinarith [Real.exp_pos B]
    calc B = Real.log (Real.exp B) := by rw [Real.log_exp]
      _ < Real.log (((4 : ℝ) * (p : ℝ)) + 2) :=
        Real.log_lt_log (Real.exp_pos B) harg

/-- A bounded denominator is harmless: if `f` is bounded above on the Frobenius
support, the modulus bound implies the constant bound.  This contrasts with
`unboundedModulus_insufficient`. -/
theorem siegel_of_boundedModulus {L1 : ℤ → ℝ} {f : ℤ → ℝ} {B : ℝ}
    (hB : 0 < B)
    (hfB : ∀ D : ℤ, IsFrobeniusDiscriminant D → f D ≤ B)
    (hfpos : ∀ D : ℤ, IsFrobeniusDiscriminant D → 0 < f D)
    (h : LOneLowerWithModulus L1 f) : SiegelLOneLower L1 := by
  obtain ⟨c, hc, hbound⟩ := h
  refine ⟨c / B, div_pos hc hB, ?_⟩
  intro D hD
  have hle : c / B ≤ c / f D :=
    div_le_div_of_nonneg_left hc.le (hfpos D hD) (hfB D hD)
  exact hle.trans (hbound D hD)

/-- The quadratic class-number bound is still insufficient for the constant
target: the denominator `√|D|` is unbounded.  This is the general
`unboundedModulus_insufficient` obstruction applied to the actual shape of the
bound available in the package. -/
theorem quadratic_sqrtModulus_insufficient :
    ∃ L1 : ℤ → ℝ,
      LOneLowerWithModulus L1 (fun D => Real.sqrt (D : ℝ)) ∧
      ¬ SiegelLOneLower L1 := by
  refine unboundedModulus_insufficient (fun D => Real.sqrt (D : ℝ)) ?_ ?_
  · intro D hD
    have hDpos : (0 : ℝ) < (D : ℝ) := by
      exact_mod_cast isFrobeniusDiscriminant_pos hD
    exact Real.sqrt_pos.mpr hDpos
  · intro B
    obtain ⟨p, hp⟩ := exists_nat_gt (max B 0 ^ 2 + 1)
    have hp0 : 0 < p := by
      have h0 : (0 : ℝ) ≤ max B 0 ^ 2 := sq_nonneg _
      have hpR : (0 : ℝ) < (p : ℝ) := by
        have : (0 : ℝ) < max B 0 ^ 2 + 1 := by linarith
        exact lt_trans this hp
      exact_mod_cast hpR
    refine ⟨4 * (p : ℤ), isFrobeniusDiscriminant_four_mul p hp0, ?_⟩
    rw [cast_four_mul]
    have hpR : max B 0 ^ 2 + 1 < (p : ℝ) := hp
    have hpmax : max B 0 < Real.sqrt (p : ℝ) := by
      have hmax_nonneg : 0 ≤ max B 0 := le_max_right _ _
      have hmax_sq : max B 0 ^ 2 < (p : ℝ) := by linarith
      rw [← Real.sqrt_sq hmax_nonneg]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hmax_sq
    have hp1 : (0 : ℝ) < (p : ℝ) := by
      have h0 : (0 : ℝ) ≤ max B 0 ^ 2 := sq_nonneg _
      linarith
    have hBlt : B < Real.sqrt (p : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) hpmax
    have hB : B < Real.sqrt (4 * (p : ℝ)) := by
      have h4 : Real.sqrt (4 * (p : ℝ)) = 2 * Real.sqrt (p : ℝ) := by
        rw [show (4 * (p : ℝ)) = 2 ^ 2 * (p : ℝ) by ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num)]
      rw [h4]
      nlinarith [Real.sqrt_pos.mpr hp1]
    simpa using hB

/-! ## 8. Filling the `siegelLower` residual -/

/-- A Siegel input fills the `SiegelLowerResidual` of
`Cogentic.RandomizedL27HurwitzDefined`. -/
theorem siegelLowerResidual_of_siegelLOneLower {L1 : ℤ → ℝ}
    (h : SiegelLOneLower L1) : Nonempty (SiegelLowerResidual L1) := by
  obtain ⟨c, hc, hbound⟩ := h
  exact ⟨⟨c, hc, hbound⟩⟩

/-- Conversely, a `SiegelLowerResidual` is exactly a Siegel input. -/
theorem siegelLOneLower_of_siegelLowerResidual {L1 : ℤ → ℝ}
    (R : SiegelLowerResidual L1) : SiegelLOneLower L1 :=
  ⟨R.l, R.l_pos, R.l_one_lower⟩

/-- The residual is filled exactly when a value-level one-exception alternative
is available. -/
theorem siegelLowerResidual_of_landauPage {L1 : ℤ → ℝ}
    (hLP : LandauPageAlternative L1) (hpos : PointwiseLOnePositive L1) :
    Nonempty (SiegelLowerResidual L1) :=
  siegelLowerResidual_of_siegelLOneLower
    ((landauPage_iff_siegel_of_positive hpos).mp hLP)

/-! ## Axiom audit -/

#print axioms pointwiseNonzero_of_pointwisePositive
#print axioms pointwisePositive_of_siegelLOneLower
#print axioms pointwise_insufficient
#print axioms pointwise_insufficient_noExceptional
#print axioms pointwise_implies_siegel_false
#print axioms siegel_of_finite_support
#print axioms frobeniusSupport_infinite
#print axioms frobeniusSupport_not_finite
#print axioms tree_charFamily_finite_index
#print axioms tree_charFamily_LFunction_ne_zero
#print axioms tree_finite_family_lower
#print axioms tree_zeroFree_gives_pointwise
#print axioms tree_hecke_continuation_ne_zero
#print axioms tree_continuation_ne_zero_of_sq_eq_one
#print axioms tree_one_le_norm_dedekindZeta_pow_mul
#print axioms tree_divisorSum_nonneg
#print axioms tree_primeSum_bounded
#print axioms tree_landau_dichotomy
#print axioms tree_LFunction_conj
#print axioms tree_LFunction_one_real_of_self_inv
#print axioms tree_pointwise_shape_insufficient
#print axioms boundedPrimeSum_insufficient
#print axioms leadingTermDensity_arbitrary_deficit
#print axioms tree_degreeOnePrimes_density
#print axioms tree_splitsCompletely_density
#print axioms density_does_not_bound_L1
#print axioms density_and_positivity_insufficient
#print axioms tree_density_and_residual_failure
#print axioms landauPage_iff_siegel_of_positive
#print axioms zeroFreeShape_not_landauPage
#print axioms fixedWidthZeroFree_insufficient
#print axioms tree_zeroFree_of_rpow_window
#print axioms LOneLowerWithModulus
#print axioms tree_quadratic_LOne_torsionLower
#print axioms tree_quadratic_LOne_sqrtLower_of_torsionBound
#print axioms quadratic_sqrtModulus_insufficient
#print axioms unboundedModulus_insufficient
#print axioms logModulus_insufficient
#print axioms siegel_of_boundedModulus
#print axioms siegelLowerResidual_of_siegelLOneLower
#print axioms siegelLOneLower_of_siegelLowerResidual
#print axioms siegelLowerResidual_of_landauPage

end

end Cogentic.RandomizedL27SiegelTree
