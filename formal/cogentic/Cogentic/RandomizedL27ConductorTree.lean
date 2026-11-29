import Cogentic.RandomizedL27ClassNumberTree
import Cogentic.RandomizedL27HurwitzArithmetic
import Cogentic.RandomizedPaperEndpointWave45
import GroundTheory.GlobalFields.AnalyticClassNumber.QuadraticConductor
import GroundTheory.GlobalFields.AnalyticClassNumber.QuadraticDirichletConductor
import GroundTheory.GlobalFields.AnalyticClassNumber.DirichletHecke

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option maxHeartbeats 1600000

/-!
# L27: the conductor product from the `tree` quadratic-conductor theory

`Cogentic.RandomizedL27ClassNumberTree` replaced the maximal-order input
`FundamentalOrderRealization` by the `tree` package's analytic class-number
formula for the concrete field `K_D = AdjoinRoot (X² + D) = ℚ(√-D)`.  Its
residual bundle `TreeResiduals` still contains

* `ConductorProductResidual treeClassNumber treeWeight treeL1`: the geometric
  bound `φ(f)/f ≤ conductorProduct D₀ f` and the positivity of the order class
  number and the unit weight;
* `SiegelLowerResidual treeL1`.

This file tests whether the `tree` quadratic-conductor computations can remove
the conductor-product residual as well.  They cannot, and the reason is
arithmetic, not analytic:

* `tree` proves `level K = |disc K|` and
  `conductor (kroneckerChar K) = |disc K|` for a quadratic field `K`.  For the
  concrete field `K_{D₀ f²} = AdjoinRoot (X² + D₀ f²)` the discriminant is the
  *fundamental* discriminant `-D₀`: the field is `ℚ(√-D₀)` and does not see the
  conductor `f`.  This is `discr_imaginaryQuadraticField_mul_sq` and
  `treeKronecker_conductor_mul_sq` below, proved from
  `GroundTheory.Global.Quadratic.conductor_kroneckerChar`.

* Consequently `treeClassNumber`, `treeWeight` and `treeL1` are invariant under
  `D ↦ D f²` (`treeClassNumber_mul_sq`, `treeWeight_mul_sq`,
  `treeL1_mul_sq`).  The definitional conductor product
  `conductorProductFromClassNumber` is therefore `1/f` (or `0` when the
  `L`-value vanishes), not `∏_{p|f}(1 - χ(p)/p)`.

* Since `φ(f) < f` for `f > 2`, the geometric bound fails at `f = 3`:
  `treeConductorProductGeometric_false`.  Hence
  `ConductorProductResidual treeClassNumber treeWeight treeL1` is false, and the
  Wave-46 bundle `TreeResiduals` is *empty* (`not_treeResiduals`).  The tree
  class number is the maximal-order class number `h(D₀)`, whereas the order
  class number `h(D₀ f²)` grows by the conductor factor; the two differ by the
  unit index and the Euler product.

## What is isolated instead

The exact missing arithmetic identity is the order-conductor Euler product

`h(D₀ f²)/w(D₀ f²) = (√(D₀ f²) L(1, χ_{D₀}) / (2π)) · ∏_{p|f}(1 - χ_{D₀}(p)/p)`,

stated as `OrderConductorEulerProduct`.  The tree supplies only the
maximal-order case `f = 1` (the Dirichlet formula), not the order case.  The
file proves that this Euler product, together with Siegel positivity, implies
the geometric residual (`conductorProductResidual_of_eulerProduct`), and that
it is equivalent to `NonMaximalOrderConductorFormula` for the standard product
`conductorProductOf`.  In other words the conductor residual is exactly the
order-conductor formula and cannot be obtained from the Kronecker character's
level alone.

## The corrected Wave-47 block

Because `TreeResiduals` is empty, the Wave-46 record cannot be inhabited.  The
file therefore defines the corrected bundle `OrderTreeResiduals`: the class
number is *not* forced to be `treeClassNumber` at non-fundamental
discriminants; it only has to agree with the tree functions at fundamental
discriminants (where the tree realization applies).  The conductor and Siegel
residuals are carried for that class number.  This bundle converts to
`HurwitzDefinedResiduals` and gives a Wave-47 L27 block whose residual list is
still exactly `["conductorProduct", "siegelLower"]`, but whose conductor field
is the genuine order-conductor statement rather than a false statement about
the maximal-order class number.

No `sorry`, `admit`, `axiom`, `native_decide`, and no class number, weight,
curve count or loss is set to zero.
-/

namespace Cogentic.RandomizedL27ConductorTree

open NumberField Complex
open scoped BigOperators Real

open Cogentic.RandomizedL27ClassNumber
open Cogentic.RandomizedL27ClassNumberFormula
open Cogentic.RandomizedL27ClassNumberTree
open Cogentic.RandomizedL27HurwitzArithmetic
open Cogentic.RandomizedL27HurwitzDefined
open Cogentic.RandomizedL27Siegel

noncomputable section

/-! ## 1. The `tree` conductor computations for `ℚ(√-D)` -/

/-- The level of the Kronecker character of a quadratic field is its
discriminant. -/
theorem treeKronecker_level (K : Type) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] :
    GroundTheory.Global.Quadratic.level K = (NumberField.discr K).natAbs :=
  GroundTheory.Global.Quadratic.level_eq K

/-- The Kronecker character is primitive with conductor `|disc K|`. -/
theorem treeKronecker_conductor (K : Type) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] :
    (GroundTheory.Global.Quadratic.kroneckerChar K).conductor =
      (NumberField.discr K).natAbs :=
  GroundTheory.Global.Quadratic.conductor_kroneckerChar K

/-- The Artin conductor of the sign character is the discriminant ideal. -/
theorem treeArtinConductor_galChar (K : Type) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] :
    Ideal.absNorm
        (GroundTheory.Global.artinConductorIdeal
          (GroundTheory.LocalField.charRep
            (GroundTheory.Global.Quadratic.galChar K))) =
      (NumberField.discr K).natAbs :=
  GroundTheory.Global.Quadratic.absNorm_artinConductorIdeal_galChar K

/-- A primitive Dirichlet character of level `N` has Hecke conductor of
absolute norm `N`. -/
theorem treeHeckeConductor_absNorm {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) :
    Ideal.absNorm
        (GroundTheory.Global.DirichletHecke.heckeCharacter χ).conductor = N :=
  GroundTheory.Global.DirichletHecke.absNorm_conductor_heckeCharacter χ hχ

/-! ## 2. The fields `ℚ(√-(D₀ f²))` and `ℚ(√-D₀)` are isomorphic -/

/-- The square of the adjoined root of `X² + D`. -/
theorem imagRoot_sq {D : ℤ} [Fact (Irreducible (QuadPoly D))] :
    (AdjoinRoot.root (QuadPoly D)) ^ 2 =
      algebraMap ℚ (ImaginaryQuadraticField D) (-(D : ℚ)) := by
  rw [map_neg, eq_neg_iff_add_eq_zero]
  exact sqrtNegD_sq_add (D := D)

/-- **`ℚ(√-(D₀ f²)) ≃ ℚ(√-D₀)`**, sending `√-(D₀ f²)` to `f √-D₀`. -/
noncomputable def imaginaryQuadraticFieldMulSqAlgEquiv {D₀ : ℤ} (hD₀ : 0 < D₀)
    {f : ℕ} (hf : 0 < f) [Fact (Irreducible (QuadPoly (D₀ * (f : ℤ) ^ 2)))]
    [Fact (Irreducible (QuadPoly D₀))] :
    ImaginaryQuadraticField (D₀ * (f : ℤ) ^ 2) ≃ₐ[ℚ] ImaginaryQuadraticField D₀ := by
  have hfQ : (f : ℚ) ≠ 0 := by exact_mod_cast hf.ne'
  set α : ImaginaryQuadraticField (D₀ * (f : ℤ) ^ 2) :=
    AdjoinRoot.root (QuadPoly (D₀ * (f : ℤ) ^ 2)) with hα
  set β : ImaginaryQuadraticField D₀ := AdjoinRoot.root (QuadPoly D₀) with hβ
  have hαsq : α ^ 2 = algebraMap ℚ _ (-(((D₀ * (f : ℤ) ^ 2 : ℤ)) : ℚ)) := by
    rw [hα]; exact imagRoot_sq
  have hβsq : β ^ 2 = algebraMap ℚ _ (-((D₀ : ℚ))) := by
    rw [hβ]; exact imagRoot_sq
  have hφ : (QuadPoly (D₀ * (f : ℤ) ^ 2)).eval₂
      (Algebra.ofId ℚ (ImaginaryQuadraticField D₀)) ((f : ℚ) * β) = 0 := by
    simp only [QuadPoly, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    rw [AlgHom.coe_toRingHom, Algebra.ofId_apply, mul_pow, hβsq, map_neg]
    push_cast
    ring
  let φ : ImaginaryQuadraticField (D₀ * (f : ℤ) ^ 2) →ₐ[ℚ]
      ImaginaryQuadraticField D₀ :=
    AdjoinRoot.liftAlgHom (p := QuadPoly (D₀ * (f : ℤ) ^ 2)) (Algebra.ofId ℚ _)
      ((f : ℚ) * β) hφ
  have hφroot : φ α = (f : ℚ) * β := by
    rw [hα]
    exact AdjoinRoot.liftAlgHom_root (p := QuadPoly (D₀ * (f : ℤ) ^ 2))
      (Algebra.ofId ℚ _) ((f : ℚ) * β) hφ
  have hψ : (QuadPoly D₀).eval₂
      (Algebra.ofId ℚ (ImaginaryQuadraticField (D₀ * (f : ℤ) ^ 2)))
      (((f : ℚ)⁻¹) * α) = 0 := by
    simp only [QuadPoly, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    rw [AlgHom.coe_toRingHom, Algebra.ofId_apply, mul_pow, hαsq, map_neg]
    push_cast
    field_simp
    rw [div_self (by exact_mod_cast hf.ne' :
      (↑f : ImaginaryQuadraticField (D₀ * (f : ℤ) ^ 2)) ≠ 0)]
    ring
  let ψ : ImaginaryQuadraticField D₀ →ₐ[ℚ]
      ImaginaryQuadraticField (D₀ * (f : ℤ) ^ 2) :=
    AdjoinRoot.liftAlgHom (p := QuadPoly D₀) (Algebra.ofId ℚ _) (((f : ℚ)⁻¹) * α) hψ
  have hψroot : ψ β = ((f : ℚ)⁻¹) * α := by
    rw [hβ]
    exact AdjoinRoot.liftAlgHom_root (p := QuadPoly D₀)
      (Algebra.ofId ℚ _) (((f : ℚ)⁻¹) * α) hψ
  refine AlgEquiv.ofAlgHom φ ψ ?_ ?_
  · apply AdjoinRoot.algHom_ext
    show φ (ψ β) = β
    rw [hψroot, map_mul]
    have hc : φ ((((f : ℚ))⁻¹ : ℚ) : ImaginaryQuadraticField (D₀ * (f : ℤ) ^ 2))
        = ((((f : ℚ))⁻¹ : ℚ) : ImaginaryQuadraticField D₀) := φ.commutes _
    rw [hc, hφroot]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hf.ne' :
      (↑f : ImaginaryQuadraticField D₀) ≠ 0), one_mul]
  · apply AdjoinRoot.algHom_ext
    show ψ (φ α) = α
    rw [hφroot, map_mul, hψroot]
    have hc : ψ ((((f : ℚ)) : ℚ) : ImaginaryQuadraticField D₀)
        = ((((f : ℚ)) : ℚ) : ImaginaryQuadraticField (D₀ * (f : ℤ) ^ 2)) := ψ.commutes _
    rw [hc]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hf.ne' :
      (↑f : ImaginaryQuadraticField (D₀ * (f : ℤ) ^ 2)) ≠ 0), one_mul]

/-- **The field `ℚ(√-(D₀ f²))` is `ℚ(√-D₀)` at the level of discriminants.**
The concrete tree field `AdjoinRoot (X² + D₀ f²)` has discriminant `-D₀`, not
`-D₀ f²`: the conductor `f` is invisible to the field. -/
theorem discr_imaginaryQuadraticField_mul_sq {D₀ : ℤ}
    (hD₀ : IsFundamentalDiscriminant D₀) {f : ℕ} (hf : 0 < f)
    [Fact (Irreducible (QuadPoly (D₀ * (f : ℤ) ^ 2)))]
    [Fact (Irreducible (QuadPoly D₀))] :
    NumberField.discr (ImaginaryQuadraticField (D₀ * (f : ℤ) ^ 2)) = -D₀ := by
  rw [NumberField.discr_eq_discr_of_algEquiv (ImaginaryQuadraticField (D₀ * (f : ℤ) ^ 2))
    (imaginaryQuadraticFieldMulSqAlgEquiv (isFundamentalDiscriminant_pos hD₀) hf)]
  exact discr_of_fundamental hD₀

/-- **The Kronecker conductor of `ℚ(√-(D₀ f²))` is `D₀`.** -/
theorem treeKronecker_conductor_mul_sq {D₀ : ℤ}
    (hD₀ : IsFundamentalDiscriminant D₀) {f : ℕ} (hf : 0 < f)
    [Fact (Irreducible (QuadPoly (D₀ * (f : ℤ) ^ 2)))] :
    (GroundTheory.Global.Quadratic.kroneckerChar
        (ImaginaryQuadraticField (D₀ * (f : ℤ) ^ 2))).conductor = D₀.natAbs := by
  have hDpos : 0 < D₀ := isFundamentalDiscriminant_pos hD₀
  letI : Fact (Irreducible (QuadPoly D₀)) := ⟨irreducible_quadraticPoly hDpos⟩
  rw [treeKronecker_conductor, discr_imaginaryQuadraticField_mul_sq hD₀ hf]
  simp

/-- Isomorphic number fields have the same class number. -/
theorem classNumber_eq_of_algEquiv {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃ₐ[ℚ] L) :
    NumberField.classNumber K = NumberField.classNumber L := by
  let e' : 𝓞 K ≃+* 𝓞 L := (e.restrictScalars ℤ).mapIntegralClosure.toRingEquiv
  have hmul : ClassGroup (𝓞 K) ≃* ClassGroup (𝓞 L) := ClassGroup.mulEquiv e'
  exact Fintype.card_congr hmul.toEquiv

/-- Isomorphic number fields have the same unit torsion order. -/
theorem torsionOrder_eq_of_algEquiv {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃ₐ[ℚ] L) :
    NumberField.Units.torsionOrder K = NumberField.Units.torsionOrder L := by
  let e' : 𝓞 K ≃+* 𝓞 L := (e.restrictScalars ℤ).mapIntegralClosure.toRingEquiv
  let eU : (𝓞 K)ˣ ≃* (𝓞 L)ˣ := Units.mapEquiv e'.toMulEquiv
  unfold NumberField.Units.torsionOrder NumberField.Units.torsion
  have hmap : (CommGroup.torsion (𝓞 K)ˣ).map eU.toMonoidHom =
      CommGroup.torsion (𝓞 L)ˣ := MulEquiv.map_torsion eU
  rw [← hmap]
  exact Nat.card_congr (Subgroup.equivMapOfInjective _ eU.toMonoidHom eU.injective).toEquiv

/-- The tree class number is positive. -/
theorem treeClassNumber_pos {D : ℤ} (hD : 0 < D) : 0 < treeClassNumber D := by
  letI : Fact (Irreducible (QuadPoly D)) := ⟨irreducible_quadraticPoly hD⟩
  rw [treeClassNumber_of_pos hD]
  exact_mod_cast NumberField.classNumber_pos (ImaginaryQuadraticField D)

/-- The tree unit weight is positive. -/
theorem treeWeight_pos {D : ℤ} (hD : 0 < D) : 0 < treeWeight D := by
  letI : Fact (Irreducible (QuadPoly D)) := ⟨irreducible_quadraticPoly hD⟩
  rw [treeWeight_of_pos hD]
  exact_mod_cast NumberField.Units.torsionOrder_pos (ImaginaryQuadraticField D)

/-- **`treeClassNumber` is invariant under `D ↦ D f²`.** -/
theorem treeClassNumber_mul_sq {D₀ : ℤ} (hD₀ : 0 < D₀) {f : ℕ} (hf : 0 < f) :
    treeClassNumber (D₀ * (f : ℤ) ^ 2) = treeClassNumber D₀ := by
  letI : Fact (Irreducible (QuadPoly (D₀ * (f : ℤ) ^ 2))) :=
    ⟨irreducible_quadraticPoly (by positivity)⟩
  letI : Fact (Irreducible (QuadPoly D₀)) := ⟨irreducible_quadraticPoly hD₀⟩
  rw [treeClassNumber_of_pos (by positivity), treeClassNumber_of_pos hD₀]
  exact_mod_cast classNumber_eq_of_algEquiv
    (imaginaryQuadraticFieldMulSqAlgEquiv hD₀ hf)

/-- **`treeWeight` is invariant under `D ↦ D f²`.** -/
theorem treeWeight_mul_sq {D₀ : ℤ} (hD₀ : 0 < D₀) {f : ℕ} (hf : 0 < f) :
    treeWeight (D₀ * (f : ℤ) ^ 2) = treeWeight D₀ := by
  letI : Fact (Irreducible (QuadPoly (D₀ * (f : ℤ) ^ 2))) :=
    ⟨irreducible_quadraticPoly (by positivity)⟩
  letI : Fact (Irreducible (QuadPoly D₀)) := ⟨irreducible_quadraticPoly hD₀⟩
  rw [treeWeight_of_pos (by positivity), treeWeight_of_pos hD₀]
  exact_mod_cast torsionOrder_eq_of_algEquiv
    (imaginaryQuadraticFieldMulSqAlgEquiv hD₀ hf)

/-- **`treeL1` is invariant under `D ↦ D f²`.**  This is the conductor claim:
the Kronecker character of the order discriminant is the fundamental
character. -/
theorem treeL1_mul_sq {D₀ : ℤ} (hD₀ : 0 < D₀) {f : ℕ} (hf : 0 < f) :
    treeL1 (D₀ * (f : ℤ) ^ 2) = treeL1 D₀ := by
  letI : Fact (Irreducible (QuadPoly (D₀ * (f : ℤ) ^ 2))) :=
    ⟨irreducible_quadraticPoly (by positivity)⟩
  letI : Fact (Irreducible (QuadPoly D₀)) := ⟨irreducible_quadraticPoly hD₀⟩
  rw [treeL1_of_pos (by positivity), treeL1_of_pos hD₀]
  have hdisc : NumberField.discr (ImaginaryQuadraticField (D₀ * (f : ℤ) ^ 2)) =
      NumberField.discr (ImaginaryQuadraticField D₀) :=
    NumberField.discr_eq_discr_of_algEquiv (ImaginaryQuadraticField (D₀ * (f : ℤ) ^ 2))
      (imaginaryQuadraticFieldMulSqAlgEquiv hD₀ hf)
  exact congrArg Complex.re (LFunction_kronecker_eq_of_discr_eq hdisc 1)

/-! ## 3. The definitional conductor product of the tree functions is `1/f` -/

/-- **The conductor product of the tree functions.**  Since the field class
number, weight and `L`-value do not see `f`, the ratio defining the conductor
product is `1/f`. -/
theorem treeConductorProduct_eq_inv {D₀ : ℤ} (hD₀ : IsFundamentalDiscriminant D₀)
    {f : ℕ} (hf : 1 < f) (hL : treeL1 D₀ ≠ 0) :
    conductorProductFromClassNumber treeClassNumber treeWeight treeL1 D₀ f =
      1 / (f : ℝ) := by
  have hDpos : 0 < D₀ := isFundamentalDiscriminant_pos hD₀
  have hfpos : 0 < f := by omega
  unfold conductorProductFromClassNumber
  rw [if_neg (by omega : f ≠ 1)]
  rw [treeClassNumber_mul_sq hDpos hfpos, treeWeight_mul_sq hDpos hfpos,
    treeL1_mul_sq hDpos hfpos]
  set x : ℝ := Real.sqrt (D₀ : ℝ) * treeL1 D₀ / (2 * Real.pi) with hx
  have hnum : treeClassNumber D₀ / treeWeight D₀ = x := by
    rw [treeFundamentalClassNumberFormula hD₀, hx]
    have hw : treeWeight D₀ ≠ 0 := (treeWeight_pos hDpos).ne'
    field_simp
  have hsqrt : Real.sqrt ((D₀ * (f : ℤ) ^ 2 : ℤ) : ℝ) =
      (f : ℝ) * Real.sqrt (D₀ : ℝ) :=
    sqrt_int_mul_sq D₀ f hDpos.le
  rw [hnum, hsqrt]
  have hxne : x ≠ 0 := by
    rw [hx]
    exact div_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hDpos)).ne' hL)
      (by positivity)
  rw [hx]
  field_simp

/-- **The conductor product of the tree functions is at most `1/f`.** -/
theorem treeConductorProduct_le_inv {D₀ : ℤ} (hD₀ : IsFundamentalDiscriminant D₀)
    {f : ℕ} (hf : 1 < f) :
    conductorProductFromClassNumber treeClassNumber treeWeight treeL1 D₀ f ≤
      1 / (f : ℝ) := by
  by_cases hL : treeL1 D₀ = 0
  · have hDpos : 0 < D₀ := isFundamentalDiscriminant_pos hD₀
    have hfpos : 0 < f := by omega
    unfold conductorProductFromClassNumber
    rw [if_neg (by omega : f ≠ 1)]
    rw [treeClassNumber_mul_sq hDpos hfpos, treeWeight_mul_sq hDpos hfpos,
      treeL1_mul_sq hDpos hfpos, hL]
    simp
  · rw [treeConductorProduct_eq_inv hD₀ hf hL]

/-- `3` is a fundamental discriminant. -/
theorem isFundamentalDiscriminant_three : IsFundamentalDiscriminant 3 := by
  refine ⟨by norm_num, Or.inl ⟨by norm_num, ?_⟩⟩
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, Int.squarefree_natCast,
    Nat.squarefree_iff_prime_squarefree]
  intro x hx hdvd
  have hle : x * x ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
  have hx2 : 2 ≤ x := hx.two_le
  nlinarith

/-- **The geometric conductor bound fails for the tree class number.**  At
`D₀ = 3` and `f = 3` the bound would require `2/3 ≤ 1/3`. -/
theorem treeConductorProductGeometric_false :
    ¬ ConductorProductGeometric
      (conductorProductFromClassNumber treeClassNumber treeWeight treeL1) := by
  intro hgeo
  have h := hgeo 3 3 isFundamentalDiscriminant_three (by norm_num)
  have hle := treeConductorProduct_le_inv isFundamentalDiscriminant_three (f := 3) (by norm_num)
  have hphi : Nat.totient 3 = 2 := by
    rw [Nat.totient_prime Nat.prime_three]
  rw [hphi] at h
  norm_num at h hle
  linarith

/-- **The conductor-product residual is false for the tree functions.**  The
tree class number is the maximal-order class number; it does not acquire the
order conductor factor. -/
theorem treeConductorProductResidual_false :
    ¬ ConductorProductResidual treeClassNumber treeWeight treeL1 :=
  fun R => treeConductorProductGeometric_false R.geometric

/-- **The Wave-46 residual bundle `TreeResiduals` is empty.** -/
theorem not_treeResiduals : TreeResiduals → False :=
  fun R => treeConductorProductResidual_false R.conductor

/-! ## 4. The exact missing arithmetic identity -/

/-- **The order-conductor Euler product identity.**  For the order of
discriminant `-D₀ f²`, the weighted class number is the conductor-free main
term times `∏_{p|f}(1 - χ_{D₀}(p)/p)`.

This is the standard non-maximal order class-number formula.  The `tree`
package supplies only its `f = 1` case, which is the maximal-order Dirichlet
formula proved in `Cogentic.RandomizedL27ClassNumberTree`. -/
def OrderConductorEulerProduct (classNumber weight L1 : ℤ → ℝ)
    (chi : ℤ → ℕ → ℝ) : Prop :=
  ∀ (D₀ : ℤ) (f : ℕ), IsFundamentalDiscriminant D₀ → 0 < f →
    classNumber (D₀ * (f : ℤ) ^ 2) / weight (D₀ * (f : ℤ) ^ 2) =
      Real.sqrt ((D₀ * (f : ℤ) ^ 2 : ℤ) : ℝ) *
          L1 (D₀ * (f : ℤ) ^ 2) / (2 * Real.pi) *
        conductorProductOf chi D₀ f

/-- The Euler product identity is exactly the non-maximal order-conductor
formula for the standard product `conductorProductOf chi`. -/
theorem nonMaximalOrderConductorFormula_of_eulerProduct
    {classNumber weight L1 : ℤ → ℝ} {chi : ℤ → ℕ → ℝ}
    (h : OrderConductorEulerProduct classNumber weight L1 chi) :
    NonMaximalOrderConductorFormula classNumber weight L1
      (conductorProductOf chi) :=
  fun D₀ f hD hf => h D₀ f hD (by omega)

/-- The Euler product identity plus the maximal-order formula gives the full
weighted order-conductor formula. -/
theorem weightedOrderConductorFormula_of_eulerProduct
    {classNumber weight L1 : ℤ → ℝ} {chi : ℤ → ℕ → ℝ}
    (hfund : ∀ D : ℤ, IsFundamentalDiscriminant D →
      classNumber D =
        (weight D / (2 * Real.pi)) * Real.sqrt (D : ℝ) * L1 D)
    (heuler : OrderConductorEulerProduct classNumber weight L1 chi)
    (hweight : OrderWeightPositive weight) :
    WeightedOrderConductorFormula classNumber weight L1
      (conductorProductOf chi) :=
  weightedOrderConductorFormula_of_fundamental hfund
    (nonMaximalOrderConductorFormula_of_eulerProduct heuler)
    hweight (conductorProductNormalized_of chi)

/-- **The exact bridge.**  The Euler product identity, the bound `χ ≤ 1` and
the positivity of the `L`-value imply the geometric conductor residual for the
definitional conductor product.  Thus the conductor-product residual is the
order-conductor formula in disguise, not a consequence of the Kronecker
character's level. -/
theorem conductorProductResidual_of_eulerProduct
    {classNumber weight L1 : ℤ → ℝ} {chi : ℤ → ℕ → ℝ}
    (hfund : ∀ D : ℤ, IsFundamentalDiscriminant D →
      classNumber D =
        (weight D / (2 * Real.pi)) * Real.sqrt (D : ℝ) * L1 D)
    (heuler : OrderConductorEulerProduct classNumber weight L1 chi)
    (hchi : ∀ D₀ p, chi D₀ p ≤ 1)
    (hL1 : ∀ D : ℤ, IsFrobeniusDiscriminant D → 0 < L1 D)
    (hweight : OrderWeightPositive weight)
    (hclass : OrderClassNumberPositive classNumber) :
    ConductorProductResidual classNumber weight L1 := by
  refine ⟨?_, hclass, hweight⟩
  intro D₀ f hD hf
  by_cases hf1 : f = 1
  · subst hf1
    simp [conductorProductFromClassNumber]
  · have hf2 : 1 < f := by omega
    have hfpos : 0 < f := by omega
    have hF : IsFrobeniusDiscriminant (D₀ * (f : ℤ) ^ 2) :=
      isFrobeniusDiscriminant_mul_sq (isFrobeniusDiscriminant_of_fundamental hD) hfpos
    have hDposR : (0 : ℝ) < ((D₀ * (f : ℤ) ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast isFrobeniusDiscriminant_pos hF
    have hbase : Real.sqrt ((D₀ * (f : ℤ) ^ 2 : ℤ) : ℝ) *
        L1 (D₀ * (f : ℤ) ^ 2) / (2 * Real.pi) ≠ 0 := by
      have := hL1 _ hF
      positivity
    have hcond : conductorProductFromClassNumber classNumber weight L1 D₀ f =
        conductorProductOf chi D₀ f := by
      unfold conductorProductFromClassNumber
      rw [if_neg (by omega : f ≠ 1)]
      rw [heuler D₀ f hD hfpos]
      exact mul_div_cancel_left₀ _ hbase
    rw [hcond]
    exact conductorProductGeometric_of_chi chi hchi D₀ f hD hfpos

/-- The tree class number is positive on every Frobenius discriminant. -/
theorem treeOrderClassNumberPositive : OrderClassNumberPositive treeClassNumber :=
  fun D hD => treeClassNumber_pos (isFrobeniusDiscriminant_pos hD)

/-- The tree weight is positive on every order discriminant. -/
theorem treeOrderWeightPositive : OrderWeightPositive treeWeight := by
  intro D₀ g hD hg
  exact treeWeight_pos (mul_pos (isFundamentalDiscriminant_pos hD)
    (pow_pos (by exact_mod_cast hg) 2))

/-- **The Euler product identity is incompatible with the tree functions.**
Even granting Siegel's lower bound (which supplies the positivity of `treeL1`),
the order-conductor identity cannot hold for the maximal-order class number
`treeClassNumber`: its definitional conductor product is `1/f`, not the Euler
product. -/
theorem treeEulerProduct_false {chi : ℤ → ℕ → ℝ}
    (hchi : ∀ D₀ p, chi D₀ p ≤ 1)
    (hsiegel : SiegelLowerResidual treeL1) :
    ¬ OrderConductorEulerProduct treeClassNumber treeWeight treeL1 chi := by
  intro h
  exact treeConductorProductResidual_false
    (conductorProductResidual_of_eulerProduct
      (fun D hD => treeFundamentalClassNumberFormula hD) h hchi
      (fun D hD => lt_of_lt_of_le hsiegel.l_pos (hsiegel.l_one_lower D hD))
      treeOrderWeightPositive treeOrderClassNumberPositive)

/-- The Euler product identity plus Siegel's lower bound gives the conductor
residual. -/
theorem conductorProductResidual_of_eulerProduct_and_siegel
    {classNumber weight L1 : ℤ → ℝ} {chi : ℤ → ℕ → ℝ}
    (hfund : ∀ D : ℤ, IsFundamentalDiscriminant D →
      classNumber D =
        (weight D / (2 * Real.pi)) * Real.sqrt (D : ℝ) * L1 D)
    (heuler : OrderConductorEulerProduct classNumber weight L1 chi)
    (hchi : ∀ D₀ p, chi D₀ p ≤ 1)
    (hsiegel : SiegelLowerResidual L1)
    (hweight : OrderWeightPositive weight)
    (hclass : OrderClassNumberPositive classNumber) :
    ConductorProductResidual classNumber weight L1 :=
  conductorProductResidual_of_eulerProduct hfund heuler hchi
    (fun D hD => lt_of_lt_of_le hsiegel.l_pos (hsiegel.l_one_lower D hD))
    hweight hclass

/-! ## 5. The corrected residual bundle and the Wave-47 block -/

/-- **The corrected class-number residual bundle.**  Unlike `TreeResiduals`, the
class number is only pinned to the tree functions at *fundamental*
discriminants, where the tree realization applies.  At order discriminants it
is a genuine order class number, and the conductor residual is the
order-conductor statement. -/
structure OrderTreeResiduals where
  /-- The order class number. -/
  classNumber : ℤ → ℝ
  /-- The unit weight. -/
  weight : ℤ → ℝ
  /-- The quadratic `L`-value. -/
  L1 : ℤ → ℝ
  /-- At a fundamental discriminant the order class number is the field class
  number realized by the tree field. -/
  fundamental_classNumber : ∀ D : ℤ, IsFundamentalDiscriminant D →
    classNumber D = treeClassNumber D
  /-- At a fundamental discriminant the weight is the field torsion order. -/
  fundamental_weight : ∀ D : ℤ, IsFundamentalDiscriminant D →
    weight D = treeWeight D
  /-- At a fundamental discriminant the `L`-value is the tree value. -/
  fundamental_L1 : ∀ D : ℤ, IsFundamentalDiscriminant D →
    L1 D = treeL1 D
  /-- The conductor-product residual for the genuine order class number. -/
  conductor : ConductorProductResidual classNumber weight L1
  /-- The uniform Siegel lower bound. -/
  siegel : SiegelLowerResidual L1

namespace OrderTreeResiduals

variable (R : OrderTreeResiduals)

/-- The effective weight, with the conductor product absorbed. -/
noncomputable def effectiveWeight : ℤ → ℝ :=
  effectiveWeightOf R.classNumber R.weight R.L1

/-- **The maximal-order realization for the corrected order class number.**
The tree realization is transported along the fundamental-discriminant
identifications. -/
theorem fundamentalOrderRealization :
    FundamentalOrderRealization R.classNumber R.weight R.L1 := by
  constructor
  · intro D hD
    obtain ⟨K, hK, hN, hdisc, hclass, hweight, hreal, hcomplex, hreg⟩ :=
      fundamentalOrderFieldRealization_tree D hD
    refine ⟨K, hK, hN, hdisc, ?_, ?_, hreal, hcomplex, hreg⟩
    · rw [R.fundamental_classNumber D hD]
      exact hclass
    · rw [R.fundamental_weight D hD]
      exact hweight
  · intro D K hK hN hD hdisc hreal hcomplex hreg
    letI := hK
    letI := hN
    have h := dedekindZetaResidueIsQuadraticL_tree D K hD hdisc hreal hcomplex hreg
    rw [R.fundamental_L1 D hD]
    exact h

/-- **Convert the corrected bundle to `HurwitzDefinedResiduals`.** -/
noncomputable def toHurwitzDefinedResiduals : HurwitzDefinedResiduals where
  classNumber := R.classNumber
  weight := R.weight
  L1 := R.L1
  fundamentalOrderRealization := R.fundamentalOrderRealization
  conductor := R.conductor
  siegel := R.siegel

@[simp]
theorem toHurwitzDefinedResiduals_classNumber :
    R.toHurwitzDefinedResiduals.classNumber = R.classNumber := rfl

@[simp]
theorem toHurwitzDefinedResiduals_effectiveWeight :
    R.toHurwitzDefinedResiduals.effectiveWeight = R.effectiveWeight := rfl

/-- **The exact missing identity constructs the corrected bundle.**  Given the
order-conductor Euler product, the bound `χ ≤ 1`, Siegel's lower bound and the
sign fields, and given that the chosen class number, weight and `L`-value agree
with the tree functions at fundamental discriminants, the corrected residual
bundle exists. -/
noncomputable def of_eulerProduct {classNumber weight L1 : ℤ → ℝ} {chi : ℤ → ℕ → ℝ}
    (hc : ∀ D : ℤ, IsFundamentalDiscriminant D → classNumber D = treeClassNumber D)
    (hw : ∀ D : ℤ, IsFundamentalDiscriminant D → weight D = treeWeight D)
    (hL : ∀ D : ℤ, IsFundamentalDiscriminant D → L1 D = treeL1 D)
    (heuler : OrderConductorEulerProduct classNumber weight L1 chi)
    (hchi : ∀ D₀ p, chi D₀ p ≤ 1)
    (hsiegel : SiegelLowerResidual L1)
    (hweight : OrderWeightPositive weight)
    (hclass : OrderClassNumberPositive classNumber) :
    OrderTreeResiduals where
  classNumber := classNumber
  weight := weight
  L1 := L1
  fundamental_classNumber := hc
  fundamental_weight := hw
  fundamental_L1 := hL
  conductor := conductorProductResidual_of_eulerProduct_and_siegel
    (fun D hD => by
      rw [hc D hD, hw D hD, hL D hD]
      exact treeFundamentalClassNumberFormula hD)
    heuler hchi hsiegel hweight hclass
  siegel := hsiegel

end OrderTreeResiduals

section Wave47

open Cogentic.RandomizedL27GcdModel
open Cogentic.RandomizedL27Hurwitz
open Cogentic.RandomizedL27KillData
open Cogentic.RandomizedL27Scale
open Cogentic.RandomizedL27Siegel
open Cogentic.RandomizedL27StageOne
open Cogentic.RandomizedL27Stratification
open Cogentic.RandomizedL27Waterhouse
open Cogentic.RandomizedL27Weighted
open Cogentic.RandomizedL27_1
open Cogentic.RandomizedPaperEndpointWave41
open Cogentic.RandomizedPaperEndpointWave44
open Cogentic.RandomizedPaperEndpointWave45

/-- **The Wave-47 L27 block.**  It is the Wave-46 block with the empty
`TreeResiduals` replaced by the corrected `OrderTreeResiduals`. -/
structure Wave47L27DefinedInputs (J : L27_1SupportInputs) where
  /-- The gcd-exit probability is the concrete singular-curve fraction. -/
  gcdFailCount : ∀ n, J.gcdFail n = singularCurveFraction J.p n
  /-- Number of curves in the no-factor event. -/
  noFac : ℕ → ℕ
  /-- The no-factor probability is the no-factor curve fraction. -/
  noFac_eq : ∀ n, 1 - J.success n =
    (noFac n : ℝ) / (singularCurveTotal J.p n : ℝ)
  /-- Every singular curve produces no factor. -/
  bad_le_noFac : ∀ n, singularCurveCount J.p n ≤ noFac n
  /-- The log-free full-kill point mass is contained in the success mass. -/
  fullKill : FullKillSupportMass J
  /-- The stage-one cutoff satisfies `e ≤ y`. -/
  cutoff : StageOneCutoffExpOne J.y
  /-- The corrected class-number residuals. -/
  residuals : OrderTreeResiduals
  /-- Nondegeneracy fraction `D(p,j) ≥ θp` on the central window. -/
  θ : ℝ
  /-- The nondegeneracy fraction is positive. -/
  θ_pos : 0 < θ
  /-- The Hasse-scale constant is below the Siegel constant at scale `√θ`. -/
  kappa_le : J.κ ≤ (classNumberFormulaConstant * residuals.siegel.l) * Real.sqrt θ
  /-- Smooth orders lie in the central trace window `t² ≤ (4 - θ)p`. -/
  central_trace : CentralTraceWindow J.p J.smooth θ
  /-- The target prime is prime. -/
  p_prime : ∀ n, (J.p n).Prime
  /-- The explicit finite raw equation-count form of Deuring/Waterhouse. -/
  waterhouse_model : ∀ n, WaterhouseWeightedModelCount (J.p n) (p_prime n)
    (hurwitzDefined residuals.classNumber residuals.effectiveWeight)
  /-- The abstract order count dominates the raw finite curve count. -/
  orderCount_dominates_raw : ∀ n j,
    rawCurveOrderCount J.p p_prime n j ≤ J.orderCount n j
  /-- The `j`-line fibre count. -/
  fiber : JLineFiberInput J.p J.orderCount J.orderTop
  /-- The target prime exceeds the two removed small primes. -/
  p_ge_four : ∀ n, 4 ≤ J.p n
  /-- The explicit curve-count and cofactor budget parameters. -/
  budget : L27BudgetSupportInputs J

namespace Wave47L27DefinedInputs

variable {J : L27_1SupportInputs}

/-- **Fill the Wave-45 defined block.**  The corrected residual bundle is
converted to `HurwitzDefinedResiduals` by transporting the tree maximal-order
realization. -/
noncomputable def toWave45L27DefinedInputs (W : Wave47L27DefinedInputs J) :
    Wave45L27DefinedInputs J where
  gcdFailCount := W.gcdFailCount
  noFac := W.noFac
  noFac_eq := W.noFac_eq
  bad_le_noFac := W.bad_le_noFac
  fullKill := W.fullKill
  cutoff := W.cutoff
  residuals := W.residuals.toHurwitzDefinedResiduals
  θ := W.θ
  θ_pos := W.θ_pos
  kappa_le := W.kappa_le
  central_trace := W.central_trace
  p_prime := W.p_prime
  waterhouse_model := W.waterhouse_model
  orderCount_dominates_raw := W.orderCount_dominates_raw
  fiber := W.fiber
  p_ge_four := W.p_ge_four
  budget := W.budget

/-- The inserted residual bundle has the chosen order class number. -/
theorem toWave45L27DefinedInputs_residuals_classNumber
    (W : Wave47L27DefinedInputs J) :
    W.toWave45L27DefinedInputs.residuals.classNumber = W.residuals.classNumber := rfl

/-- The filled Wave-45 block has the definitional Hurwitz class number. -/
theorem toWave45L27DefinedInputs_hurwitz (W : Wave47L27DefinedInputs J) :
    W.toWave45L27DefinedInputs.toWave44L27Inputs.hurwitz =
      hurwitzDefined W.residuals.classNumber W.residuals.effectiveWeight := rfl

/-- The Hurwitz lower bound carried by the Wave-47 block. -/
theorem hurwitzFormulaLower (W : Wave47L27DefinedInputs J) :
    HurwitzClassNumberFormulaLower
      W.toWave45L27DefinedInputs.toWave44L27Inputs.hurwitz
      W.toWave45L27DefinedInputs.toWave44L27Inputs.L1
      classNumberFormulaConstant :=
  W.toWave45L27DefinedInputs.hurwitzFormulaLower

end Wave47L27DefinedInputs

/-- **The exact residual list of the Wave-47 block.**  It is unchanged from
Wave-46: the conductor product is *not* discharged by the tree conductor
theory. -/
def wave47RemainingFieldNames : List String :=
  Cogentic.RandomizedL27ClassNumberTree.wave46RemainingFieldNames

theorem wave47RemainingFieldNames_exact :
    wave47RemainingFieldNames =
      ["zetaRH", "localCount", "hbuchstab", "hparity",
       "conductorProduct", "siegelLower", "θ", "θ_pos",
       "kappa_le", "central_trace", "p_prime", "waterhouse_model",
       "orderCount_dominates_raw", "fiber", "p_ge_four",
       "hasseSupport",
       "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
       "budgetArithmetic",
       "factorization", "cheb", "rangeArithmetic",
       "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"] := by
  rw [wave47RemainingFieldNames,
    Cogentic.RandomizedL27ClassNumberTree.wave46RemainingFieldNames_exact]

theorem wave47RemainingFieldNames_length : wave47RemainingFieldNames.length = 35 := by
  rw [wave47RemainingFieldNames,
    Cogentic.RandomizedL27ClassNumberTree.wave46RemainingFieldNames_length]

/-- **The tree conductor computation does not remove the conductor product.** -/
theorem wave47_classNumber_residuals :
    wave47RemainingFieldNames.contains "conductorProduct" = true ∧
      wave47RemainingFieldNames.contains "siegelLower" = true :=
  ⟨by decide, by decide⟩

/-- The exact class-number residual list of the corrected Wave-47 block. -/
def wave47ClassNumberResidualNames : List String :=
  ["conductorProduct", "siegelLower"]

theorem wave47ClassNumberResidualNames_exact :
    wave47ClassNumberResidualNames = ["conductorProduct", "siegelLower"] := rfl

end Wave47

/-! ## 6. The Wave-47 paper endpoint -/

section Wave47Endpoint

universe u v

open Filter Real
open scoped BigOperators ENNReal Classical
open Cogentic.Randomized
open Cogentic.RandomizedConcreteEpoch
open Cogentic.RandomizedCostedFactorLaw
open Cogentic.RandomizedC5Full
open Cogentic.RandomizedEpochAnalyticInputs
open Cogentic.RandomizedEpochAssembly
open Cogentic.RandomizedFactorSerialization
open Cogentic.RandomizedHiddenOutputLaw
open Cogentic.RandomizedInputDriver
open Cogentic.RandomizedL18_4
open Cogentic.RandomizedL19Full
open Cogentic.RandomizedL20_2ConcentrationLeaf
open Cogentic.RandomizedL20_4LeafAssembly
open Cogentic.RandomizedL21_2
open Cogentic.RandomizedL21_2ConcreteLeaf
open Cogentic.RandomizedL21_2Elementary
open Cogentic.RandomizedL21_2LeafAssembly
open Cogentic.RandomizedL21_2LineBound
open Cogentic.RandomizedL21_2LineMinimal
open Cogentic.RandomizedL21_2PaperLocal
open Cogentic.RandomizedL21_2Remainder
open Cogentic.RandomizedL21_2Shift
open Cogentic.RandomizedL21_2StripBound
open Cogentic.RandomizedL21_2TailBound
open Cogentic.RandomizedL21_2TentWitness
open Cogentic.RandomizedL21_2Vertical
open Cogentic.RandomizedL27_1
open Cogentic.RandomizedL27_1Sub
open Cogentic.RandomizedL27Analytic
open Cogentic.RandomizedL27BudgetArithmetic
open Cogentic.RandomizedL27ClassNumber
open Cogentic.RandomizedL27Deuring
open Cogentic.RandomizedL27Fiber
open Cogentic.RandomizedL27GcdModel
open Cogentic.RandomizedL27Hasse
open Cogentic.RandomizedL27Hurwitz
open Cogentic.RandomizedL27HurwitzAssembly
open Cogentic.RandomizedL27KillData
open Cogentic.RandomizedL27KillLaw
open Cogentic.RandomizedL27KillBudgetFinish
open Cogentic.RandomizedL27Scale
open Cogentic.RandomizedL27Siegel
open Cogentic.RandomizedL27StageOne
open Cogentic.RandomizedL27StageOneFinish
open Cogentic.RandomizedL27Stratification
open Cogentic.RandomizedL27TraceClass
open Cogentic.RandomizedL27Waterhouse
open Cogentic.RandomizedL27Weighted
open Cogentic.RandomizedL30
open Cogentic.RandomizedL30Analytic
open Cogentic.RandomizedL30Dickman
open Cogentic.RandomizedL30GlobalLower
open Cogentic.RandomizedL30Interval
open Cogentic.RandomizedL30LPP
open Cogentic.RandomizedL30LeafFromGRH
open Cogentic.RandomizedL30NoBinomial
open Cogentic.RandomizedL30PrimeReciprocal
open Cogentic.RandomizedL30Raw
open Cogentic.RandomizedL30Sharp
open Cogentic.RandomizedL30ShortInterval
open Cogentic.RandomizedL30SmoothDensity
open Cogentic.RandomizedL30Sub
open Cogentic.RandomizedL30Younis
open Cogentic.RandomizedL34
open Cogentic.RandomizedL34Sub
open Cogentic.RandomizedL34Analytic
open Cogentic.RandomizedL34Dedekind
open Cogentic.RandomizedL34ZeroFree
open Cogentic.RandomizedL34HalfPlane
open Cogentic.RandomizedL34BelowOne
open Cogentic.RandomizedL34DedekindStrip
open Cogentic.RandomizedL34ZeroFaithful
open Cogentic.RandomizedL34ZeroFreeArithmetic
open Cogentic.RandomizedL34ClassicalStark
open Cogentic.RandomizedL34DedekindGRH
open Cogentic.RandomizedL34ChebotarevSides
open Cogentic.RandomizedL34Sides
open Cogentic.RandomizedL34Range
open Cogentic.RandomizedL34RangeArithmetic
open Cogentic.RandomizedOneThirdAsymptotic
open Cogentic.RandomizedP1Prepass
open Cogentic.RandomizedPaperEndpoint
open Cogentic.RandomizedPaperEndpointDischarged
open Cogentic.RandomizedPaperEndpointFullyDischarged
open Cogentic.RandomizedPaperEndpointWave13
open Cogentic.RandomizedPaperEndpointWave14
open Cogentic.RandomizedPaperEndpointWave15
open Cogentic.RandomizedPaperEndpointWave16
open Cogentic.RandomizedPaperEndpointWave17
open Cogentic.RandomizedPaperEndpointWave24
open Cogentic.RandomizedPaperEndpointWave25
open Cogentic.RandomizedPaperEndpointWave26
open Cogentic.RandomizedPaperEndpointWave27
open Cogentic.RandomizedPaperEndpointWave28
open Cogentic.RandomizedPaperEndpointWave29
open Cogentic.RandomizedPaperEndpointWave30
open Cogentic.RandomizedPaperEndpointWave31
open Cogentic.RandomizedPaperEndpointWave32
open Cogentic.RandomizedPaperEndpointWave33
open Cogentic.RandomizedPaperEndpointWave34
open Cogentic.RandomizedPaperEndpointWave35
open Cogentic.RandomizedPaperEndpointWave36
open Cogentic.RandomizedPaperEndpointWave37
open Cogentic.RandomizedPaperEndpointWave38
open Cogentic.RandomizedPaperEndpointWave39
open Cogentic.RandomizedPaperEndpointWave41
open Cogentic.RandomizedPaperEndpointWave42
open Cogentic.RandomizedPaperEndpointWave43
open Cogentic.RandomizedPaperEndpointWave44
open Cogentic.RandomizedPaperEndpointWave45
open Cogentic.RandomizedPaperLeafStatements
open Cogentic.RandomizedPreprocessing
open Cogentic.RandomizedSerializedDriver
open Cogentic.RandomizedUniversalSchedule
open Cogentic.RandomizedWave17Audit

/-- **The Wave-47 combined residual record.**  It is
`PaperResidualFor45Defined` with the L27 finish replaced by the corrected
Wave-47 block `Wave47L27DefinedInputs`.  The C5 loss adapter is stated against
the same Wave-45 ledger. -/
structure PaperResidualFor47 (line : DirichletLZerosOnLine)
    (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i))
    (E : ∀ n, 3 ≤ n → HardEpochData n) (D : ℝ) where
  /-- The full L19 certificate. -/
  l19 : Wave15L19Inputs
  /-- L20.2: interior concentration from the paper-mass saddle source. -/
  l20_2 : SaddleConcentrationSource
  /-- L20.4: the sourced child-root-conditioned two-point data. -/
  l20_4 : Wave14L20_4Source
  /-- The L21.2 analytic input: Riemann hypothesis plus the central short
  interval count. -/
  l21 : Wave27L21Inputs
  /-- **The parent L27.1 ECM data without Hasse.** -/
  l27_data : L27_1SupportInputs
  /-- **The Wave-47 corrected L27 block.** -/
  l27_finish : Wave47L27DefinedInputs l27_data
  /-- **L30 with the sharp count derived** from the Buchstab estimate and the
  odd-half parity fraction. -/
  l30 : Wave31L30Inputs
  /-- **L34 on the faithful Wave-39 block.** -/
  l34 : Wave39L34Inputs K ι N χ
  /-- P1: the explicit `exp (o(H))`-cost prepass. -/
  p1 : SubexpPrepassInput
  /-- C1: the public congruence check (L1). -/
  c1 : C1Inputs E
  /-- C2: conditional hidden-sign uniformity (L2–L5, including L4). -/
  c2 : C2Inputs E
  /-- C3: the ideal/actual total-variation budget (L6–L10). -/
  c3 : C3Inputs E
  /-- C4: the expected public-work budget (L11–L16). -/
  c4 : C4Inputs E D
  /-- The concrete epoch family underlying the C5 certificate. -/
  concrete : ∀ n, 3 ≤ n → ConcreteEpochData n
  /-- Adapter: the ambient epoch is the concrete family's `toHardEpochData`. -/
  concrete_eq : ∀ n (hN : 3 ≤ n), E n hN = (concrete n hN).toHardEpochData
  /-- The C5 data assembled by `c5FullOfCount`. -/
  c5Data : Wave15C5Data concrete
  /-- Adapter: the concrete C5 loss is dominated by the same Wave-45 ledger. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave45Slots line l19 l20_2 l20_4 l21 l27_data
        l27_finish.toWave45L27DefinedInputs.toWave44L27Inputs l30 l34 p1).total n

namespace PaperResidualFor47

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **Transport to the Wave-45 defined record.**  The only structural step is
`Wave47L27DefinedInputs.toWave45L27DefinedInputs`, which converts the corrected
residual bundle and inserts the proved tree maximal-order realization. -/
noncomputable def toPaperResidualFor45Defined
    (I : PaperResidualFor47 line K ι N χ E D) :
    PaperResidualFor45Defined line K ι N χ E D where
  l19 := I.l19
  l20_2 := I.l20_2
  l20_4 := I.l20_4
  l21 := I.l21
  l27_data := I.l27_data
  l27_finish := I.l27_finish.toWave45L27DefinedInputs
  l30 := I.l30
  l34 := I.l34
  p1 := I.p1
  c1 := I.c1
  c2 := I.c2
  c3 := I.c3
  c4 := I.c4
  concrete := I.concrete
  concrete_eq := I.concrete_eq
  c5Data := I.c5Data
  loss_le := I.loss_le

/-- The L27 finish is the filled Wave-45 defined block. -/
theorem toPaperResidualFor45Defined_l27_finish
    (I : PaperResidualFor47 line K ι N χ E D) :
    I.toPaperResidualFor45Defined.l27_finish =
      I.l27_finish.toWave45L27DefinedInputs := rfl

/-- The L34 block is preserved verbatim. -/
theorem toPaperResidualFor45Defined_l34
    (I : PaperResidualFor47 line K ι N χ E D) :
    I.toPaperResidualFor45Defined.l34 = I.l34 := rfl

/-- Transport to the Wave-45 record. -/
noncomputable def toPaperResidualFor45
    (I : PaperResidualFor47 line K ι N χ E D) :
    PaperResidualFor45 line K ι N χ E D :=
  I.toPaperResidualFor45Defined.toPaperResidualFor45

/-- **Transport to `FullyDischargedInputs`.** -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor47 line K ι N χ E D) : FullyDischargedInputs E D :=
  I.toPaperResidualFor45Defined.toFullyDischargedInputs

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor47 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

/-- **The class-number residual is the corrected `OrderTreeResiduals`.** -/
def l27_residuals (I : PaperResidualFor47 line K ι N χ E D) :
    OrderTreeResiduals :=
  I.l27_finish.residuals

/-- **The conductor residual is the genuine order-conductor statement.** -/
theorem l27_residuals_conductor
    (I : PaperResidualFor47 line K ι N χ E D) :
    ConductorProductResidual I.l27_finish.residuals.classNumber
      I.l27_finish.residuals.weight I.l27_finish.residuals.L1 :=
  I.l27_finish.residuals.conductor

/-- Siegel's lower bound. -/
def l27_residuals_siegel (I : PaperResidualFor47 line K ι N χ E D) :
    SiegelLowerResidual I.l27_finish.residuals.L1 :=
  I.l27_finish.residuals.siegel

/-- **The maximal-order realization is discharged**, not assumed. -/
theorem l27_fundamentalOrderRealization
    (I : PaperResidualFor47 line K ι N χ E D) :
    I.toPaperResidualFor45Defined.l27_finish.residuals.fundamentalOrderRealization =
      I.l27_finish.residuals.fundamentalOrderRealization := rfl

/-- **The Hurwitz lower bound is retained** through the filled Wave-45 block. -/
theorem l27_hurwitzFormulaLower
    (I : PaperResidualFor47 line K ι N χ E D) :
    HurwitzClassNumberFormulaLower
      I.toPaperResidualFor45Defined.l27_finish.toWave44L27Inputs.hurwitz
      I.toPaperResidualFor45Defined.l27_finish.toWave44L27Inputs.L1
      classNumberFormulaConstant :=
  I.toPaperResidualFor45Defined.l27_finish.hurwitzFormulaLower

end PaperResidualFor47

/-- **The Wave-47 endpoint, `K`/`E`-generic.**  The record uses the corrected
Wave-47 L27 block; the transport inserts the proved maximal-order realization
and keeps the loss ledger unchanged. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave47Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor47 line K ι N χ (E s) D) →
      1.9839824118071388228 < balancedEnvelopeInfimum ∧
      balancedEnvelopeInfimum < 1.9839824118071388230 ∧
      (∀ n (hn : 2 ≤ n) bits,
        bits ∈ (outputBits k sound
          (balancedUniversalHard (fun s => epochLaw (E s)) (fun s => epochAttempt (E s)))
          n hn).support →
        ∃ xs, decodeFactors bits = some xs ∧ xs.Perm n.primeFactorsList) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n,
        mean (serializedFactor k sound
          (balancedUniversalHard (fun s => epochLaw (E s)) (fun s => epochAttempt (E s)))
          n hn) (fun out => (out.2 : ℝ≥0∞)) ≤
          ENNReal.ofReal (exp ((balancedEnvelopeInfimum + ε) * scale n)) := by
  obtain ⟨k, sound, hmain⟩ :=
    serialized_assembled_balancedEnvelopeInfimum_from_wave45DefinedInputs line
  refine ⟨k, sound, ?_⟩
  intro K instK instNF ι instF instDec N instN χ E hI
  exact hmain K ι N χ E fun s D hvalid => (hI s D hvalid).toPaperResidualFor45Defined

end Wave47Endpoint

/-! ## Axiom audit -/

#print axioms treeKronecker_level
#print axioms treeKronecker_conductor_mul_sq
#print axioms discr_imaginaryQuadraticField_mul_sq
#print axioms imaginaryQuadraticFieldMulSqAlgEquiv
#print axioms classNumber_eq_of_algEquiv
#print axioms torsionOrder_eq_of_algEquiv
#print axioms treeClassNumber_mul_sq
#print axioms treeWeight_mul_sq
#print axioms treeL1_mul_sq
#print axioms treeConductorProduct_eq_inv
#print axioms treeConductorProductGeometric_false
#print axioms treeConductorProductResidual_false
#print axioms not_treeResiduals
#print axioms nonMaximalOrderConductorFormula_of_eulerProduct
#print axioms weightedOrderConductorFormula_of_eulerProduct
#print axioms conductorProductResidual_of_eulerProduct
#print axioms conductorProductResidual_of_eulerProduct_and_siegel
#print axioms treeOrderClassNumberPositive
#print axioms treeOrderWeightPositive
#print axioms treeEulerProduct_false
#print axioms OrderTreeResiduals.fundamentalOrderRealization
#print axioms OrderTreeResiduals.toHurwitzDefinedResiduals
#print axioms OrderTreeResiduals.of_eulerProduct
#print axioms Wave47L27DefinedInputs.toWave45L27DefinedInputs
#print axioms Wave47L27DefinedInputs.hurwitzFormulaLower
#print axioms wave47RemainingFieldNames_exact
#print axioms PaperResidualFor47.toPaperResidualFor45Defined
#print axioms PaperResidualFor47.toFullyDischargedInputs
#print axioms PaperResidualFor47.nonempty_fullyDischargedInputs
#print axioms serialized_assembled_balancedEnvelopeInfimum_from_wave47Inputs

end

end Cogentic.RandomizedL27ConductorTree
