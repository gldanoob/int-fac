import Cogentic.RandomizedL27OrderZeta
import Mathlib.RingTheory.PicardGroup
import Mathlib.GroupTheory.Torsion

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

/-!
# L27: the residue of the order zeta function

`Cogentic.RandomizedL27OrderZeta` isolated the remaining analytic statement

`OrderZetaResidueInput classNumber weight`:

the restricted Euler product `orderZetaEuler` of the conductor order
`O_f = ℤ + f·𝓞 K` has residue `2π h(D₀ f²)/(w(D₀ f²)√(D₀ f²))` at `s = 1`.
The Euler product itself is already proved there, as
`orderZetaEuler_eq_dedekind`: for `Re s > 1`,

`orderZetaEuler χ f s = ζ_K(s) · ∏_{p | f} (1 - χ(p) p^{-s})`.

This file removes the *analytic* residue from `OrderZetaResidueInput`.  The
residue of `ζ_K` and the maximal-order class-number formula are supplied by the
`tree` package.  Therefore the residue of the order Euler product is the
maximal-order residue multiplied by the conductor factor, and the only
remaining identity is the standard *order class-number relation*

`h(O_f) / w(O_f) = f · h(O_K) / w(O_K) · ∏_{p | f} (1 - χ(p)/p)`.

We isolate exactly that relation as `OrderPicConductorRelation`, stated purely
in terms of

* `orderPicNumber K f`, the cardinality of `CommRing.Pic (conductorOrder K f)`,
* `orderUnitWeight K f`, the cardinality of the torsion units of
  `conductorOrder K f`,

and prove that it is equivalent to `OrderConductorEulerProduct` for
`classNumber`/`weight` identified with these Picard/torsion cardinalities.  In
particular `OrderZetaResidueInput` follows, and the isolated relation is the
only new arithmetic input.

We also record the Picard-group exact sequence for the pair
`conductorOrder K f ⊆ 𝓞 K` (`Submodule.mulExact_unitsToPic_mapAlgebra`), so the
relation is placed in the exact-sequence setting in which it is normally
proved.  The actual computation of the relative Picard group of the conductor
order is *not* available in the library; that computation is exactly the
content of `OrderPicConductorRelation`.

No `sorry`, `admit`, `axiom`, or `native_decide` is used.
-/

namespace Cogentic.RandomizedL27OrderResidue

open NumberField
open Cogentic.RandomizedL27OrderConductor
open Cogentic.RandomizedL27ClassNumberTree
open Cogentic.RandomizedL27ConductorTree
open Cogentic.RandomizedL27ClassNumberFormula
open Cogentic.RandomizedL27HurwitzArithmetic
open Cogentic.RandomizedL27OrderZeta

noncomputable section

/-! ## 1. The conductor order inside the maximal order -/

/-- The canonical inclusion `O_f = ℤ + f·𝓞 K → 𝓞 K`.  Every element of the
conductor order is integral, by `isIntegral_of_mem_conductorOrder`. -/
def conductorOrderToRingOfIntegers (K : Type*) [Field K] [NumberField K] (f : ℕ) :
    conductorOrder K f →+* 𝓞 K where
  toFun x := ⟨x.1, isIntegral_of_mem_conductorOrder f x.2⟩
  map_one' := by ext; rfl
  map_zero' := by ext; rfl
  map_add' x y := by ext; rfl
  map_mul' x y := by ext; rfl

theorem conductorOrderToRingOfIntegers_injective (K : Type*) [Field K] [NumberField K]
    (f : ℕ) : Function.Injective (conductorOrderToRingOfIntegers K f) := by
  intro x y h
  ext
  exact congrArg (fun z : 𝓞 K => (z : K)) h

/-- At `f = 1` the conductor order is the maximal order, so their class groups
have the same cardinality. -/
def conductorOrderOneRingEquiv (K : Type*) [Field K] [NumberField K] :
    conductorOrder K 1 ≃+* 𝓞 K where
  toFun x := ⟨x.1, by
    have hx : x.1 ∈ (integralClosure ℤ K).toSubring := by
      simpa [conductorOrder_one K] using x.2
    exact hx⟩
  invFun y := ⟨y.1, by
    rw [conductorOrder_one K]
    exact y.2⟩
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl
  map_add' x y := by ext; rfl
  map_mul' x y := by ext; rfl

/-! ## 2. The order unit weight -/

/-- The order unit weight: the cardinality of the torsion subgroup of the units
of `O_f`.  For an imaginary quadratic order this is the number of roots of
unity in `O_f`, i.e. the `w` of the class-number formula. -/
def orderUnitWeight (K : Type*) [Field K] [NumberField K] (f : ℕ) : ℝ :=
  (Nat.card (CommGroup.torsion (conductorOrder K f)ˣ) : ℝ)

/-- The torsion units of a conductor order are finite: they embed into the
finitely many torsion units of the maximal order. -/
instance orderUnitTorsionFinite (K : Type*) [Field K] [NumberField K] (f : ℕ) :
    Finite (CommGroup.torsion (conductorOrder K f)ˣ) := by
  let u : (conductorOrder K f)ˣ →* (𝓞 K)ˣ :=
    Units.map (conductorOrderToRingOfIntegers K f).toMonoidHom
  have hinj : Function.Injective u := by
    intro x y h
    ext
    exact congrArg (fun z : (𝓞 K)ˣ => ((z : 𝓞 K) : K)) h
  let φ : ↥(CommGroup.torsion (conductorOrder K f)ˣ) → ↥(NumberField.Units.torsion K) :=
    fun x => ⟨u x.1, by
      have hx : u x.1 ∈ (CommGroup.torsion (conductorOrder K f)ˣ).map u :=
        Subgroup.mem_map_of_mem u x.2
      exact CommGroup.map_torsion_le u hx⟩
  exact Finite.of_injective φ (by
    intro a b h
    apply Subtype.ext
    exact hinj (congrArg (fun z : ↥(NumberField.Units.torsion K) => (z.1 : (𝓞 K)ˣ)) h))

theorem orderUnitWeight_pos (K : Type*) [Field K] [NumberField K] (f : ℕ) :
    0 < orderUnitWeight K f := by
  unfold orderUnitWeight
  have : Nonempty (CommGroup.torsion (conductorOrder K f)ˣ) := One.instNonempty
  exact_mod_cast Nat.card_pos

/-! ## 3. The `f = 1` comparison with the tree invariants -/

/-- The Picard cardinality of the maximal order is the field class number. -/
theorem orderPicNumber_one_eq_classNumber (K : Type*) [Field K] [NumberField K] :
    orderPicNumber K 1 = (NumberField.classNumber K : ℝ) := by
  rw [orderPicNumber_eq_card_classGroup]
  have hcard : Nat.card (ClassGroup (conductorOrder K 1)) =
      Nat.card (ClassGroup (𝓞 K)) :=
    Nat.card_congr (ClassGroup.mulEquiv (conductorOrderOneRingEquiv K)).toEquiv
  rw [hcard, Nat.card_eq_fintype_card, NumberField.classNumber]

/-- The order unit weight at `f = 1` is the field torsion order. -/
theorem orderUnitWeight_one_eq_torsionOrder (K : Type*) [Field K] [NumberField K] :
    orderUnitWeight K 1 = (NumberField.Units.torsionOrder K : ℝ) := by
  unfold orderUnitWeight NumberField.Units.torsionOrder NumberField.Units.torsion
  congr 1
  let eU : (conductorOrder K 1)ˣ ≃* (𝓞 K)ˣ :=
    Units.mapEquiv (conductorOrderOneRingEquiv K).toMulEquiv
  have hmap : (CommGroup.torsion (conductorOrder K 1)ˣ).map eU.toMonoidHom =
      CommGroup.torsion (𝓞 K)ˣ := MulEquiv.map_torsion eU
  rw [← hmap]
  exact Nat.card_congr (Subgroup.equivMapOfInjective _ eU.toMonoidHom eU.injective).toEquiv

/-- The maximal-order class-number formula in Picard form. -/
theorem orderPicNumber_one_div_orderUnitWeight_one {D₀ : ℤ}
    (hD : IsFundamentalDiscriminant D₀) [Fact (Irreducible (QuadPoly D₀))] :
    orderPicNumber (ImaginaryQuadraticField D₀) 1 /
        orderUnitWeight (ImaginaryQuadraticField D₀) 1 =
      Real.sqrt (D₀ : ℝ) * treeL1 D₀ / (2 * Real.pi) := by
  have hDpos : 0 < D₀ := isFundamentalDiscriminant_pos hD
  rw [orderPicNumber_one_eq_classNumber, orderUnitWeight_one_eq_torsionOrder]
  have hfund := treeFundamentalClassNumberFormula (D := D₀) hD
  rw [treeClassNumber_of_pos hDpos, treeWeight_of_pos hDpos] at hfund
  have hwne : (NumberField.Units.torsionOrder (ImaginaryQuadraticField D₀) : ℝ) ≠ 0 := by
    exact_mod_cast NumberField.Units.torsionOrder_ne_zero (ImaginaryQuadraticField D₀)
  field_simp [hwne] at hfund ⊢
  linarith

/-! ## 4. The Picard exact sequence for the conductor order -/

/-- The Picard-group exact sequence for `O_f ⊆ 𝓞 K`:
`(Submodule O_f 𝓞 K)ˣ → Pic O_f → Pic 𝓞 K`, with kernel the principal
submodules.  This is Mathlib's
`Submodule.mulExact_unitsToPic_mapAlgebra`, specialized to the conductor
order. -/
theorem orderPicExactSequence (K : Type*) [Field K] [NumberField K] (f : ℕ) :
    letI : Algebra (conductorOrder K f) (𝓞 K) :=
      (conductorOrderToRingOfIntegers K f).toAlgebra
    letI : FaithfulSMul (conductorOrder K f) (𝓞 K) := by
      rw [faithfulSMul_iff_injective_smul_one]
      intro x y h
      apply conductorOrderToRingOfIntegers_injective K f
      rw [← RingHom.algebraMap_toAlgebra (conductorOrderToRingOfIntegers K f)]
      simpa [Algebra.algebraMap_eq_smul_one] using h
    Function.MulExact
      (Submodule.unitsToPic (conductorOrder K f) (𝓞 K))
      (CommRing.Pic.mapAlgebra (conductorOrder K f) (𝓞 K)) := by
  letI : Algebra (conductorOrder K f) (𝓞 K) :=
    (conductorOrderToRingOfIntegers K f).toAlgebra
  letI : FaithfulSMul (conductorOrder K f) (𝓞 K) := by
    rw [faithfulSMul_iff_injective_smul_one]
    intro x y h
    apply conductorOrderToRingOfIntegers_injective K f
    rw [← RingHom.algebraMap_toAlgebra (conductorOrderToRingOfIntegers K f)]
    simpa [Algebra.algebraMap_eq_smul_one] using h
  exact Submodule.mulExact_unitsToPic_mapAlgebra _ _

/-! ## 5. The isolated order class-number relation -/

/-- The conductor factor `∏_{p | f} (1 - χ_{D₀}(p)/p)`, written with the total
real Kronecker character.  At a fundamental discriminant this is the usual
factor (see `orderConductorFactor_eq_kronecker`). -/
def orderConductorFactor (D₀ : ℤ) (f : ℕ) : ℝ :=
  ∏ p ∈ f.primeFactors, (1 - kroneckerRealChi D₀ p / (p : ℝ))

/-- `conductorProductOf` is definitionally the same finite product. -/
theorem conductorProductOf_kroneckerRealChi (D₀ : ℤ) (f : ℕ) :
    conductorProductOf kroneckerRealChi D₀ f = orderConductorFactor D₀ f := rfl

/-- At a fundamental discriminant the total character is the real part of the
concrete Kronecker character, so the factor is the expected one. -/
theorem orderConductorFactor_eq_kronecker {D₀ : ℤ}
    (hD : IsFundamentalDiscriminant D₀) [Fact (Irreducible (QuadPoly D₀))] (f : ℕ) :
    orderConductorFactor D₀ f =
      ∏ p ∈ f.primeFactors, (1 - (kroneckerC D₀ p).re / (p : ℝ)) := by
  unfold orderConductorFactor
  apply Finset.prod_congr rfl
  intro p hp
  rw [kroneckerRealChi_of_pos (isFundamentalDiscriminant_pos hD)]

/-- **The isolated order class-number relation.**  For every order discriminant
`D₀ f²`,

`#Pic(O_f) · w(O_K) = #Pic(O_K) · w(O_f) · f · ∏_{p | f}(1 - χ(p)/p)`.

Equivalently `h(O_f)/w(O_f) = f · h(O_K)/w(O_K) · ∏_{p | f}(1 - χ(p)/p)`.
This is the standard relation between the order Picard group and the maximal
order, and is the only arithmetic input left after the Euler product and the
maximal-order residue theorem. -/
def OrderPicConductorRelation : Prop :=
  ∀ (D₀ : ℤ) (f : ℕ) (hD : IsFundamentalDiscriminant D₀), 0 < f →
    letI : Fact (Irreducible (QuadPoly D₀)) :=
      ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
    orderPicNumber (ImaginaryQuadraticField D₀) f *
        orderUnitWeight (ImaginaryQuadraticField D₀) 1 =
      orderPicNumber (ImaginaryQuadraticField D₀) 1 *
        orderUnitWeight (ImaginaryQuadraticField D₀) f * (f : ℝ) *
          orderConductorFactor D₀ f

/-! ## 6. The reduction to the order-conductor Euler product -/

/-- The Picard relation implies the order-conductor Euler product, using the
tree maximal-order class-number formula. -/
theorem orderConductorEulerProduct_of_orderPicConductorRelation
    {classNumber weight : ℤ → ℝ}
    (hclass : ∀ (D₀ : ℤ) (f : ℕ) (hD : IsFundamentalDiscriminant D₀), 0 < f →
      letI : Fact (Irreducible (QuadPoly D₀)) :=
        ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
      classNumber (D₀ * (f : ℤ) ^ 2) = orderPicNumber (ImaginaryQuadraticField D₀) f)
    (hweight : ∀ (D₀ : ℤ) (f : ℕ) (hD : IsFundamentalDiscriminant D₀), 0 < f →
      letI : Fact (Irreducible (QuadPoly D₀)) :=
        ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
      weight (D₀ * (f : ℤ) ^ 2) = orderUnitWeight (ImaginaryQuadraticField D₀) f)
    (hpic : OrderPicConductorRelation) :
    OrderConductorEulerProduct classNumber weight treeL1 kroneckerRealChi := by
  intro D₀ f hD hf
  letI : Fact (Irreducible (QuadPoly D₀)) :=
    ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
  let K := ImaginaryQuadraticField D₀
  have hDpos : 0 < D₀ := isFundamentalDiscriminant_pos hD
  have hmax : orderPicNumber K 1 / orderUnitWeight K 1 =
      Real.sqrt (D₀ : ℝ) * treeL1 D₀ / (2 * Real.pi) :=
    orderPicNumber_one_div_orderUnitWeight_one hD
  have hrel := hpic D₀ f hD hf
  have hw1 : orderUnitWeight K 1 ≠ 0 := (orderUnitWeight_pos K 1).ne'
  have hwf : orderUnitWeight K f ≠ 0 := (orderUnitWeight_pos K f).ne'
  have hquot : orderPicNumber K f / orderUnitWeight K f =
      (f : ℝ) * (orderPicNumber K 1 / orderUnitWeight K 1) *
        orderConductorFactor D₀ f := by
    field_simp [hw1, hwf]
    linarith [hrel]
  rw [hclass D₀ f hD hf, hweight D₀ f hD hf, hquot,
    conductorProductOf_kroneckerRealChi D₀ f,
    treeL1_mul_sq hDpos hf,
    sqrt_int_mul_sq D₀ f hDpos.le, hmax]
  ring

/-- `treeL1` is invariant under passing to an order. -/
theorem treeL1_orderInvariant : L1OrderInvariant treeL1 := by
  intro D₀ f hD hf
  exact treeL1_mul_sq (isFundamentalDiscriminant_pos hD) hf

/-- The order unit weight is positive, transported to the class-number weight. -/
theorem orderWeightPositive_of_eq_orderUnitWeight {weight : ℤ → ℝ}
    (hweight : ∀ (D₀ : ℤ) (f : ℕ) (hD : IsFundamentalDiscriminant D₀), 0 < f →
      letI : Fact (Irreducible (QuadPoly D₀)) :=
        ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
      weight (D₀ * (f : ℤ) ^ 2) = orderUnitWeight (ImaginaryQuadraticField D₀) f) :
    OrderWeightPositive weight := by
  intro D₀ f hD hf
  letI : Fact (Irreducible (QuadPoly D₀)) :=
    ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
  rw [hweight D₀ f hD hf]
  exact orderUnitWeight_pos (ImaginaryQuadraticField D₀) f

/-- **The residue input from the Picard class-number relation.** -/
theorem orderZetaResidueInput_of_orderPicConductorRelation
    {classNumber weight : ℤ → ℝ}
    (hclass : ∀ (D₀ : ℤ) (f : ℕ) (hD : IsFundamentalDiscriminant D₀), 0 < f →
      letI : Fact (Irreducible (QuadPoly D₀)) :=
        ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
      classNumber (D₀ * (f : ℤ) ^ 2) = orderPicNumber (ImaginaryQuadraticField D₀) f)
    (hweight : ∀ (D₀ : ℤ) (f : ℕ) (hD : IsFundamentalDiscriminant D₀), 0 < f →
      letI : Fact (Irreducible (QuadPoly D₀)) :=
        ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
      weight (D₀ * (f : ℤ) ^ 2) = orderUnitWeight (ImaginaryQuadraticField D₀) f)
    (hpic : OrderPicConductorRelation) :
    OrderZetaResidueInput classNumber weight := by
  refine (orderConductorEulerProduct_iff_orderZetaResidueInput
    (classNumber := classNumber) (weight := weight) (L1 := treeL1)
    (fun _ _ => rfl) treeL1_orderInvariant
    (orderWeightPositive_of_eq_orderUnitWeight hweight)).mp ?_
  exact orderConductorEulerProduct_of_orderPicConductorRelation hclass hweight hpic

/-! ## 7. Exactness of the reduction -/

/-- Conversely, the order-conductor Euler product gives the Picard relation.
Thus the isolated relation is not an extra assumption: it is exactly the
order class-number content of the Euler product. -/
theorem orderPicConductorRelation_of_orderConductorEulerProduct
    {classNumber weight : ℤ → ℝ}
    (hclass : ∀ (D₀ : ℤ) (f : ℕ) (hD : IsFundamentalDiscriminant D₀), 0 < f →
      letI : Fact (Irreducible (QuadPoly D₀)) :=
        ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
      classNumber (D₀ * (f : ℤ) ^ 2) = orderPicNumber (ImaginaryQuadraticField D₀) f)
    (hweight : ∀ (D₀ : ℤ) (f : ℕ) (hD : IsFundamentalDiscriminant D₀), 0 < f →
      letI : Fact (Irreducible (QuadPoly D₀)) :=
        ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
      weight (D₀ * (f : ℤ) ^ 2) = orderUnitWeight (ImaginaryQuadraticField D₀) f)
    (heuler : OrderConductorEulerProduct classNumber weight treeL1 kroneckerRealChi) :
    OrderPicConductorRelation := by
  intro D₀ f hD hf
  letI : Fact (Irreducible (QuadPoly D₀)) :=
    ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
  let K := ImaginaryQuadraticField D₀
  have hDpos : 0 < D₀ := isFundamentalDiscriminant_pos hD
  have hmax : orderPicNumber K 1 / orderUnitWeight K 1 =
      Real.sqrt (D₀ : ℝ) * treeL1 D₀ / (2 * Real.pi) :=
    orderPicNumber_one_div_orderUnitWeight_one hD
  have h := heuler D₀ f hD hf
  rw [hclass D₀ f hD hf, hweight D₀ f hD hf,
    conductorProductOf_kroneckerRealChi D₀ f,
    treeL1_mul_sq hDpos hf,
    sqrt_int_mul_sq D₀ f hDpos.le] at h
  have hw1 : orderUnitWeight K 1 ≠ 0 := (orderUnitWeight_pos K 1).ne'
  have hwf : orderUnitWeight K f ≠ 0 := (orderUnitWeight_pos K f).ne'
  have hmax' : orderPicNumber (ImaginaryQuadraticField D₀) 1 /
      orderUnitWeight (ImaginaryQuadraticField D₀) 1 =
      Real.sqrt (D₀ : ℝ) * treeL1 D₀ / (2 * Real.pi) := hmax
  have hquot : orderPicNumber (ImaginaryQuadraticField D₀) f /
      orderUnitWeight (ImaginaryQuadraticField D₀) f =
      (f : ℝ) * (orderPicNumber (ImaginaryQuadraticField D₀) 1 /
        orderUnitWeight (ImaginaryQuadraticField D₀) 1) *
        orderConductorFactor D₀ f := by
    calc
      orderPicNumber (ImaginaryQuadraticField D₀) f /
          orderUnitWeight (ImaginaryQuadraticField D₀) f =
          (f : ℝ) * Real.sqrt (D₀ : ℝ) * treeL1 D₀ / (2 * Real.pi) *
            orderConductorFactor D₀ f := h
      _ = (f : ℝ) * (Real.sqrt (D₀ : ℝ) * treeL1 D₀ / (2 * Real.pi)) *
            orderConductorFactor D₀ f := by ring
      _ = (f : ℝ) * (orderPicNumber (ImaginaryQuadraticField D₀) 1 /
            orderUnitWeight (ImaginaryQuadraticField D₀) 1) *
            orderConductorFactor D₀ f := by rw [← hmax']
  have hquot' : orderPicNumber (ImaginaryQuadraticField D₀) f /
      orderUnitWeight (ImaginaryQuadraticField D₀) f =
      ((f : ℝ) * orderPicNumber (ImaginaryQuadraticField D₀) 1 *
        orderConductorFactor D₀ f) /
        orderUnitWeight (ImaginaryQuadraticField D₀) 1 := by
    rw [hquot]
    ring
  rw [div_eq_div_iff hwf hw1] at hquot'
  calc
    orderPicNumber (ImaginaryQuadraticField D₀) f *
        orderUnitWeight (ImaginaryQuadraticField D₀) 1 =
        ((f : ℝ) * orderPicNumber (ImaginaryQuadraticField D₀) 1 *
          orderConductorFactor D₀ f) *
          orderUnitWeight (ImaginaryQuadraticField D₀) f := hquot'
    _ = orderPicNumber (ImaginaryQuadraticField D₀) 1 *
          orderUnitWeight (ImaginaryQuadraticField D₀) f * (f : ℝ) *
          orderConductorFactor D₀ f := by ring

/-- **Exactness.**  Under the identification of `classNumber` and `weight` with
the order Picard number and order unit torsion, the Picard class-number
relation is equivalent to the order-conductor Euler product. -/
theorem orderConductorEulerProduct_iff_orderPicConductorRelation
    {classNumber weight : ℤ → ℝ}
    (hclass : ∀ (D₀ : ℤ) (f : ℕ) (hD : IsFundamentalDiscriminant D₀), 0 < f →
      letI : Fact (Irreducible (QuadPoly D₀)) :=
        ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
      classNumber (D₀ * (f : ℤ) ^ 2) = orderPicNumber (ImaginaryQuadraticField D₀) f)
    (hweight : ∀ (D₀ : ℤ) (f : ℕ) (hD : IsFundamentalDiscriminant D₀), 0 < f →
      letI : Fact (Irreducible (QuadPoly D₀)) :=
        ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
      weight (D₀ * (f : ℤ) ^ 2) = orderUnitWeight (ImaginaryQuadraticField D₀) f) :
    OrderConductorEulerProduct classNumber weight treeL1 kroneckerRealChi ↔
      OrderPicConductorRelation :=
  ⟨orderPicConductorRelation_of_orderConductorEulerProduct hclass hweight,
    orderConductorEulerProduct_of_orderPicConductorRelation hclass hweight⟩

/-- **The residue input is exactly the Picard class-number relation.**  This is
the precise sense in which `OrderPicConductorRelation` is the only remaining
input in `OrderZetaResidueInput`. -/
theorem orderZetaResidueInput_iff_orderPicConductorRelation
    {classNumber weight : ℤ → ℝ}
    (hclass : ∀ (D₀ : ℤ) (f : ℕ) (hD : IsFundamentalDiscriminant D₀), 0 < f →
      letI : Fact (Irreducible (QuadPoly D₀)) :=
        ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
      classNumber (D₀ * (f : ℤ) ^ 2) = orderPicNumber (ImaginaryQuadraticField D₀) f)
    (hweight : ∀ (D₀ : ℤ) (f : ℕ) (hD : IsFundamentalDiscriminant D₀), 0 < f →
      letI : Fact (Irreducible (QuadPoly D₀)) :=
        ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
      weight (D₀ * (f : ℤ) ^ 2) = orderUnitWeight (ImaginaryQuadraticField D₀) f) :
    OrderZetaResidueInput classNumber weight ↔ OrderPicConductorRelation := by
  constructor
  · intro hres
    exact orderPicConductorRelation_of_orderConductorEulerProduct hclass hweight
      ((orderConductorEulerProduct_iff_orderZetaResidueInput
        (classNumber := classNumber) (weight := weight) (L1 := treeL1)
        (fun _ _ => rfl) treeL1_orderInvariant
        (orderWeightPositive_of_eq_orderUnitWeight hweight)).mpr hres)
  · intro hpic
    exact orderZetaResidueInput_of_orderPicConductorRelation hclass hweight hpic

end

#print axioms conductorOrderToRingOfIntegers
#print axioms orderUnitWeight
#print axioms orderPicNumber_one_eq_classNumber
#print axioms orderUnitWeight_one_eq_torsionOrder
#print axioms orderPicNumber_one_div_orderUnitWeight_one
#print axioms orderPicExactSequence
#print axioms orderConductorEulerProduct_of_orderPicConductorRelation
#print axioms orderZetaResidueInput_of_orderPicConductorRelation
#print axioms orderPicConductorRelation_of_orderConductorEulerProduct
#print axioms orderZetaResidueInput_iff_orderPicConductorRelation

end Cogentic.RandomizedL27OrderResidue
