import Cogentic.RandomizedL27OrderResidue

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

/-!
# L27: the Picard group of the conductor order

`Cogentic.RandomizedL27OrderResidue` isolated the order class-number relation

`#Pic(O_f) · w(O_K) = #Pic(O_K) · w(O_f) · f · ∏_{p | f}(1 - χ(p)/p)`

as `OrderPicConductorRelation`, and recorded Mathlib's exact sequence
`(Submodule O_f 𝓞 K)ˣ → Pic(O_f) → Pic(O_K)`.

The present file pushes the exact-sequence analysis further.  We prove,
unconditionally, the cardinal decomposition

`#Pic(O_f) = #(image of Pic(O_f) → Pic(O_K)) · #(relative Picard group)`,

and we isolate the two genuinely arithmetic/algebraic inputs which are not
available in Mathlib:

* `OrderPicRestrictionSurjective`: the restriction map on Picard groups is
  surjective (the standard "extend ideals / choose a representative coprime to
  the conductor" fact), and
* `OrderRelativePicIndexFormula`: the relative Picard group has cardinality
  `f · ∏_{p|f}(1 - χ(p)/p) · w(O_f) / w(O_K)` (the standard order class-number
  index formula).  Its equivalent standard form `OrderUnitIndexFormula` reads
  `#Pic(𝓞 K/O_f) · [𝓞 K^× : O_f^×] = f · ∏_{p|f}(1 - χ(p)/p)`.

Mathlib's exact sequence is the honest one
`(Submodule O_f 𝓞 K)ˣ → Pic(O_f) → Pic(𝓞 K)`, whose kernel is the relative
Picard group: the unit group `O_f^×` appears inside the principal invertible
submodules, not as a separate quotient `O_K^×/O_f^×`.  The isolated relative
index formula is exactly the computation of this kernel.

We prove that these two inputs imply `OrderPicConductorRelation`, and
conversely that `OrderPicConductorRelation` together with surjectivity implies
the relative index formula.  Thus the isolated statement is exactly the missing
arithmetic content of the target, and is *not* the target itself.

We also treat the imaginary quadratic case explicitly: the unit rank is zero,
so all units of `𝓞 K` and of `O_f` are roots of unity, and the unit index is
the ratio of the two unit weights.  In particular `orderUnitWeight K f` is the
honest cardinality of `(O_f)ˣ` in that case.

No `sorry`, `admit`, `axiom`, or `native_decide` is used, and no class number,
weight or `L`-value is set to zero.
-/

namespace Cogentic.RandomizedL27OrderPic

open NumberField
open Cogentic.RandomizedL27OrderConductor
open Cogentic.RandomizedL27OrderResidue
open Cogentic.RandomizedL27ClassNumberTree
open Cogentic.RandomizedL27ConductorTree
open Cogentic.RandomizedL27ClassNumberFormula
open Cogentic.RandomizedL27HurwitzArithmetic
open Cogentic.RandomizedL27OrderZeta

noncomputable section

/-! ## 1. The algebra structure `O_f → 𝓞 K` -/

local instance conductorOrderAlgebra (K : Type*) [Field K] [NumberField K] (f : ℕ) :
    Algebra (conductorOrder K f) (𝓞 K) :=
  (conductorOrderToRingOfIntegers K f).toAlgebra

local instance conductorOrderFaithfulSMul (K : Type*) [Field K] [NumberField K] (f : ℕ) :
    FaithfulSMul (conductorOrder K f) (𝓞 K) := by
  rw [faithfulSMul_iff_injective_smul_one]
  intro x y h
  apply conductorOrderToRingOfIntegers_injective K f
  rw [← RingHom.algebraMap_toAlgebra (conductorOrderToRingOfIntegers K f)]
  simpa [Algebra.algebraMap_eq_smul_one] using h

/-! ## 2. The relative Picard group and its cardinality -/

/-- The relative Picard group `Pic(𝓞 K / O_f)`: the kernel of the restriction
map `Pic(O_f) → Pic(𝓞 K)`.  This is definitionally Mathlib's
`CommRing.Pic.relPic`. -/
def orderRelativePic (K : Type*) [Field K] [NumberField K] (f : ℕ) :
    Subgroup (CommRing.Pic (conductorOrder K f)) :=
  (CommRing.Pic.mapAlgebra (conductorOrder K f) (𝓞 K)).ker

/-- The cardinality of the relative Picard group, as a real number. -/
def orderRelativePicNumber (K : Type*) [Field K] [NumberField K] (f : ℕ) : ℝ :=
  (Nat.card (orderRelativePic K f) : ℝ)

/-- The cardinality of the image of `Pic(O_f) → Pic(𝓞 K)`, as a real number. -/
def orderPicImageNumber (K : Type*) [Field K] [NumberField K] (f : ℕ) : ℝ :=
  (Nat.card (CommRing.Pic.mapAlgebra (conductorOrder K f) (𝓞 K)).range : ℝ)

/-- **The exact-sequence cardinal decomposition.**
`#Pic(O_f) = #(image of the restriction map) · #(relative Picard group)`.

This is the cardinal form of the exactness of
`(Submodule O_f 𝓞 K)ˣ → Pic(O_f) → Pic(𝓞 K)` at `Pic(O_f)`, together with
Lagrange's theorem for the kernel. -/
theorem orderPicNumber_eq_image_mul_relative (K : Type*) [Field K] [NumberField K] (f : ℕ) :
    orderPicNumber K f = orderPicImageNumber K f * orderRelativePicNumber K f := by
  unfold orderPicNumber orderPicImageNumber orderRelativePicNumber
  have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup (orderRelativePic K f)
  have hquot : Nat.card
      (CommRing.Pic (conductorOrder K f) ⧸ orderRelativePic K f) =
      Nat.card (CommRing.Pic.mapAlgebra (conductorOrder K f) (𝓞 K)).range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange
      (CommRing.Pic.mapAlgebra (conductorOrder K f) (𝓞 K))).toEquiv
  rw [hcard, hquot]
  push_cast
  ring

/-- The image of the restriction map is the whole maximal-order Picard group
exactly when the restriction map is surjective. -/
theorem orderPicImageNumber_eq_of_surjective (K : Type*) [Field K] [NumberField K] (f : ℕ)
    (h : Function.Surjective (CommRing.Pic.mapAlgebra (conductorOrder K f) (𝓞 K))) :
    orderPicImageNumber K f = (Nat.card (CommRing.Pic (𝓞 K)) : ℝ) := by
  unfold orderPicImageNumber
  have hrange : (CommRing.Pic.mapAlgebra (conductorOrder K f) (𝓞 K)).range = ⊤ :=
    MonoidHom.range_eq_top.mpr h
  rw [hrange]
  congr 1
  exact Nat.card_congr Subgroup.topEquiv.toEquiv

/-- The cardinality of `Pic(𝓞 K)` equals the Picard number at `f = 1`. -/
theorem orderPicNumber_one_eq_card_picRingOfIntegers (K : Type*) [Field K] [NumberField K] :
    orderPicNumber K 1 = (Nat.card (CommRing.Pic (𝓞 K)) : ℝ) := by
  have h1 : orderPicNumber K 1 = (Nat.card (ClassGroup (conductorOrder K 1)) : ℝ) := by
    rw [orderPicNumber]
    exact congrArg (fun n : ℕ => (n : ℝ))
      (Nat.card_congr (ClassGroup.equivPic (conductorOrder K 1)).toEquiv.symm)
  have h2 : (Nat.card (ClassGroup (conductorOrder K 1)) : ℝ) =
      (Nat.card (ClassGroup (𝓞 K)) : ℝ) := by
    exact_mod_cast Nat.card_congr (ClassGroup.mulEquiv (conductorOrderOneRingEquiv K)).toEquiv
  have h3 : (Nat.card (ClassGroup (𝓞 K)) : ℝ) =
      (Nat.card (CommRing.Pic (𝓞 K)) : ℝ) := by
    exact_mod_cast Nat.card_congr (ClassGroup.equivPic (𝓞 K)).toEquiv
  rw [h1, h2, h3]

/-- **The exact-sequence decomposition, sharpened.**  If the restriction map is
surjective, then `#Pic(O_f) = #Pic(𝓞 K) · #Pic(𝓞 K / O_f)`. -/
theorem orderPicNumber_eq_orderPicNumber_one_mul_relative
    (K : Type*) [Field K] [NumberField K] (f : ℕ)
    (h : Function.Surjective (CommRing.Pic.mapAlgebra (conductorOrder K f) (𝓞 K))) :
    orderPicNumber K f = orderPicNumber K 1 * orderRelativePicNumber K f := by
  rw [orderPicNumber_eq_image_mul_relative, orderPicImageNumber_eq_of_surjective K f h,
    orderPicNumber_one_eq_card_picRingOfIntegers]

/-! ## 3. The isolated arithmetic inputs -/

/-- **The restriction map on Picard groups is surjective.**  For an order
`O_f ⊆ 𝓞 K`, every invertible `𝓞 K`-ideal class has a representative integral
ideal coprime to the conductor `f`; such a representative stays invertible over
`O_f`, so the restriction `Pic(O_f) → Pic(𝓞 K)` is onto.

This is the algebraic half of the exact sequence which is not available in
Mathlib. -/
def OrderPicRestrictionSurjective : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f : ℕ),
    Function.Surjective (CommRing.Pic.mapAlgebra (conductorOrder K f) (𝓞 K))

/-- **The relative index formula.**  The relative Picard group `Pic(𝓞 K / O_f)`
has cardinality

`f · ∏_{p | f}(1 - χ(p)/p) · w(O_f) / w(O_K)`.

Equivalently, with `[O_K^× : O_f^×] = w(O_K)/w(O_f)` in the imaginary
quadratic case, this is the standard order class-number index formula
`#Pic(𝓞 K/O_f) = f · ∏(1 - χ(p)/p) / [O_K^× : O_f^×]`.

This is the genuine arithmetic input: it is the computation of the relative
Picard group of the conductor order, and is exactly the "unit-index formula" in
its standard form. -/
def OrderRelativePicIndexFormula : Prop :=
  ∀ (D₀ : ℤ) (f : ℕ) (hD : IsFundamentalDiscriminant D₀), 0 < f →
    letI : Fact (Irreducible (QuadPoly D₀)) :=
      ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
    orderRelativePicNumber (ImaginaryQuadraticField D₀) f =
      (f : ℝ) * orderConductorFactor D₀ f *
        orderUnitWeight (ImaginaryQuadraticField D₀) f /
        orderUnitWeight (ImaginaryQuadraticField D₀) 1

/-! ## 4. The reduction to the order class-number relation -/

/-- **Main reduction.**  The surjectivity of the Picard restriction map and the
relative index formula imply `OrderPicConductorRelation`. -/
theorem orderPicConductorRelation_of_inputs
    (hsurj : OrderPicRestrictionSurjective)
    (hindex : OrderRelativePicIndexFormula) :
    OrderPicConductorRelation := by
  intro D₀ f hD hf
  letI : Fact (Irreducible (QuadPoly D₀)) :=
    ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
  let K := ImaginaryQuadraticField D₀
  have hcard : orderPicNumber K f = orderPicNumber K 1 * orderRelativePicNumber K f :=
    orderPicNumber_eq_orderPicNumber_one_mul_relative K f (hsurj K f)
  have hidx : orderRelativePicNumber K f = (f : ℝ) * orderConductorFactor D₀ f *
      orderUnitWeight K f / orderUnitWeight K 1 := hindex D₀ f hD hf
  have hw1 : orderUnitWeight K 1 ≠ 0 := (orderUnitWeight_pos K 1).ne'
  have hwf : orderUnitWeight K f ≠ 0 := (orderUnitWeight_pos K f).ne'
  rw [hcard, hidx]
  field_simp [hw1, hwf]
  ring

/-- **Converse direction.**  `OrderPicConductorRelation`, together with
surjectivity of the Picard restriction map, recovers the relative index
formula.  Hence the isolated formula is not weaker than the target: it is
exactly its arithmetic content. -/
theorem relativePicIndexFormula_of_orderPicConductorRelation
    (hsurj : OrderPicRestrictionSurjective)
    (hpic : OrderPicConductorRelation) :
    OrderRelativePicIndexFormula := by
  intro D₀ f hD hf
  letI : Fact (Irreducible (QuadPoly D₀)) :=
    ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
  let K := ImaginaryQuadraticField D₀
  have hcard : orderPicNumber K f = orderPicNumber K 1 * orderRelativePicNumber K f :=
    orderPicNumber_eq_orderPicNumber_one_mul_relative K f (hsurj K f)
  have hrel := hpic D₀ f hD hf
  have hclass : orderPicNumber K 1 ≠ 0 := by
    rw [orderPicNumber_one_eq_classNumber]
    exact_mod_cast NumberField.classNumber_ne_zero K
  have hw1 : orderUnitWeight K 1 ≠ 0 := (orderUnitWeight_pos K 1).ne'
  have hwf : orderUnitWeight K f ≠ 0 := (orderUnitWeight_pos K f).ne'
  rw [hcard] at hrel
  -- Divide the target relation by `#Pic(𝓞 K) · w(O_K)`.
  have hrel' : orderRelativePicNumber K f * orderUnitWeight K 1 =
      orderUnitWeight K f * (f : ℝ) * orderConductorFactor D₀ f := by
    have h2 : orderPicNumber K 1 * (orderRelativePicNumber K f * orderUnitWeight K 1) =
        orderPicNumber K 1 * (orderUnitWeight K f * (f : ℝ) * orderConductorFactor D₀ f) := by
      calc
        orderPicNumber K 1 * (orderRelativePicNumber K f * orderUnitWeight K 1) =
            (orderPicNumber K 1 * orderRelativePicNumber K f) * orderUnitWeight K 1 := by ring
        _ = orderPicNumber K 1 * orderUnitWeight K f * (f : ℝ) *
              orderConductorFactor D₀ f := hrel
        _ = orderPicNumber K 1 * (orderUnitWeight K f * (f : ℝ) *
              orderConductorFactor D₀ f) := by ring
    exact mul_left_cancel₀ hclass h2
  rw [eq_div_iff hw1]
  rw [hrel']
  ring

/-- **Exactness of the isolation.**  Under the (standard) surjectivity of the
Picard restriction map, the order class-number relation and the relative index
formula are equivalent. -/
theorem orderPicConductorRelation_iff_relativePicIndexFormula
    (hsurj : OrderPicRestrictionSurjective) :
    OrderPicConductorRelation ↔ OrderRelativePicIndexFormula :=
  ⟨relativePicIndexFormula_of_orderPicConductorRelation hsurj,
    orderPicConductorRelation_of_inputs hsurj⟩

/-! ## 5. Imaginary quadratic orders: units are roots of unity -/

/-- The unit rank of an imaginary quadratic field is zero. -/
theorem units_rank_imaginaryQuadratic {D : ℤ} (hD : 0 < D)
    [Fact (Irreducible (QuadPoly D))] :
    NumberField.Units.rank (ImaginaryQuadraticField D) = 0 := by
  unfold NumberField.Units.rank
  have hcard : Fintype.card (NumberField.InfinitePlace (ImaginaryQuadraticField D)) = 1 := by
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      nrRealPlaces_eq_zero hD, nrComplexPlaces_eq_one hD]
  rw [hcard]

/-- If the unit rank is zero then the units of the maximal order are torsion. -/
theorem torsion_units_eq_top_of_rank_zero (K : Type*) [Field K] [NumberField K]
    (hrank : NumberField.Units.rank K = 0) :
    CommGroup.torsion (𝓞 K)ˣ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  -- Dirichlet's unit theorem: a unit is a root of unity times a product over
  -- `Fin (rank K)`.  If the rank is zero the product is empty.
  obtain ⟨⟨ζ, η⟩, hx, -⟩ := NumberField.Units.exist_unique_eq_mul_prod K x
  have hη : η = 0 := by
    funext i
    exact Fin.elim0 (hrank ▸ i)
  rw [hη] at hx
  simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one] at hx
  rw [hx]
  exact ζ.2

/-- The units of `𝓞 K` are torsion for an imaginary quadratic field. -/
theorem torsion_units_eq_top_imaginaryQuadratic {D : ℤ} (hD : 0 < D)
    [Fact (Irreducible (QuadPoly D))] :
    CommGroup.torsion (𝓞 (ImaginaryQuadraticField D))ˣ = ⊤ :=
  torsion_units_eq_top_of_rank_zero _ (units_rank_imaginaryQuadratic hD)

/-- If the maximal-order units are torsion, then the units of every conductor
order are torsion: `O_f^×` embeds into `(𝓞 K)ˣ`. -/
theorem torsion_conductorUnits_eq_top (K : Type*) [Field K] [NumberField K] (f : ℕ)
    (htors : CommGroup.torsion (𝓞 K)ˣ = ⊤) :
    CommGroup.torsion (conductorOrder K f)ˣ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  let u : (conductorOrder K f)ˣ →* (𝓞 K)ˣ :=
    Units.map (conductorOrderToRingOfIntegers K f).toMonoidHom
  have hinj : Function.Injective u := by
    intro a b h
    ext
    exact congrArg (fun z : (𝓞 K)ˣ => ((z : 𝓞 K) : K)) h
  have hx : IsOfFinOrder (u x) := by
    rw [← CommGroup.mem_torsion, htors]
    exact Subgroup.mem_top _
  rw [isOfFinOrder_iff_pow_eq_one] at hx
  obtain ⟨n, hnpos, hn⟩ := hx
  rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
  exact ⟨n, hnpos, hinj (by rw [map_pow, hn, map_one])⟩

/-- For an imaginary quadratic order, `orderUnitWeight` is the honest
cardinality of the unit group: all units are roots of unity. -/
theorem orderUnitWeight_eq_card_units_imaginaryQuadratic {D : ℤ} (hD : 0 < D)
    [Fact (Irreducible (QuadPoly D))] (f : ℕ) :
    orderUnitWeight (ImaginaryQuadraticField D) f =
      (Nat.card (conductorOrder (ImaginaryQuadraticField D) f)ˣ : ℝ) := by
  unfold orderUnitWeight
  have htors : CommGroup.torsion (conductorOrder (ImaginaryQuadraticField D) f)ˣ = ⊤ :=
    torsion_conductorUnits_eq_top _ f (torsion_units_eq_top_imaginaryQuadratic hD)
  rw [htors]
  congr 1
  exact Nat.card_congr Subgroup.topEquiv.toEquiv

/-- The corresponding statement at `f = 1`. -/
theorem orderUnitWeight_one_eq_card_units_imaginaryQuadratic {D : ℤ} (hD : 0 < D)
    [Fact (Irreducible (QuadPoly D))] :
    orderUnitWeight (ImaginaryQuadraticField D) 1 =
      (Nat.card (𝓞 (ImaginaryQuadraticField D))ˣ : ℝ) := by
  rw [orderUnitWeight_one_eq_torsionOrder]
  unfold NumberField.Units.torsionOrder NumberField.Units.torsion
  rw [torsion_units_eq_top_imaginaryQuadratic hD]
  congr 1
  exact Nat.card_congr Subgroup.topEquiv.toEquiv

/-! ## 6. The unit index in the imaginary quadratic case -/

/-- The image of `O_f^×` in `(𝓞 K)ˣ` under the inclusion `O_f → 𝓞 K`. -/
def orderUnitSubgroup (K : Type*) [Field K] [NumberField K] (f : ℕ) :
    Subgroup (𝓞 K)ˣ :=
  (Units.map (conductorOrderToRingOfIntegers K f).toMonoidHom).range

/-- The range of the unit inclusion is isomorphic to the unit group of `O_f`. -/
theorem card_orderUnitSubgroup (K : Type*) [Field K] [NumberField K] (f : ℕ) :
    Nat.card (orderUnitSubgroup K f) = Nat.card (conductorOrder K f)ˣ := by
  let u : (conductorOrder K f)ˣ →* (𝓞 K)ˣ :=
    Units.map (conductorOrderToRingOfIntegers K f).toMonoidHom
  have hinj : Function.Injective u := by
    intro a b h
    ext
    exact congrArg (fun z : (𝓞 K)ˣ => ((z : 𝓞 K) : K)) h
  have hbij : Function.Bijective u.rangeRestrict :=
    ⟨(u.rangeRestrict_injective_iff).mpr hinj, u.rangeRestrict_surjective⟩
  change Nat.card u.range = Nat.card (conductorOrder K f)ˣ
  exact (Nat.card_congr (Equiv.ofBijective u.rangeRestrict hbij)).symm

/-- **The imaginary quadratic unit index.**  The index of `O_f^×` in `𝓞 K^×`
is the ratio of the two unit weights. -/
theorem unit_index_eq_weight_ratio_imaginaryQuadratic {D : ℤ} (hD : 0 < D)
    [Fact (Irreducible (QuadPoly D))] (f : ℕ) :
    ((orderUnitSubgroup (ImaginaryQuadraticField D) f).index : ℝ) *
        orderUnitWeight (ImaginaryQuadraticField D) f =
      orderUnitWeight (ImaginaryQuadraticField D) 1 := by
  let K := ImaginaryQuadraticField D
  have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup (orderUnitSubgroup K f)
  have hcard' : Nat.card (𝓞 K)ˣ =
      (orderUnitSubgroup K f).index * Nat.card (conductorOrder K f)ˣ := by
    rw [hcard, ← Subgroup.index_eq_card, card_orderUnitSubgroup]
  have h1 := orderUnitWeight_one_eq_card_units_imaginaryQuadratic (D := D) hD
  have hf := orderUnitWeight_eq_card_units_imaginaryQuadratic (D := D) hD f
  rw [h1, hf]
  exact_mod_cast hcard'.symm

/-! ## 7. The case `f = 1`: the two orders coincide -/

/-- The algebra map `O_1 → 𝓞 K` is the canonical ring homomorphism. -/
theorem algebraMap_conductorOrder_one (K : Type*) [Field K] [NumberField K] :
    algebraMap (conductorOrder K 1) (𝓞 K) = conductorOrderToRingOfIntegers K 1 :=
  RingHom.algebraMap_toAlgebra _

/-- The Picard restriction map at `f = 1` is the map induced by the ring
isomorphism `O_1 ≃+* 𝓞 K`, hence it is surjective. -/
theorem picMapAlgebra_surjective_one (K : Type*) [Field K] [NumberField K] :
    Function.Surjective (CommRing.Pic.mapAlgebra (conductorOrder K 1) (𝓞 K)) := by
  let e := conductorOrderOneRingEquiv K
  have he : e.toRingHom = conductorOrderToRingOfIntegers K 1 := by
    ext x
    rfl
  let F : CommRing.Pic (conductorOrder K 1) →* CommRing.Pic (𝓞 K) :=
    CommRing.Pic.mapRingHom e.toRingHom
  let G : CommRing.Pic (𝓞 K) →* CommRing.Pic (conductorOrder K 1) :=
    CommRing.Pic.mapRingHom e.symm.toRingHom
  have hFG : F.comp G = MonoidHom.id (CommRing.Pic (𝓞 K)) := by
    rw [CommRing.Pic.mapRingHom_comp_mapRingHom]
    have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id (𝓞 K) := by
      ext x
      simp
    rw [hcomp, CommRing.Pic.mapRingHom_id]
  have hF : F = CommRing.Pic.mapAlgebra (conductorOrder K 1) (𝓞 K) := by
    unfold F
    rw [he, ← CommRing.Pic.mapRingHom_algebraMap, algebraMap_conductorOrder_one]
  rw [← hF]
  intro y
  refine ⟨G y, ?_⟩
  have := congrArg (fun h : CommRing.Pic (𝓞 K) →* CommRing.Pic (𝓞 K) => h y) hFG
  simpa [F, G, MonoidHom.comp_apply] using this

/-- **The relative Picard group at `f = 1` is trivial.** -/
theorem orderRelativePicNumber_one (K : Type*) [Field K] [NumberField K] :
    orderRelativePicNumber K 1 = 1 := by
  have hcard := orderPicNumber_eq_orderPicNumber_one_mul_relative K 1
    (picMapAlgebra_surjective_one K)
  have hpos : orderPicNumber K 1 ≠ 0 := by
    rw [orderPicNumber_one_eq_classNumber]
    exact_mod_cast NumberField.classNumber_ne_zero K
  have h : orderPicNumber K 1 * orderRelativePicNumber K 1 = orderPicNumber K 1 := hcard.symm
  refine mul_left_cancel₀ hpos ?_
  simpa using h

/-- The target relation holds at `f = 1`, where the two orders coincide. -/
theorem orderPicConductorRelation_at_one {D₀ : ℤ} (hD : IsFundamentalDiscriminant D₀)
    [Fact (Irreducible (QuadPoly D₀))] :
    orderPicNumber (ImaginaryQuadraticField D₀) 1 *
        orderUnitWeight (ImaginaryQuadraticField D₀) 1 =
      orderPicNumber (ImaginaryQuadraticField D₀) 1 *
        orderUnitWeight (ImaginaryQuadraticField D₀) 1 * (1 : ℝ) *
          orderConductorFactor D₀ 1 := by
  rw [orderConductorFactor]
  simp only [Nat.primeFactors_one, Finset.prod_empty]
  ring

/-- The relative index formula holds at `f = 1`; both sides equal `1`. -/
theorem relativePicIndexFormula_one {D₀ : ℤ} (hD : IsFundamentalDiscriminant D₀)
    [Fact (Irreducible (QuadPoly D₀))] :
    orderRelativePicNumber (ImaginaryQuadraticField D₀) 1 =
      (1 : ℝ) * orderConductorFactor D₀ 1 *
        orderUnitWeight (ImaginaryQuadraticField D₀) 1 /
        orderUnitWeight (ImaginaryQuadraticField D₀) 1 := by
  rw [orderRelativePicNumber_one]
  have hw : orderUnitWeight (ImaginaryQuadraticField D₀) 1 ≠ 0 :=
    (orderUnitWeight_pos _ 1).ne'
  rw [orderConductorFactor]
  simp only [Nat.primeFactors_one, Finset.prod_empty, one_mul, mul_one]
  field_simp [hw]

/-! ## 8. The standard unit-index form of the missing input -/

/-- **The relative index formula in unit-index form.**  For every imaginary
quadratic order,

`#Pic(𝓞 K / O_f) · [𝓞 K^× : O_f^×] = f · ∏_{p | f}(1 - χ(p)/p)`.

This is the standard order class-number formula in the form in which it is
usually stated: the relative Picard number times the unit index equals the
conductor norm.  It is equivalent to `OrderRelativePicIndexFormula`. -/
def OrderUnitIndexFormula : Prop :=
  ∀ (D₀ : ℤ) (f : ℕ) (hD : IsFundamentalDiscriminant D₀), 0 < f →
    letI : Fact (Irreducible (QuadPoly D₀)) :=
      ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
    orderRelativePicNumber (ImaginaryQuadraticField D₀) f *
        (((orderUnitSubgroup (ImaginaryQuadraticField D₀) f).index : ℝ)) =
      (f : ℝ) * orderConductorFactor D₀ f

/-- The relative index formula implies its unit-index form, using the explicit
imaginary quadratic unit index `[𝓞 K^× : O_f^×] = w(O_K)/w(O_f)`. -/
theorem unitIndexFormula_of_relativePicIndexFormula
    (hindex : OrderRelativePicIndexFormula) : OrderUnitIndexFormula := by
  intro D₀ f hD hf
  letI : Fact (Irreducible (QuadPoly D₀)) :=
    ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
  let K := ImaginaryQuadraticField D₀
  have hidx := hindex D₀ f hD hf
  have hunit := unit_index_eq_weight_ratio_imaginaryQuadratic (isFundamentalDiscriminant_pos hD) f
  have hw1 : orderUnitWeight K 1 ≠ 0 := (orderUnitWeight_pos K 1).ne'
  have hidxne : ((orderUnitSubgroup K f).index : ℝ) ≠ 0 := by
    intro h0
    have : (0 : ℝ) = orderUnitWeight K 1 := by
      rw [← hunit, h0, zero_mul]
    exact hw1 this.symm
  calc
    orderRelativePicNumber K f * ((orderUnitSubgroup K f).index : ℝ) =
        ((f : ℝ) * orderConductorFactor D₀ f * orderUnitWeight K f /
            orderUnitWeight K 1) * ((orderUnitSubgroup K f).index : ℝ) := by rw [hidx]
    _ = (f : ℝ) * orderConductorFactor D₀ f *
          (orderUnitWeight K f * ((orderUnitSubgroup K f).index : ℝ)) /
            orderUnitWeight K 1 := by ring
    _ = (f : ℝ) * orderConductorFactor D₀ f := by
      rw [show orderUnitWeight K f * ((orderUnitSubgroup K f).index : ℝ) =
          orderUnitWeight K 1 by rw [mul_comm, hunit]]
      field_simp [hw1]

/-- Conversely, the unit-index form implies the relative index formula. -/
theorem relativePicIndexFormula_of_unitIndexFormula
    (hunit : OrderUnitIndexFormula) : OrderRelativePicIndexFormula := by
  intro D₀ f hD hf
  letI : Fact (Irreducible (QuadPoly D₀)) :=
    ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
  let K := ImaginaryQuadraticField D₀
  have hidx := hunit D₀ f hD hf
  have hunitrel := unit_index_eq_weight_ratio_imaginaryQuadratic (isFundamentalDiscriminant_pos hD) f
  have hw1 : orderUnitWeight K 1 ≠ 0 := (orderUnitWeight_pos K 1).ne'
  rw [eq_div_iff hw1]
  calc
    orderRelativePicNumber K f * orderUnitWeight K 1 =
        orderRelativePicNumber K f *
          (((orderUnitSubgroup K f).index : ℝ) * orderUnitWeight K f) := by rw [hunitrel]
    _ = orderRelativePicNumber K f * ((orderUnitSubgroup K f).index : ℝ) *
          orderUnitWeight K f := by ring
    _ = ((f : ℝ) * orderConductorFactor D₀ f) * orderUnitWeight K f := by rw [hidx]
    _ = (f : ℝ) * orderConductorFactor D₀ f * orderUnitWeight K f := by ring

/-- The two forms of the isolated input are equivalent. -/
theorem relativePicIndexFormula_iff_unitIndexFormula :
    OrderRelativePicIndexFormula ↔ OrderUnitIndexFormula :=
  ⟨unitIndexFormula_of_relativePicIndexFormula, relativePicIndexFormula_of_unitIndexFormula⟩

/-- **The target is equivalent to the standard unit-index formula**, under the
standard surjectivity of the Picard restriction map. -/
theorem orderPicConductorRelation_iff_unitIndexFormula
    (hsurj : OrderPicRestrictionSurjective) :
    OrderPicConductorRelation ↔ OrderUnitIndexFormula :=
  (orderPicConductorRelation_iff_relativePicIndexFormula hsurj).trans
    relativePicIndexFormula_iff_unitIndexFormula

/-- **Main reduction, in the standard unit-index form.** -/
theorem orderPicConductorRelation_of_unitIndexFormula
    (hsurj : OrderPicRestrictionSurjective)
    (hunit : OrderUnitIndexFormula) :
    OrderPicConductorRelation :=
  orderPicConductorRelation_of_inputs hsurj
    (relativePicIndexFormula_of_unitIndexFormula hunit)

end

#print axioms orderPicNumber_eq_image_mul_relative
#print axioms orderPicNumber_eq_orderPicNumber_one_mul_relative
#print axioms orderPicConductorRelation_of_inputs
#print axioms relativePicIndexFormula_of_orderPicConductorRelation
#print axioms units_rank_imaginaryQuadratic
#print axioms torsion_units_eq_top_imaginaryQuadratic
#print axioms orderUnitWeight_eq_card_units_imaginaryQuadratic
#print axioms unit_index_eq_weight_ratio_imaginaryQuadratic
#print axioms picMapAlgebra_surjective_one
#print axioms orderRelativePicNumber_one
#print axioms unitIndexFormula_of_relativePicIndexFormula
#print axioms relativePicIndexFormula_of_unitIndexFormula
#print axioms orderPicConductorRelation_of_unitIndexFormula

end Cogentic.RandomizedL27OrderPic
