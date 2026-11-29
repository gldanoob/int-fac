import Cogentic.RandomizedL27OrderPic

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

/-!
# L27: surjectivity of `Pic(O_f) → Pic(𝓞 K)` for the conductor order

`Cogentic.RandomizedL27OrderPic` isolated the restriction map

`Pic(O_f) → Pic(𝓞 K)`  (induced by `O_f = ℤ + f·𝓞 K ⊆ 𝓞 K`)

and used its surjectivity, together with the relative Picard index formula, to
derive the order class-number relation `OrderPicConductorRelation`.

This file isolates the two standard ingredients of the surjectivity proof and
reduces the target to them:

* `RepresentativeCoprimeTo`: every class in `Pic(𝓞 K)` has an integral ideal
  representative `I` which is coprime to the conductor `f·𝓞 K`.  This is the
  arithmetic input ("move a class to one coprime to `f`").

* `CoprimeContractionIsInvertible`: the ring-theoretic standard lemma that for
  an `𝓞 K`-ideal `I` coprime to `f·𝓞 K`, the contraction `I ∩ O_f` is an
  invertible `O_f`-module.  (Equivalently, `O_f`-ideals coprime to the
  conductor are invertible.)

From these two inputs we prove, unconditionally, that the restriction map is
surjective.  The proof constructs the `O_f`-module `J = I ∩ O_f`, records the
two elementary identities

* `J + f·𝓞 K = O_f`  (`contraction_sup_conductor`), and
* `𝓞 K · J = I`  (`top_mul_contraction`),

and shows that the multiplication map

`𝓞 K ⊗[O_f] J → I`

is an isomorphism of `𝓞 K`-modules: it is surjective by the second identity,
and `I` is an invertible `𝓞 K`-module, so any surjection onto it from an
invertible module is bijective.  Hence `Pic(O_f) → Pic(𝓞 K)` hits the class
of `I`, and therefore every class of `Pic(𝓞 K)`.

We also prove `RepresentativeCoprimeTo K 1` unconditionally (at `f = 1` the
conductor is the unit ideal, so coprimality is automatic), and record that at
`f = 1` the whole statement is already known (`picMapAlgebra_surjective_one`).

No `sorry`, `admit`, `axiom`, or `native_decide` is used.  The two isolated
inputs are explicit `Prop`-valued hypotheses; they are not the target.
-/

namespace Cogentic.RandomizedL27OrderPicSurj

open NumberField
open Cogentic.RandomizedL27OrderConductor
open Cogentic.RandomizedL27OrderResidue
open Cogentic.RandomizedL27OrderPic
open scoped TensorProduct

noncomputable section

variable (K : Type*) [Field K] [NumberField K] (f : ℕ)

/-! ## 1. The algebra structure `O_f → 𝓞 K` -/

local instance conductorOrderAlgebra : Algebra (conductorOrder K f) (𝓞 K) :=
  (conductorOrderToRingOfIntegers K f).toAlgebra

local instance conductorOrderFaithfulSMul : FaithfulSMul (conductorOrder K f) (𝓞 K) := by
  rw [faithfulSMul_iff_injective_smul_one]
  intro x y h
  apply conductorOrderToRingOfIntegers_injective K f
  rw [← RingHom.algebraMap_toAlgebra (conductorOrderToRingOfIntegers K f)]
  simpa [Algebra.algebraMap_eq_smul_one] using h

/-! ## 2. The conductor ideal and the contraction `I ∩ O_f` -/

/-- The conductor ideal `f·𝓞 K`. -/
def conductorIdeal : Ideal (𝓞 K) :=
  Ideal.span {(f : 𝓞 K)}

/-- The contraction `I ∩ O_f` of an `𝓞 K`-ideal `I`, as an `O_f`-submodule of
`𝓞 K`. -/
def contraction (I : Ideal (𝓞 K)) :
    Submodule (conductorOrder K f) (𝓞 K) :=
  I.restrictScalars (conductorOrder K f) ⊓ 1

theorem mem_contraction {I : Ideal (𝓞 K)} {x : 𝓞 K} :
    x ∈ contraction K f I ↔ x ∈ I ∧ x ∈ (1 : Submodule (conductorOrder K f) (𝓞 K)) := by
  rw [contraction, Submodule.mem_inf, Submodule.restrictScalars_mem]

/-- `f·𝓞 K` is contained in `O_f = ℤ + f·𝓞 K`. -/
theorem conductorIdeal_le_one :
    (conductorIdeal K f).restrictScalars (conductorOrder K f) ≤
      (1 : Submodule (conductorOrder K f) (𝓞 K)) := by
  intro x hx
  rw [Submodule.mem_one]
  have hx' : x ∈ Ideal.span ({(f : 𝓞 K)} : Set (𝓞 K)) := hx
  rw [Ideal.mem_span_singleton] at hx'
  obtain ⟨y, hy⟩ := hx'
  refine ⟨⟨(x : K), ?_⟩, ?_⟩
  · rw [hy]
    refine ⟨0, y, ?_⟩
    push_cast
    simp only [zero_add]
    rfl
  · rw [RingHom.algebraMap_toAlgebra]
    exact Subtype.ext rfl

/-! ## 3. The two ideal identities -/

/-- **Coprimality passes to the contraction.**  If `I + f·𝓞 K = 𝓞 K`, then
`(I ∩ O_f) + f·𝓞 K = O_f`. -/
theorem contraction_sup_conductor
    {I : Ideal (𝓞 K)} (h : I ⊔ conductorIdeal K f = ⊤) :
    contraction K f I ⊔ (conductorIdeal K f).restrictScalars (conductorOrder K f) =
      (1 : Submodule (conductorOrder K f) (𝓞 K)) := by
  apply le_antisymm
  · exact sup_le inf_le_right (conductorIdeal_le_one K f)
  · intro x hx
    rw [Submodule.mem_one] at hx
    obtain ⟨r, rfl⟩ := hx
    have htop : (algebraMap (conductorOrder K f) (𝓞 K) r) ∈
        (I ⊔ conductorIdeal K f) := by
      rw [h]; exact Submodule.mem_top
    rw [Submodule.mem_sup] at htop
    obtain ⟨i, hi, c, hc, hsum⟩ := htop
    have hcR : c ∈ (1 : Submodule (conductorOrder K f) (𝓞 K)) :=
      conductorIdeal_le_one K f hc
    have hxR : algebraMap (conductorOrder K f) (𝓞 K) r ∈
        (1 : Submodule (conductorOrder K f) (𝓞 K)) :=
      Submodule.algebraMap_mem (A := 𝓞 K) r
    have hiR : i ∈ (1 : Submodule (conductorOrder K f) (𝓞 K)) := by
      have hsub : i = algebraMap (conductorOrder K f) (𝓞 K) r - c := by
        rw [← hsum]; abel
      rw [hsub]
      exact Submodule.sub_mem _ hxR hcR
    have hicont : i ∈ contraction K f I :=
      (mem_contraction K f).mpr ⟨hi, hiR⟩
    have hcS : c ∈ (conductorIdeal K f).restrictScalars (conductorOrder K f) := hc
    rw [← hsum]
    exact Submodule.add_mem_sup hicont hcS

/-- **`𝓞 K · (I ∩ O_f) = I`.**  The contraction generates the original ideal as
an `𝓞 K`-module. -/
theorem top_mul_contraction
    {I : Ideal (𝓞 K)} (h : I ⊔ conductorIdeal K f = ⊤) :
    (⊤ : Submodule (conductorOrder K f) (𝓞 K)) * contraction K f I =
      I.restrictScalars (conductorOrder K f) := by
  apply le_antisymm
  · rw [Submodule.mul_le]
    intro s _ j hj
    obtain ⟨hjI, -⟩ := (mem_contraction K f).mp hj
    exact I.mul_mem_left s hjI
  · intro i hi
    have htop : (1 : 𝓞 K) ∈ (I ⊔ conductorIdeal K f) := by
      rw [h]; exact Submodule.mem_top
    rw [Submodule.mem_sup] at htop
    obtain ⟨j0, hj0, x0, hx0, hsum⟩ := htop
    have hx0R : x0 ∈ (1 : Submodule (conductorOrder K f) (𝓞 K)) :=
      conductorIdeal_le_one K f hx0
    have hx0' : x0 ∈ Ideal.span ({(f : 𝓞 K)} : Set (𝓞 K)) := hx0
    rw [Ideal.mem_span_singleton] at hx0'
    obtain ⟨s0, hs0⟩ := hx0'
    have hj0R : j0 ∈ (1 : Submodule (conductorOrder K f) (𝓞 K)) := by
      have hsub : j0 = (1 : 𝓞 K) - x0 := by
        rw [← hsum]; abel
      rw [hsub]
      exact Submodule.sub_mem _ (Submodule.algebraMap_mem (A := 𝓞 K) (1 : conductorOrder K f)) hx0R
    have hj0cont : j0 ∈ contraction K f I :=
      (mem_contraction K f).mpr ⟨hj0, hj0R⟩
    have hfI : (f : 𝓞 K) * (i * s0) ∈ contraction K f I := by
      rw [mem_contraction K f]
      refine ⟨?_, ?_⟩
      · exact I.mul_mem_left (f : 𝓞 K) (by
          simpa [mul_comm] using I.mul_mem_left s0 hi)
      · apply conductorIdeal_le_one K f
        have hmem : (f : 𝓞 K) * (i * s0) ∈ conductorIdeal K f := by
          rw [conductorIdeal, Ideal.mem_span_singleton]
          exact ⟨i * s0, rfl⟩
        exact hmem
    have hdecomp : i = i * j0 + (f : 𝓞 K) * (i * s0) := by
      have h1 : i = i * j0 + i * x0 := by
        rw [← mul_add, hsum, mul_one]
      nth_rewrite 1 [h1]
      rw [hs0]
      ring
    rw [hdecomp]
    have hterm1 : i * j0 ∈ (⊤ : Submodule (conductorOrder K f) (𝓞 K)) * contraction K f I :=
      Submodule.mul_mem_mul (show i ∈ (⊤ : Submodule (conductorOrder K f) (𝓞 K)) from Submodule.mem_top)
        hj0cont
    have hterm2 : (f : 𝓞 K) * (i * s0) ∈
        (⊤ : Submodule (conductorOrder K f) (𝓞 K)) * contraction K f I := by
      have h1 : (1 : 𝓞 K) * ((f : 𝓞 K) * (i * s0)) ∈
          (⊤ : Submodule (conductorOrder K f) (𝓞 K)) * contraction K f I :=
        Submodule.mul_mem_mul
          (show (1 : 𝓞 K) ∈ (⊤ : Submodule (conductorOrder K f) (𝓞 K)) from Submodule.mem_top)
          hfI
      simpa using h1
    simpa [sup_idem] using Submodule.add_mem_sup hterm1 hterm2

/-! ## 4. The isolated inputs -/

/-- **Coprime representative.**  Every class in `Pic(𝓞 K)` has an invertible
integral ideal representative coprime to the conductor `f·𝓞 K`.

This is the standard arithmetic step ("multiply a class by a principal ideal to
make it coprime to `f`"). -/
def RepresentativeCoprimeTo : Prop :=
  ∀ N : CommRing.Pic (𝓞 K),
    ∃ I : Ideal (𝓞 K), Module.Invertible (𝓞 K) I ∧
      Nonempty (N ≃ₗ[𝓞 K] I) ∧ I ⊔ conductorIdeal K f = ⊤

/-- **Coprime contractions are invertible.**  For an invertible `𝓞 K`-ideal `I`
coprime to the conductor, the contraction `I ∩ O_f` is an invertible
`O_f`-module.

This is the standard order-theoretic lemma: at primes not dividing `f` the
order `O_f` and `𝓞 K` have the same localisation, where every ideal is
principal; at primes dividing `f` coprimality forces the ideal to be the unit
ideal. -/
def CoprimeContractionIsInvertible : Prop :=
  ∀ (I : Ideal (𝓞 K)), Module.Invertible (𝓞 K) I →
    I ⊔ conductorIdeal K f = ⊤ →
    Module.Invertible (conductorOrder K f) ↥(contraction K f I)

/-! ## 5. The multiplication map `𝓞 K ⊗[O_f] (I ∩ O_f) → I` -/

/-- The `O_f`-bilinear multiplication map underlying `𝓞 K ⊗[O_f] J → I`. -/
def mulBilin (I : Ideal (𝓞 K)) :
    𝓞 K →ₗ[𝓞 K] ↥(contraction K f I) →ₗ[conductorOrder K f] ↥I where
  toFun s :=
    { toFun := fun j => ⟨s * (j : 𝓞 K), I.mul_mem_left s ((mem_contraction K f).mp j.2).1⟩
      map_add' := by
        intro j₁ j₂
        ext
        simp [mul_add]
      map_smul' := by
        intro r j
        apply Subtype.ext
        simp only [Submodule.coe_smul, Submodule.coe_smul_of_tower, Algebra.smul_def,
          RingHom.id_apply]
        ring }
  map_add' := by
    intro s₁ s₂
    ext j
    simp [add_mul]
  map_smul' := by
    intro c s
    refine LinearMap.ext fun j => ?_
    refine Subtype.ext ?_
    show (c * s) * (j : 𝓞 K) = c * (s * (j : 𝓞 K))
    ring

/-- The multiplication map `𝓞 K ⊗[O_f] (I ∩ O_f) → I` of `𝓞 K`-modules. -/
def mulLin (I : Ideal (𝓞 K)) :
    𝓞 K ⊗[conductorOrder K f] ↥(contraction K f I) →ₗ[𝓞 K] ↥I :=
  TensorProduct.AlgebraTensorModule.lift (mulBilin K f I)

theorem coe_mulLin_tmul (I : Ideal (𝓞 K)) (s : 𝓞 K) (j : ↥(contraction K f I)) :
    (mulLin K f I (s ⊗ₜ[conductorOrder K f] j) : 𝓞 K) = s * (j : 𝓞 K) := by
  rw [mulLin, TensorProduct.AlgebraTensorModule.lift_tmul]
  rfl

/-- **Surjectivity of the multiplication map.**  This uses the two identities
`J + f·𝓞 K = O_f` and `f·I ⊆ J`. -/
theorem mulLin_surjective {I : Ideal (𝓞 K)} (h : I ⊔ conductorIdeal K f = ⊤) :
    Function.Surjective (mulLin K f I) := by
  intro i
  have htop : (1 : 𝓞 K) ∈ (I ⊔ conductorIdeal K f) := by
    rw [h]; exact Submodule.mem_top
  rw [Submodule.mem_sup] at htop
  obtain ⟨j0, hj0, x0, hx0, hsum⟩ := htop
  have hx0R : x0 ∈ (1 : Submodule (conductorOrder K f) (𝓞 K)) :=
    conductorIdeal_le_one K f hx0
  have hx0' : x0 ∈ Ideal.span ({(f : 𝓞 K)} : Set (𝓞 K)) := hx0
  rw [Ideal.mem_span_singleton] at hx0'
  obtain ⟨s0, hs0⟩ := hx0'
  have hj0R : j0 ∈ (1 : Submodule (conductorOrder K f) (𝓞 K)) := by
    have hsub : j0 = (1 : 𝓞 K) - x0 := by
      rw [← hsum]; abel
    rw [hsub]
    exact Submodule.sub_mem _ (Submodule.algebraMap_mem (A := 𝓞 K) (1 : conductorOrder K f)) hx0R
  have hj0cont : j0 ∈ contraction K f I :=
    (mem_contraction K f).mpr ⟨hj0, hj0R⟩
  have hfI : (f : 𝓞 K) * (i.1 * s0) ∈ contraction K f I := by
    rw [mem_contraction K f]
    refine ⟨?_, ?_⟩
    · exact I.mul_mem_left (f : 𝓞 K) (by
        simpa [mul_comm] using I.mul_mem_left s0 i.2)
    · apply conductorIdeal_le_one K f
      have hmem : (f : 𝓞 K) * (i.1 * s0) ∈ conductorIdeal K f := by
        rw [conductorIdeal, Ideal.mem_span_singleton]
        exact ⟨i.1 * s0, rfl⟩
      exact hmem
  refine ⟨(i.1) ⊗ₜ[conductorOrder K f] ⟨j0, hj0cont⟩ +
      (1 : 𝓞 K) ⊗ₜ[conductorOrder K f] ⟨(f : 𝓞 K) * (i.1 * s0), hfI⟩, ?_⟩
  rw [map_add]
  apply Subtype.ext
  simp only [Submodule.coe_add, coe_mulLin_tmul, one_mul]
  have hdecomp : (i : 𝓞 K) = i.1 * j0 + (f : 𝓞 K) * (i.1 * s0) := by
    have h1 : i.1 = i.1 * j0 + i.1 * x0 := by
      rw [← mul_add, hsum, mul_one]
    nth_rewrite 1 [h1]
    rw [hs0]
    ring
  simpa using hdecomp.symm

/-- **The multiplication map is an isomorphism.**  A surjective map from an
invertible `𝓞 K`-module to an invertible `𝓞 K`-module is bijective. -/
theorem mulLin_bijective {I : Ideal (𝓞 K)} (hI : Module.Invertible (𝓞 K) I)
    (h : I ⊔ conductorIdeal K f = ⊤)
    (hJ : Module.Invertible (conductorOrder K f) ↥(contraction K f I)) :
    Function.Bijective (mulLin K f I) := by
  letI : Module.Invertible (𝓞 K) ↥I := hI
  letI : Module.Invertible (conductorOrder K f) ↥(contraction K f I) := hJ
  exact Module.Invertible.bijective_of_surjective (mulLin_surjective K f h)

/-- The `𝓞 K`-linear isomorphism `𝓞 K ⊗[O_f] (I ∩ O_f) ≃ I`. -/
def mulEquiv {I : Ideal (𝓞 K)} (hI : Module.Invertible (𝓞 K) I)
    (h : I ⊔ conductorIdeal K f = ⊤)
    (hJ : Module.Invertible (conductorOrder K f) ↥(contraction K f I)) :
    𝓞 K ⊗[conductorOrder K f] ↥(contraction K f I) ≃ₗ[𝓞 K] ↥I :=
  LinearEquiv.ofBijective _ (mulLin_bijective K f hI h hJ)

/-! ## 6. The reduction -/

/-- **The restriction map is surjective** from the two isolated inputs. -/
theorem orderPicRestrictionSurjective_pointwise
    (hrep : RepresentativeCoprimeTo K f)
    (hcinv : CoprimeContractionIsInvertible K f) :
    Function.Surjective (CommRing.Pic.mapAlgebra (conductorOrder K f) (𝓞 K)) := by
  intro N
  obtain ⟨I, hI, ⟨e⟩, hcop⟩ := hrep N
  have hJ : Module.Invertible (conductorOrder K f) ↥(contraction K f I) :=
    hcinv I hI hcop
  letI : Module.Invertible (𝓞 K) I := hI
  letI : Module.Invertible (conductorOrder K f) ↥(contraction K f I) := hJ
  refine ⟨CommRing.Pic.mk (conductorOrder K f) ↥(contraction K f I), ?_⟩
  have hN : CommRing.Pic.mk (𝓞 K) ↥I = N :=
    CommRing.Pic.mk_eq_iff.mpr ⟨e.symm⟩
  rw [← hN]
  have key : CommRing.Pic.mapAlgebra (conductorOrder K f) (𝓞 K)
        (CommRing.Pic.mk (conductorOrder K f) ↥(contraction K f I)) =
      CommRing.Pic.mk (𝓞 K) ↥I := by
    rw [CommRing.Pic.mapAlgebra_apply]
    refine CommRing.Pic.mk_eq_mk_iff.mpr ⟨?_⟩
    exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (𝓞 K) (𝓞 K))
      (CommRing.Pic.mk.linearEquiv (conductorOrder K f) ↥(contraction K f I))).trans
        (mulEquiv K f hI hcop hJ)
  exact key

/-- **Main reduction, uniformly over `K` and `f`.** -/
theorem orderPicRestrictionSurjective_of_inputs
    (hrep : ∀ (K : Type) [Field K] [NumberField K] (f : ℕ),
      RepresentativeCoprimeTo K f)
    (hcinv : ∀ (K : Type) [Field K] [NumberField K] (f : ℕ),
      CoprimeContractionIsInvertible K f) :
    OrderPicRestrictionSurjective := by
  intro K _ _ f
  exact orderPicRestrictionSurjective_pointwise K f (hrep K f) (hcinv K f)

/-! ## 7. The case `f = 1`: the arithmetic input is automatic -/

/-- At `f = 1` the conductor is the unit ideal, so every ideal representative is
coprime to the conductor.  Hence `RepresentativeCoprimeTo` holds
unconditionally at `f = 1` (using that every invertible module over a domain is
isomorphic to an ideal). -/
theorem representativeCoprimeTo_one (K : Type*) [Field K] [NumberField K] :
    RepresentativeCoprimeTo K 1 := by
  intro N
  obtain ⟨I, ⟨e⟩⟩ := Module.Invertible.exists_linearEquiv_ideal (𝓞 K) N
  refine ⟨I, ?_, ⟨e⟩, ?_⟩
  · exact Module.Invertible.congr e
  · simp [conductorIdeal]

/-- At `f = 1` the restriction map is surjective; this is the already-proved
`picMapAlgebra_surjective_one`, recorded here for comparison with the
reduction. -/
theorem orderPicRestrictionSurjective_one (K : Type*) [Field K] [NumberField K] :
    Function.Surjective (CommRing.Pic.mapAlgebra (conductorOrder K 1) (𝓞 K)) :=
  picMapAlgebra_surjective_one K

end

/-! ## 8. Axiom audit -/

#print axioms contraction_sup_conductor
#print axioms top_mul_contraction
#print axioms mulLin_surjective
#print axioms mulLin_bijective
#print axioms orderPicRestrictionSurjective_pointwise
#print axioms orderPicRestrictionSurjective_of_inputs
#print axioms representativeCoprimeTo_one

end Cogentic.RandomizedL27OrderPicSurj
