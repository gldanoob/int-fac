import Cogentic.RandomizedL27OrderPicSurj

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

/-!
# L27: proving the two inputs of the order-Picard surjectivity reduction

`Cogentic.RandomizedL27OrderPicSurj` reduced the surjectivity of
`Pic(O_f) → Pic(𝓞 K)` (for the conductor order `O_f = ℤ + f·𝓞 K`) to two inputs

* `RepresentativeCoprimeTo K f`, and
* `CoprimeContractionIsInvertible K f`.

This file attacks both.

## 1. `RepresentativeCoprimeTo` is proved for `f ≠ 0`

The arithmetic input is proved unconditionally for every nonzero conductor index.
The proof is the standard "move the class to an ideal coprime to `f`" argument,
carried out with Mathlib's `IsDedekindDomain.exists_add_spanSingleton_mul_eq`:
given a nonzero integral representative `I` of the class, that lemma produces
`x : K` with

`(f) + (x)·I = 1`

in the group of fractional ideals.  Every prime occurring in `(x)·I` with a
negative exponent does not divide `f`, so `(x)·I ≤ 1`, i.e. `(x)·I` *is* an
integral ideal; it generates the same class because `(x)` is principal, and it
is coprime to `(f)` by construction.

## 2. The `f = 0` degeneration (the existing target is false at `f = 0`)

`O_0 = ℤ + 0·𝓞 K = ℤ`, so `conductorIdeal K 0 = ⊥`.  We prove that
`RepresentativeCoprimeTo K 0` *implies* that the class number of `K` is one: it
forces `I ⊔ ⊥ = ⊤`, i.e. `I = ⊤`, for the representative ideal of every Picard
class, hence `Subsingleton (Pic (𝓞 K))`.  Consequently the uniformly quantified
hypothesis `∀ f, RepresentativeCoprimeTo K f` of
`orderPicRestrictionSurjective_of_inputs` is unsatisfiable for any number field
of class number bigger than one, and the honest statement of the reduction - the
one actually used downstream - is the version for `0 < f`.  We isolate it as
`OrderPicRestrictionSurjectiveOfPos` and prove it from the second input alone,
the first input being discharged in Section 1.

## 3. `CoprimeContractionIsInvertible`: what remains

The second input is *not* proved here.  The obstruction is genuinely the
local-global principle "a finite module that is locally free of rank one at
every maximal ideal is invertible", which Mathlib records as a TODO in
`Mathlib/RingTheory/PicardGroup.lean` and does not prove.  In particular the
invertibility of the contraction cannot be removed from `mulLin_bijective`:
Mathlib's base-change instance `Module.Invertible A (A ⊗[R] M)` itself requires
`Module.Invertible R M`, and the naive monoid-unit substitute is false (already
for `K = ℚ`, `f = 1`, `I = (2) ⊆ ℤ`: `(2)` is an invertible `ℤ`-module but
`(2)·J ≠ ℤ` for every integral ideal `J`).

What the present file establishes unconditionally is the first input, and the
reduction of the corrected target to the second input alone.

No `sorry`, `admit`, `axiom`, or `native_decide` is used.  Nothing is assumed
about class numbers, unit indices or `L`-values.
-/

namespace Cogentic.RandomizedL27OrderPicSurjProof

open NumberField
open Cogentic.RandomizedL27OrderConductor
open Cogentic.RandomizedL27OrderResidue
open Cogentic.RandomizedL27OrderPic
open Cogentic.RandomizedL27OrderPicSurj
open Cogentic.RandomizedL27ClassNumberTree
open Cogentic.RandomizedL27ConductorTree
open Cogentic.RandomizedL27ClassNumberFormula
open Cogentic.RandomizedL27HurwitzArithmetic
open Cogentic.RandomizedL27OrderZeta
open scoped nonZeroDivisors
open scoped TensorProduct

noncomputable section

variable (K : Type*) [Field K] [NumberField K] (f : ℕ)

/-! ### The algebra structure `O_f → 𝓞 K`, re-used from `RandomizedL27OrderPicSurj`

The instances are declared `local` there, so they are not active here.  We
register the very same declarations as local instances so that all the
structures elaborated in `RandomizedL27OrderPicSurj` (most importantly the
`O_f`-module structure on tensor products) match definitionally. -/

attribute [local instance] Cogentic.RandomizedL27OrderPicSurj.conductorOrderAlgebra
attribute [local instance] Cogentic.RandomizedL27OrderPicSurj.conductorOrderFaithfulSMul

/-! ### Two equal submodules are linearly equivalent

Mathlib's `Submodule.ofEq` is not in the import closure of this file, so we
provide the elementary construction directly (also avoiding the module-instance
transport problem of rewriting along a submodule equality). -/

/-- Two equal submodules of a module are linearly equivalent. -/
def submoduleEquivOfEq {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {p q : Submodule R M} (h : p = q) : p ≃ₗ[R] q where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv x := Subtype.ext rfl
  right_inv x := Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-! ## 0. Elementary facts about `𝓞 K` and its fractional ideals -/

theorem conductorIdeal_ne_zero_of_ne_zero (hf : f ≠ 0) :
    (conductorIdeal K f : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
  rw [FractionalIdeal.coeIdeal_ne_zero]
  intro hbot
  apply hf
  have hspan : (Ideal.span ({(f : 𝓞 K)} : Set (𝓞 K))) = ⊥ := by
    simpa [conductorIdeal] using hbot
  rw [Ideal.span_singleton_eq_bot] at hspan
  have h2 : (f : K) = 0 := by
    simpa using congrArg (algebraMap (𝓞 K) K) hspan
  exact Nat.cast_eq_zero.mp h2

/-- An ideal of `𝓞 K` which is invertible as a module is nonzero. -/
theorem ideal_ne_bot_of_invertible {I : Ideal (𝓞 K)} (hI : Module.Invertible (𝓞 K) I) :
    I ≠ ⊥ := by
  intro hbot
  haveI := hI
  haveI : Subsingleton ↥I := by
    rw [hbot]
    infer_instance
  have h1 : (1 : 𝓞 K) = 0 :=
    FaithfulSMul.eq_of_smul_eq_smul (m₁ := (1 : 𝓞 K)) (m₂ := 0)
      (fun (m : ↥I) => by rw [Subsingleton.elim m 0]; simp)
  exact one_ne_zero h1

/-! ## 1. The arithmetic input: a class has an integral representative coprime
to `f·𝓞 K` -/

/-- **Coprime representatives exist.**  For `f ≠ 0`, every class in `Pic(𝓞 K)`
has an invertible integral ideal representative `I` with `I ⊔ f·𝓞 K = ⊤`.

The proof multiplies a representative ideal by a principal fractional ideal
`(x)` chosen so that `(f) + (x)·I = 1`; this makes `(x)·I` integral and coprime
to `(f)`. -/
theorem representativeCoprimeTo_of_ne_zero (hf : f ≠ 0) :
    RepresentativeCoprimeTo K f := by
  intro N
  haveI : Module.Invertible (𝓞 K) N := inferInstance
  obtain ⟨I, ⟨e⟩⟩ := Module.Invertible.exists_linearEquiv_ideal (𝓞 K) N
  have hIbot : I ≠ ⊥ :=
    ideal_ne_bot_of_invertible (K := K) (I := I) (Module.Invertible.congr e)
  have hIfrac : (I : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rwa [FractionalIdeal.coeIdeal_ne_zero]
  -- Move the class by a principal fractional ideal so that it becomes coprime.
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_add_spanSingleton_mul_eq
    (R := 𝓞 K) (K := K)
    (a := (conductorIdeal K f : FractionalIdeal (𝓞 K)⁰ K))
    (b := (I : FractionalIdeal (𝓞 K)⁰ K)) (c := 1)
    FractionalIdeal.coeIdeal_le_one (conductorIdeal_ne_zero_of_ne_zero K f hf) hIfrac
  -- `hx : (f) + (x)·I = 1`
  set J : FractionalIdeal (𝓞 K)⁰ K :=
    FractionalIdeal.spanSingleton (𝓞 K)⁰ x * (I : FractionalIdeal (𝓞 K)⁰ K) with hJdef
  have hxJ : (conductorIdeal K f : FractionalIdeal (𝓞 K)⁰ K) + J = 1 := hx
  by_cases hx0 : x = 0
  · -- Degenerate case: the equation forces the conductor to be the unit ideal.
    have htop : conductorIdeal K f = ⊤ := by
      have h : (conductorIdeal K f : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
        have h' := hxJ
        rw [hJdef, hx0, FractionalIdeal.spanSingleton_zero, zero_mul, add_zero] at h'
        exact h'
      simpa using FractionalIdeal.coeIdeal_eq_one.mp h
    exact ⟨I, Module.Invertible.congr e, ⟨e⟩, by rw [htop, sup_top_eq]⟩
  · -- Main case: `J = (x)·I` is integral.
    have hJle : J ≤ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [← hxJ]
      exact le_add_self
    obtain ⟨I', hI'⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hJle
    -- Coprimality of `I'` with the conductor.
    have hcop : I' ⊔ conductorIdeal K f = ⊤ := by
      have h : ((I' ⊔ conductorIdeal K f : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
          = ((⊤ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
        rw [FractionalIdeal.coeIdeal_sup, hI', FractionalIdeal.coeIdeal_top, add_comm]
        exact hxJ
      exact FractionalIdeal.coeIdeal_injective h
    -- The map `y ↦ x·y` identifies `↑I` with `J = (x)·I`.
    have hJmap : Submodule.map (LinearMap.mulLeft (𝓞 K) x)
        ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)
        = (J : Submodule (𝓞 K) K) := by
      rw [hJdef]
      apply le_antisymm
      · intro y hy
        obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
        exact FractionalIdeal.mem_coe.mpr
          (FractionalIdeal.mul_mem_mul
            (FractionalIdeal.mem_spanSingleton_self (S := (𝓞 K)⁰) x)
            (FractionalIdeal.mem_coe.mp hz))
      · intro y hy
        rw [FractionalIdeal.mem_coe, FractionalIdeal.mem_singleton_mul] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        exact Submodule.mem_map.mpr ⟨z, FractionalIdeal.mem_coe.mpr hz, rfl⟩
    have hinj : Function.Injective (LinearMap.mulLeft (𝓞 K) x) :=
      fun a b h => mul_left_cancel₀ hx0 h
    have hinjAlg : Function.Injective (Algebra.linearMap (𝓞 K) K) :=
      FaithfulSMul.algebraMap_injective (𝓞 K) K
    -- `↥I ≃ ↥(↑I)`
    let eI : ↥I ≃ₗ[𝓞 K]
        ↥((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) :=
      Submodule.equivMapOfInjective (Algebra.linearMap (𝓞 K) K) hinjAlg I
    -- `↥(↑I) ≃ ↥((x)·I)`
    let eMap : ↥((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) ≃ₗ[𝓞 K]
        ↥(Submodule.map (LinearMap.mulLeft (𝓞 K) x)
          ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)) :=
      Submodule.equivMapOfInjective (LinearMap.mulLeft (𝓞 K) x) hinj
        ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)
    -- `↥((x)·I) ≃ ↥J`
    let eEq : ↥(Submodule.map (LinearMap.mulLeft (𝓞 K) x)
          ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)) ≃ₗ[𝓞 K]
        ↥(J : Submodule (𝓞 K) K) :=
      submoduleEquivOfEq hJmap
    -- `↥J ≃ ↥I'`
    have hJs : (J : Submodule (𝓞 K) K)
        = ((I' : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) :=
      congrArg (fun T : FractionalIdeal (𝓞 K)⁰ K => (T : Submodule (𝓞 K) K)) hI'.symm
    let eJI : ↥(J : Submodule (𝓞 K) K) ≃ₗ[𝓞 K]
        ↥((I' : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) :=
      submoduleEquivOfEq hJs
    -- `↥((↑I')) ≃ ↥I'`
    let eINum : ↥((I' : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) ≃ₗ[𝓞 K] ↥I' :=
      (Submodule.equivMapOfInjective (Algebra.linearMap (𝓞 K) K) hinjAlg I').symm
    have eII' : ↥I ≃ₗ[𝓞 K] ↥I' := eI.trans (eMap.trans (eEq.trans (eJI.trans eINum)))
    exact ⟨I', Module.Invertible.congr (e.trans eII'), ⟨e.trans eII'⟩, hcop⟩

/-! ## 2. The `f = 0` degeneration -/

/-- At `f = 0` the conductor is the zero ideal, so `RepresentativeCoprimeTo K 0`
forces every invertible module to be free: it implies that the class group of
`K` is trivial.  Hence the uniformly quantified input, and therefore the
hypothesis of `orderPicRestrictionSurjective_of_inputs`, is unsatisfiable for
any field of class number bigger than one.  The correct statement is the one
restricted to nonzero conductors. -/
theorem pic_subsingleton_of_representativeCoprimeTo_zero
    (h : RepresentativeCoprimeTo K 0) : Subsingleton (CommRing.Pic (𝓞 K)) := by
  have hN : ∀ N : CommRing.Pic (𝓞 K), N = 1 := by
    intro N
    obtain ⟨I, hI, ⟨e⟩, htop⟩ := h N
    have hItop : I = ⊤ := by simpa [conductorIdeal] using htop
    haveI := hI
    haveI : Module.Invertible (𝓞 K) N := Module.Invertible.congr e.symm
    rw [← CommRing.Pic.mk_eq_self (M := N), CommRing.Pic.mk_eq_one_iff]
    have hbij : Function.Bijective (Submodule.subtype I) :=
      ⟨Submodule.subtype_injective I,
        fun x => ⟨⟨x, by rw [hItop]; exact Submodule.mem_top⟩, rfl⟩⟩
    exact ⟨e.trans (LinearEquiv.ofBijective (Submodule.subtype I) hbij)⟩
  exact ⟨fun a b => by rw [hN a, hN b]⟩

/-! ## 3. What remains of the second input

We do *not* claim a strengthening of `mulLin_bijective`: the base-change module
`𝓞 K ⊗[O_f] (I ∩ O_f)` is known to be invertible over `𝓞 K` only when
`I ∩ O_f` is invertible over `O_f` (Mathlib's instance
`Module.Invertible A (A ⊗[R] M)` requires `Module.Invertible R M`), so the
invertibility of the contraction cannot be removed from
`mulLin_bijective`.  The surviving content of `CoprimeContractionIsInvertible`
is exactly the local-global principle "a finite module that is locally free of
rank one at every maximal ideal is invertible", recorded as a TODO in
`Mathlib/RingTheory/PicardGroup.lean`.  The naive substitute "`I ∩ O_f` is a
unit of the monoid `Submodule O_f 𝓞 K`" is *false* (already for `K = ℚ`,
`f = 1`, `I = (2) ⊆ ℤ`: the ideal `(2)` is an invertible `ℤ`-module, but
`(2)·J ≠ ℤ` for every integral ideal `J`), so we do not isolate it. -/

/-! ## 4. The corrected target and the assembled surjectivity -/

/-- **The corrected form of `OrderPicRestrictionSurjective`**, quantified only
over positive conductors.  This is the statement actually used in the
order class-number relation; the `f = 0` instance of the original uniform
statement is false (see `pic_subsingleton_of_representativeCoprimeTo_zero`). -/
def OrderPicRestrictionSurjectiveOfPos : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (f : ℕ), 0 < f →
    Function.Surjective (CommRing.Pic.mapAlgebra (conductorOrder K f) (𝓞 K))

/-- **Surjectivity at a nonzero conductor from the two inputs of the reduction**,
with the first input now proved: only `CoprimeContractionIsInvertible` remains as
a hypothesis. -/
theorem orderPicRestrictionSurjective_pointwise_of_pos
    (hf : f ≠ 0)
    (hcinv : CoprimeContractionIsInvertible K f) :
    Function.Surjective (CommRing.Pic.mapAlgebra (conductorOrder K f) (𝓞 K)) :=
  orderPicRestrictionSurjective_pointwise K f
    (representativeCoprimeTo_of_ne_zero K f hf) hcinv

/-- **The corrected target**, proved from the second input alone (the first input
is discharged by `representativeCoprimeTo_of_ne_zero`). -/
theorem orderPicRestrictionSurjectiveOfPos_of_inputs
    (hcinv : ∀ (K : Type) [Field K] [NumberField K] (f : ℕ),
      CoprimeContractionIsInvertible K f) :
    OrderPicRestrictionSurjectiveOfPos := by
  intro K _ _ f hf
  exact orderPicRestrictionSurjective_pointwise_of_pos K f hf.ne' (hcinv K f)

/-- **The order class-number relation from the corrected target.**  The proof of
`orderPicConductorRelation_of_inputs` in `RandomizedL27OrderPic` only ever
applies the restriction map at a *positive* conductor (`0 < f`), so the
corrected statement is all that is needed.  This shows that restricting to
`0 < f` loses nothing for the intended application. -/
theorem orderPicConductorRelation_of_inputs_pos
    (hsurj : OrderPicRestrictionSurjectiveOfPos)
    (hindex : OrderRelativePicIndexFormula) :
    OrderPicConductorRelation := by
  intro D₀ f hD hf
  letI : Fact (Irreducible (QuadPoly D₀)) :=
    ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
  let K := ImaginaryQuadraticField D₀
  have hcard : orderPicNumber K f = orderPicNumber K 1 * orderRelativePicNumber K f :=
    orderPicNumber_eq_orderPicNumber_one_mul_relative K f (hsurj K f hf)
  have hidx : orderRelativePicNumber K f = (f : ℝ) * orderConductorFactor D₀ f *
      orderUnitWeight K f / orderUnitWeight K 1 := hindex D₀ f hD hf
  have hw1 : orderUnitWeight K 1 ≠ 0 := (orderUnitWeight_pos K 1).ne'
  have hwf : orderUnitWeight K f ≠ 0 := (orderUnitWeight_pos K f).ne'
  rw [hcard, hidx]
  field_simp [hw1, hwf]
  ring

end

/-! ## 5. Axiom audit -/

#print axioms representativeCoprimeTo_of_ne_zero
#print axioms pic_subsingleton_of_representativeCoprimeTo_zero
#print axioms orderPicRestrictionSurjective_pointwise_of_pos
#print axioms orderPicRestrictionSurjectiveOfPos_of_inputs
#print axioms orderPicConductorRelation_of_inputs_pos

end Cogentic.RandomizedL27OrderPicSurjProof
