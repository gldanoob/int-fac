import Cogentic.RandomizedL27ConductorTree

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

/-!
# L27: the order-conductor Euler product from the order's zeta function

This file attempts to discharge `OrderConductorEulerProduct`, the
non-maximal-order class-number formula

`h(D₀ f²)/w(D₀ f²) = √(D₀ f²) · L(1, χ_{D₀}) / (2π) · ∏_{p | f} (1 - χ_{D₀}(p)/p)`,

from the library content of the `tree` package and Mathlib.

## What is available

* Mathlib constructs `𝓞 K`, the maximal order of a number field `K`, and its
  Dedekind zeta function, and proves the analytic class-number formula/residue
  theorem for `𝓞 K`.
* The `tree` package proves `res_{s=1} ζ_K = L(1, χ_{D₀})` for the quadratic
  field `K = ℚ(√-D₀)`, hence the maximal-order formula.
* Mathlib has the Picard group `CommRing.Pic R` of an arbitrary commutative
  ring `R`; for a domain it agrees with the ideal class group
  (`ClassGroup.equivPic`).

## What is not available

Neither Mathlib nor `tree` constructs the non-maximal order
`O_f = ℤ + f·𝓞 K` together with its zeta function, its Picard group and the
Euler product `ζ_{O_f}(s) = ζ_K(s) ∏_{p|f}(1 - χ(p)p^{-s})`.  In particular
the analytic class-number formula for `O_f` (the residue of `ζ_{O_f}`) is not
in the library.  This is the exact missing construction; the maximal-order
formula is genuinely insufficient, since the field `ℚ(√-(D₀f²))` is
`ℚ(√-D₀)` and its class number does not see `f`.

## What is proved here

1. The order `O_f = ℤ + f·𝓞 K` is constructed as a subring of `K`
   (`conductorOrder`), and its Picard cardinality
   `orderPicNumber K f = #Pic(O_f)` is defined.  This is the honest
   order class number, not the field class number.
2. The **reduction theorem** `orderConductorEulerProduct_of_orderZeta`: if for
   every `(D₀,f)` there is a function `z` which is the order zeta function in
   the sense that
   * it satisfies the Euler product
     `z(s) = ζ_K(s) ∏_{p|f}(1 - χ(p)p^{-s})` for `Re s > 1`, and
   * its residue at `s = 1` is the analytic class number
     `2π h(D₀f²)/(w(D₀f²)√(D₀f²))`,
   then `OrderConductorEulerProduct` holds.
   The proof is the limit computation: the residue of the product is the
   product of the residues, and the field residue is `L(1, χ_{D₀})`.
3. The **converse** `orderZetaResidue_of_eulerProduct`: the order-conductor
   formula together with the maximal-order formula forces the residue ratio
   `∏_{p|f}(1 - χ(p)/p)`.  Hence the reduction is exact.
4. The arithmetic core: `∏_{p|f}(1 - χ(p)/p)` is multiplicative for coprime
   conductors, and at a prime power it is the single local factor
   `1 - χ(p)/p`; at `f = 1` the order ring is the maximal order
   (`conductorOrder_one`).

No `sorry`, `admit`, `axiom`, or `native_decide` is used, and no class number,
weight or `L`-value is set to zero.
-/

namespace Cogentic.RandomizedL27OrderConductor

open NumberField
open scoped BigOperators Real
open Filter Topology

open Cogentic.RandomizedL27ClassNumber
open Cogentic.RandomizedL27ClassNumberFormula
open Cogentic.RandomizedL27ClassNumberTree
open Cogentic.RandomizedL27ConductorTree
open Cogentic.RandomizedL27HurwitzArithmetic
open Cogentic.RandomizedL27HurwitzDefined

noncomputable section

/-! ## 1. The conductor order `O_f = ℤ + f·𝓞 K` -/

/-- **The order of conductor `f`** in a number field `K`:
`O_f = ℤ + f·𝓞 K`, realized as a subring of `K`.  For a quadratic field this
is the unique order of conductor `f` (equivalently, of discriminant
`disc K · f²`). -/
def conductorOrder (K : Type*) [Field K] [NumberField K] (f : ℕ) : Subring K where
  carrier := {x | ∃ a : ℤ, ∃ b : integralClosure ℤ K, x = (a : K) + (f : K) * (b : K)}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by norm_num⟩
  add_mem' := by
    rintro x y ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a + c, b + d, ?_⟩
    push_cast
    ring
  neg_mem' := by
    rintro x ⟨a, b, rfl⟩
    refine ⟨-a, -b, ?_⟩
    push_cast
    ring
  mul_mem' := by
    rintro x y ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a * c, algebraMap ℤ (integralClosure ℤ K) a * d +
      algebraMap ℤ (integralClosure ℤ K) c * b + (f : integralClosure ℤ K) * (b * d), ?_⟩
    push_cast
    simp only [_root_.algebraMap_int_eq, Int.coe_castRingHom]
    ring

@[simp]
theorem mem_conductorOrder {K : Type*} [Field K] [NumberField K] {f : ℕ} {x : K} :
    x ∈ conductorOrder K f ↔
      ∃ a : ℤ, ∃ b : integralClosure ℤ K, x = (a : K) + (f : K) * (b : K) :=
  Iff.rfl

theorem isIntegral_of_mem_conductorOrder {K : Type*} [Field K] [NumberField K] (f : ℕ)
    {x : K} (hx : x ∈ conductorOrder K f) : IsIntegral ℤ x := by
  obtain ⟨a, b, rfl⟩ := hx
  exact (isIntegral_intCast a).add
    ((isIntegral_natCast f).mul b.2)

theorem conductorOrder_one (K : Type*) [Field K] [NumberField K] :
    conductorOrder K 1 = (integralClosure ℤ K).toSubring := by
  ext x
  rw [mem_conductorOrder]
  simp only [Nat.cast_one, one_mul]
  change (∃ a : ℤ, ∃ b : integralClosure ℤ K, x = (a : K) + (b : K)) ↔
    x ∈ (integralClosure ℤ K : Set K)
  constructor
  · rintro ⟨a, b, rfl⟩
    exact add_mem (Subalgebra.algebraMap_mem _ a) b.2
  · intro hx
    exact ⟨0, ⟨x, hx⟩, by simp⟩

/-- **The Picard cardinality of the conductor order.**  For a domain this is the
ideal class number of `O_f` (`ClassGroup.equivPic`). -/
noncomputable def orderPicNumber (K : Type*) [Field K] [NumberField K] (f : ℕ) : ℝ :=
  (Nat.card (CommRing.Pic (conductorOrder K f)) : ℝ)

/-- The Picard cardinality is the cardinality of the ideal class group of the
order (`ClassGroup.equivPic`). -/
theorem orderPicNumber_eq_card_classGroup (K : Type*) [Field K] [NumberField K] (f : ℕ) :
    orderPicNumber K f =
      (Nat.card (ClassGroup (conductorOrder K f)) : ℝ) := by
  unfold orderPicNumber
  rw [← Nat.card_congr (ClassGroup.equivPic (conductorOrder K f)).toEquiv]

/-! ## 2. The order zeta function: the exact missing construction -/

/-- **The Euler product of the order zeta function.**  This is the local
computation at the primes dividing the conductor: the order `O_f` has, at
`p | f`, the single local factor `1 - χ(p)p^{-s}` instead of the two factors of
the maximal order.  The empty product at `f = 1` recovers `ζ_K`.

Neither Mathlib nor `tree` proves this for the order `O_f`; it is the exact
missing construction. -/
def OrderZetaEulerProduct (K : Type*) [Field K] [NumberField K]
    (chi : ℕ → ℝ) (f : ℕ) (z : ℂ → ℂ) : Prop :=
  ∀ s : ℝ, 1 < s →
    z (s : ℂ) = NumberField.dedekindZeta K (s : ℂ) *
      ∏ p ∈ f.primeFactors, (1 - (chi p : ℂ) * (p : ℂ) ^ (-(s : ℂ)))

/-- **The residue of the order zeta function at `s = 1`.**  For the order of
discriminant `-D` it is the analytic class number
`2π h(D)/(w(D)√D)`.  This is the analytic class-number formula for the order;
together with `OrderZetaEulerProduct` it is exactly the order-conductor
formula. -/
def OrderZetaResidue (h w : ℝ) (D : ℤ) (z : ℂ → ℂ) : Prop :=
  Tendsto (fun s : ℝ => (s - 1) * z (s : ℂ)) (𝓝[>] 1)
    (𝓝 (((2 * Real.pi * h) / (w * Real.sqrt (D : ℝ)) : ℝ) : ℂ))

/-- The maximum-order zeta residue is the quadratic `L`-value at `1`. -/
theorem treeL1_eq_dedekindZeta_residue {D₀ : ℤ} (hD : IsFundamentalDiscriminant D₀)
    [Fact (Irreducible (QuadPoly D₀))] :
    treeL1 D₀ =
      NumberField.dedekindZeta_residue (ImaginaryQuadraticField D₀) := by
  rw [treeL1_of_pos (isFundamentalDiscriminant_pos hD)]
  rw [GroundTheory.Global.Quadratic.LFunction_kronecker_one]
  simp

/-- **The maximal-order residue limit is `L(1, χ_{D₀})`.** -/
theorem tendsto_dedekindZeta_residue_treeL1 {D₀ : ℤ}
    (hD : IsFundamentalDiscriminant D₀) [Fact (Irreducible (QuadPoly D₀))] :
    Tendsto (fun s : ℝ =>
        (s - 1) * NumberField.dedekindZeta (ImaginaryQuadraticField D₀) (s : ℂ))
      (𝓝[>] 1) (𝓝 ((treeL1 D₀ : ℝ) : ℂ)) := by
  have h := NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT
    (K := ImaginaryQuadraticField D₀)
  rw [treeL1_eq_dedekindZeta_residue hD]
  simpa using h

/-- **The residue of the product is the product of the residues.**  This is the
elementary analytic step which converts the Euler product of the order zeta
function into the order-conductor formula. -/
theorem tendsto_orderZeta_residue
    {K : Type*} [Field K] [NumberField K]
    {chi : ℕ → ℝ} {f : ℕ} {z : ℂ → ℂ} {L : ℝ}
    (hz : OrderZetaEulerProduct K chi f z)
    (hK : Tendsto (fun s : ℝ =>
        (s - 1) * NumberField.dedekindZeta K (s : ℂ))
      (𝓝[>] 1) (𝓝 (L : ℂ))) :
    Tendsto (fun s : ℝ => (s - 1) * z (s : ℂ)) (𝓝[>] 1)
      (𝓝 ((L : ℂ) *
        ∏ p ∈ f.primeFactors, (1 - (chi p : ℂ) * (p : ℂ)⁻¹))) := by
  have hcont : Continuous (fun s : ℝ => -(s : ℂ)) :=
    continuous_neg.comp Complex.continuous_ofReal
  have hlim_neg : Tendsto (fun s : ℝ => -(s : ℂ)) (𝓝[>] 1) (𝓝 (-(1 : ℂ))) :=
    hcont.continuousAt.mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun s : ℝ =>
      ∏ p ∈ f.primeFactors, (1 - (chi p : ℂ) * (p : ℂ) ^ (-(s : ℂ))))
      (𝓝[>] 1)
      (𝓝 (∏ p ∈ f.primeFactors, (1 - (chi p : ℂ) * (p : ℂ)⁻¹))) := by
    apply tendsto_finsetProd
    intro p hp
    have hp0 : (p : ℂ) ≠ 0 := by
      have hp' : 0 < p := Nat.pos_of_mem_primeFactors hp
      exact_mod_cast hp'.ne'
    have h2 : Tendsto (fun s : ℝ => (p : ℂ) ^ (-(s : ℂ))) (𝓝[>] 1)
        (𝓝 ((p : ℂ) ^ (-(1 : ℂ)))) :=
      hlim_neg.const_cpow (Or.inl hp0)
    have h3 : Tendsto (fun s : ℝ => 1 - (chi p : ℂ) * (p : ℂ) ^ (-(s : ℂ)))
        (𝓝[>] 1) (𝓝 (1 - (chi p : ℂ) * ((p : ℂ) ^ (-(1 : ℂ))))) :=
      tendsto_const_nhds.sub (h2.const_mul (chi p : ℂ))
    simpa [Complex.cpow_neg_one] using h3
  have hcongr : (fun s : ℝ =>
      ((s - 1) * NumberField.dedekindZeta K (s : ℂ)) *
        ∏ p ∈ f.primeFactors, (1 - (chi p : ℂ) * (p : ℂ) ^ (-(s : ℂ))))
      =ᶠ[𝓝[>] 1] (fun s : ℝ => (s - 1) * z (s : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hz s hs]
    ring
  exact (hK.mul hprod).congr' hcongr

/-- The complex cast of the real conductor product is the finite Euler product
with the local factors `1 - χ(p)/p`. -/
theorem ofReal_conductorProductOf (chi : ℤ → ℕ → ℝ) (D₀ : ℤ) (f : ℕ) :
    ((conductorProductOf chi D₀ f : ℝ) : ℂ) =
      ∏ p ∈ f.primeFactors, (1 - (chi D₀ p : ℂ) * (p : ℂ)⁻¹) := by
  rw [conductorProductOf]
  push_cast
  apply Finset.prod_congr rfl
  intro p hp
  rw [div_eq_mul_inv]

/-! ## 3. The reduction from the order's zeta function -/

/-- **The conductor product at a prime power.**  The conductor factor sees only
the set of primes dividing `f`, not their exponents.  This is the atomic
arithmetic input of the Euler product. -/
theorem conductorProductOf_prime_pow (chi : ℤ → ℕ → ℝ) (D₀ : ℤ)
    {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    conductorProductOf chi D₀ (p ^ k) = 1 - chi D₀ p / (p : ℝ) := by
  unfold conductorProductOf
  rw [Nat.primeFactors_prime_pow hk hp]
  simp

/-- **The conductor product is multiplicative for coprime conductors.** -/
theorem conductorProductOf_mul_coprime (chi : ℤ → ℕ → ℝ) (D₀ : ℤ)
    {f g : ℕ} (hfg : Nat.Coprime f g) :
    conductorProductOf chi D₀ (f * g) =
      conductorProductOf chi D₀ f * conductorProductOf chi D₀ g := by
  unfold conductorProductOf
  rw [hfg.primeFactors_mul, Finset.prod_union hfg.disjoint_primeFactors]

/-- **The order-conductor Euler product from the order zeta function.**

Suppose that for every order discriminant `D₀ f²` the genuine order zeta
function `z` exists, with

* the Euler product `z(s) = ζ_{K_{D₀}}(s) ∏_{p|f}(1 - χ_{D₀}(p)p^{-s})`, and
* the analytic residue `2π h(D₀f²)/(w(D₀f²)√(D₀f²))`.

Then the non-maximal-order class-number formula
`OrderConductorEulerProduct` holds.  This is the exact reduction: the only
missing input is the construction of the order zeta function and its two
standard properties; the maximal-order residue `res ζ_K = L(1, χ_{D₀})` is
supplied by the `tree` package. -/
theorem orderConductorEulerProduct_of_orderZeta
    {classNumber weight L1 : ℤ → ℝ} {chi : ℤ → ℕ → ℝ}
    (hL : ∀ D : ℤ, IsFundamentalDiscriminant D → L1 D = treeL1 D)
    (hL1inv : L1OrderInvariant L1)
    (hweight : OrderWeightPositive weight)
    (hmodel : ∀ (D₀ : ℤ) (f : ℕ) (hD : IsFundamentalDiscriminant D₀), 0 < f →
      letI : Fact (Irreducible (QuadPoly D₀)) :=
        ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
      ∃ z : ℂ → ℂ,
        OrderZetaEulerProduct (ImaginaryQuadraticField D₀) (fun p => chi D₀ p) f z ∧
        OrderZetaResidue (classNumber (D₀ * (f : ℤ) ^ 2))
          (weight (D₀ * (f : ℤ) ^ 2)) (D₀ * (f : ℤ) ^ 2) z) :
    OrderConductorEulerProduct classNumber weight L1 chi := by
  intro D₀ f hD hf
  haveI : Fact (Irreducible (QuadPoly D₀)) :=
    ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
  let D : ℤ := D₀ * (f : ℤ) ^ 2
  obtain ⟨z, hz, hres⟩ := hmodel D₀ f hD hf
  have hK := tendsto_dedekindZeta_residue_treeL1 hD
  have hlim := tendsto_orderZeta_residue
    (K := ImaginaryQuadraticField D₀) (chi := fun p => chi D₀ p)
    (L := treeL1 D₀) hz hK
  have hresD : OrderZetaResidue (classNumber D) (weight D) D z := by
    simpa only [D] using hres
  have hresT : Tendsto (fun s : ℝ => (s - 1) * z (s : ℂ)) (𝓝[>] 1)
      (𝓝 (((2 * Real.pi * classNumber D) /
        (weight D * Real.sqrt (D : ℝ)) : ℝ) : ℂ)) := by
    simpa [OrderZetaResidue] using hresD
  have hlimR : Tendsto (fun s : ℝ => (s - 1) * z (s : ℂ)) (𝓝[>] 1)
      (𝓝 (((treeL1 D₀ * conductorProductOf chi D₀ f : ℝ) : ℂ))) := by
    simpa [Complex.ofReal_mul, ofReal_conductorProductOf] using hlim
  have heqC : (((2 * Real.pi * classNumber D) /
        (weight D * Real.sqrt (D : ℝ)) : ℝ) : ℂ) =
      ((treeL1 D₀ * conductorProductOf chi D₀ f : ℝ) : ℂ) :=
    tendsto_nhds_unique hresT hlimR
  have heqR : (2 * Real.pi * classNumber D) /
        (weight D * Real.sqrt (D : ℝ)) =
      treeL1 D₀ * conductorProductOf chi D₀ f :=
    Complex.ofReal_injective heqC
  have hDpos : (0 : ℝ) < (D : ℝ) := by
    have hDint : 0 < D := by
      dsimp [D]
      exact mul_pos (isFundamentalDiscriminant_pos hD) (pow_pos (by exact_mod_cast hf) 2)
    exact_mod_cast hDint
  have hsqrtpos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDpos
  have hwne : weight D ≠ 0 := (hweight D₀ f hD hf).ne'
  have hmain : classNumber D / weight D =
      Real.sqrt (D : ℝ) * treeL1 D₀ / (2 * Real.pi) *
        conductorProductOf chi D₀ f := by
    calc
      classNumber D / weight D =
          (Real.sqrt (D : ℝ) / (2 * Real.pi)) *
            ((2 * Real.pi * classNumber D) /
              (weight D * Real.sqrt (D : ℝ))) := by
        field_simp
      _ = (Real.sqrt (D : ℝ) / (2 * Real.pi)) *
            (treeL1 D₀ * conductorProductOf chi D₀ f) := by rw [heqR]
      _ = Real.sqrt (D : ℝ) * treeL1 D₀ / (2 * Real.pi) *
            conductorProductOf chi D₀ f := by ring
  rw [hL1inv D₀ f hD hf, hL D₀ hD]
  exact hmain

/-! ## 4. Exactness of the reduction -/

/-- **The concrete order zeta function** built from the Euler factor.  This is
the function whose existence is the missing construction; the theorem below
shows that the order-conductor formula is *equivalent* to the assertion that
this function is the zeta function of the order `O_f`. -/
def orderZetaFromEuler (K : Type*) [Field K] [NumberField K]
    (chi : ℕ → ℝ) (f : ℕ) : ℂ → ℂ :=
  fun s => NumberField.dedekindZeta K s *
    ∏ p ∈ f.primeFactors, (1 - (chi p : ℂ) * (p : ℂ) ^ (-s))

/-- At `f = 1` the order zeta function is the maximal-order Dedekind zeta
function: the Euler product is empty. -/
theorem orderZetaFromEuler_one (K : Type*) [Field K] [NumberField K] (chi : ℕ → ℝ) :
    orderZetaFromEuler K chi 1 = NumberField.dedekindZeta K := by
  funext s
  simp [orderZetaFromEuler]

theorem orderZetaFromEuler_eulerProduct (K : Type*) [Field K] [NumberField K]
    (chi : ℕ → ℝ) (f : ℕ) :
    OrderZetaEulerProduct K chi f (orderZetaFromEuler K chi f) :=
  fun _ _ => rfl

/-- **The converse reduction.**  If the order-conductor formula holds, then the
concrete Euler-product zeta function has the required analytic residue.  Thus,
together with `orderConductorEulerProduct_of_orderZeta`, the order-conductor
formula is *equivalent* to the order zeta model; the model is not an additional
assumption but a reformulation of the same arithmetic identity. -/
theorem orderZetaResidue_of_eulerProduct
    {classNumber weight L1 : ℤ → ℝ} {chi : ℤ → ℕ → ℝ}
    (hL : ∀ D : ℤ, IsFundamentalDiscriminant D → L1 D = treeL1 D)
    (hL1inv : L1OrderInvariant L1)
    (hweight : OrderWeightPositive weight)
    (heuler : OrderConductorEulerProduct classNumber weight L1 chi)
    {D₀ : ℤ} (hD : IsFundamentalDiscriminant D₀) [Fact (Irreducible (QuadPoly D₀))]
    {f : ℕ} (hf : 0 < f) :
    OrderZetaEulerProduct (ImaginaryQuadraticField D₀) (fun p => chi D₀ p) f
        (orderZetaFromEuler (ImaginaryQuadraticField D₀) (fun p => chi D₀ p) f) ∧
      OrderZetaResidue (classNumber (D₀ * (f : ℤ) ^ 2))
        (weight (D₀ * (f : ℤ) ^ 2)) (D₀ * (f : ℤ) ^ 2)
        (orderZetaFromEuler (ImaginaryQuadraticField D₀) (fun p => chi D₀ p) f) := by
  constructor
  · exact orderZetaFromEuler_eulerProduct _ _ _
  · let z := orderZetaFromEuler (ImaginaryQuadraticField D₀) (fun p => chi D₀ p) f
    have hz : OrderZetaEulerProduct (ImaginaryQuadraticField D₀) (fun p => chi D₀ p) f z :=
      fun _ _ => rfl
    have hlim := tendsto_orderZeta_residue
      (K := ImaginaryQuadraticField D₀) (chi := fun p => chi D₀ p)
      (L := treeL1 D₀) hz (tendsto_dedekindZeta_residue_treeL1 hD)
    have hlimR : Tendsto (fun s : ℝ => (s - 1) * z (s : ℂ)) (𝓝[>] 1)
        (𝓝 (((treeL1 D₀ * conductorProductOf chi D₀ f : ℝ) : ℂ))) := by
      simpa [Complex.ofReal_mul, ofReal_conductorProductOf] using hlim
    have hDpos : (0 : ℝ) < ((D₀ * (f : ℤ) ^ 2 : ℤ) : ℝ) := by
      have : (0 : ℤ) < D₀ * (f : ℤ) ^ 2 :=
        mul_pos (isFundamentalDiscriminant_pos hD)
          (pow_pos (by exact_mod_cast hf) 2)
      exact_mod_cast this
    have hsqrt : Real.sqrt ((D₀ * (f : ℤ) ^ 2 : ℤ) : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr hDpos).ne'
    have hwne : weight (D₀ * (f : ℤ) ^ 2) ≠ 0 :=
      (hweight D₀ f hD hf).ne'
    have heq : (2 * Real.pi * classNumber (D₀ * (f : ℤ) ^ 2)) /
          (weight (D₀ * (f : ℤ) ^ 2) *
            Real.sqrt ((D₀ * (f : ℤ) ^ 2 : ℤ) : ℝ)) =
        treeL1 D₀ * conductorProductOf chi D₀ f := by
      have h := heuler D₀ f hD hf
      rw [hL1inv D₀ f hD hf, hL D₀ hD] at h
      calc
        (2 * Real.pi * classNumber (D₀ * (f : ℤ) ^ 2)) /
              (weight (D₀ * (f : ℤ) ^ 2) *
                Real.sqrt ((D₀ * (f : ℤ) ^ 2 : ℤ) : ℝ)) =
            (2 * Real.pi / Real.sqrt ((D₀ * (f : ℤ) ^ 2 : ℤ) : ℝ)) *
              (classNumber (D₀ * (f : ℤ) ^ 2) /
                weight (D₀ * (f : ℤ) ^ 2)) := by
          field_simp
        _ = (2 * Real.pi / Real.sqrt ((D₀ * (f : ℤ) ^ 2 : ℤ) : ℝ)) *
              (Real.sqrt ((D₀ * (f : ℤ) ^ 2 : ℤ) : ℝ) * treeL1 D₀ /
                (2 * Real.pi) * conductorProductOf chi D₀ f) := by rw [h]
        _ = treeL1 D₀ * conductorProductOf chi D₀ f := by
          field_simp
    unfold OrderZetaResidue
    rw [heq]
    exact hlimR

end

#print axioms conductorOrder
#print axioms orderPicNumber
#print axioms orderPicNumber_eq_card_classGroup
#print axioms tendsto_orderZeta_residue
#print axioms orderConductorEulerProduct_of_orderZeta
#print axioms orderZetaResidue_of_eulerProduct
#print axioms conductorProductOf_prime_pow
#print axioms conductorProductOf_mul_coprime

end Cogentic.RandomizedL27OrderConductor
