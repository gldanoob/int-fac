import Cogentic.RandomizedL27OrderPic
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Group.Prod

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-!
# L27: the congruence index of the conductor order

`Cogentic.RandomizedL27OrderPic` isolated the relative index formula

`#Pic(𝓞 K / O_f) · [𝓞 K^× : O_f^×] = f · ∏_{p | f}(1 - χ(p)/p)`

as `OrderRelativePicIndexFormula` (equivalently `OrderUnitIndexFormula`).
The present file attacks the arithmetic content of this formula through the
conductor quotient `𝓞 K / f 𝓞 K`, where the CRT and the local unit groups are
available.

## The congruence unit number

For an order `O_f = ℤ + f·𝓞 K` the units of `O_f` are exactly the units of
`𝓞 K` whose reduction modulo `f` is an integer unit:

`O_f^× = {x ∈ (𝓞 K)^× : x mod f 𝓞 K ∈ (ℤ/f)^×}`.

Consequently

`[𝓞 K^× : O_f^×] = #(image of (𝓞 K)^× in ((𝓞 K/f𝓞 K)^× / (ℤ/f)^×))`,

and the relative Picard group, being the cokernel of this unit map, has
cardinality

`#Pic(𝓞 K / O_f) = #((𝓞 K/f𝓞 K)^× / (ℤ/f)^×) / [𝓞 K^× : O_f^×]`.

We call `#((𝓞 K/f𝓞 K)^× / (ℤ/f)^×)` the **congruence unit number** and write it
as the ratio `orderCongruenceUnitNumber K f = #(𝓞 K/f𝓞 K)^× / #(ℤ/f)^×`.
Thus the target is equivalent to the two assertions

* `OrderRelativePicCongruenceFormula`:
  `#Pic(𝓞 K / O_f) · [𝓞 K^× : O_f^×] = orderCongruenceUnitNumber K f`
  (the exact sequence for the relative Picard group), and
* `OrderCongruenceIndexFormula`:
  `orderCongruenceUnitNumber K f = f · ∏_{p | f}(1 - χ(p)/p)`
  (the computation of the conductor quotient).

## CRT and multiplicativity

The congruence unit number is multiplicative for coprime conductors.  Indeed,
for coprime `f, g` the CRT gives ring isomorphisms

`𝓞 K / fg𝓞 K ≅ (𝓞 K/f𝓞 K) × (𝓞 K/g𝓞 K)` and
`ℤ/fg ≅ (ℤ/f) × (ℤ/g)`,

which are compatible with the integer subrings; taking units gives

`orderCongruenceUnitNumber K (f g) =
   orderCongruenceUnitNumber K f * orderCongruenceUnitNumber K g`.

Since `∏_{p|f}(1 - χ(p)/p)` is also multiplicative for coprime conductors, the
global congruence index formula follows from the **prime-power** statement
`OrderCongruenceIndexPrimePower`:

`orderCongruenceUnitNumber K (p^k) = p^k · (1 - χ(p)/p)`.

The prime-power statement is the genuine local computation: it is the
computation of the units of `𝓞 K / p^k𝓞 K`, whose cardinality depends on the
splitting type of `p` in the imaginary quadratic field (split, inert or
ramified, according to `χ(p) = 1, -1, 0`).  We do not assume the global target;
we reduce it to this explicit local input and the structural exact sequence.

## The imaginary quadratic case

Everything is stated for an imaginary quadratic field `K = ℚ(√-D₀)`.  We also
settle the endpoint `f = 1`: there the order is the maximal order, the
congruence unit number is `1`, the unit index is `1`, and both the structural
formula and the congruence index formula hold unconditionally.

No `sorry`, `admit`, `axiom`, or `native_decide` is used, and no class number,
weight or `L`-value is set to zero.
-/

namespace Cogentic.RandomizedL27OrderIndex

open NumberField
open Cogentic.RandomizedL27OrderPic
open Cogentic.RandomizedL27OrderConductor
open Cogentic.RandomizedL27OrderResidue
open Cogentic.RandomizedL27OrderZeta
open Cogentic.RandomizedL27ClassNumberTree
open Cogentic.RandomizedL27ConductorTree
open Cogentic.RandomizedL27ClassNumberFormula
open Cogentic.RandomizedL27HurwitzArithmetic

noncomputable section

/-! ## 1. The conductor ideal `f 𝓞 K` and the CRT -/

/-- The conductor ideal `f 𝓞 K` of the maximal order. -/
def conductorIdeal (K : Type*) [Field K] [NumberField K] (f : ℕ) : Ideal (𝓞 K) :=
  Ideal.span {(f : 𝓞 K)}

/-- The conductor ideal of a product is the product of the conductor ideals. -/
theorem conductorIdeal_mul (K : Type*) [Field K] [NumberField K] (f g : ℕ) :
    conductorIdeal K (f * g) = conductorIdeal K f * conductorIdeal K g := by
  rw [conductorIdeal, conductorIdeal, conductorIdeal, Nat.cast_mul,
    Ideal.span_singleton_mul_span_singleton]

/-- Coprime conductors give coprime conductor ideals. -/
theorem conductorIdeal_isCoprime (K : Type*) [Field K] [NumberField K] {f g : ℕ}
    (h : Nat.Coprime f g) :
    IsCoprime (conductorIdeal K f) (conductorIdeal K g) := by
  rw [conductorIdeal, conductorIdeal, Ideal.isCoprime_span_singleton_iff]
  simpa using IsCoprime.map (Nat.Coprime.isCoprime h) (Int.castRingHom (𝓞 K))

/-- At `f = 1` the conductor ideal is the unit ideal. -/
theorem conductorIdeal_one (K : Type*) [Field K] [NumberField K] :
    conductorIdeal K 1 = ⊤ := by
  rw [conductorIdeal, Nat.cast_one, Ideal.span_singleton_one]

/-- **CRT for the conductor quotient.**  For coprime `f, g`, the unit groups of
`𝓞 K / fg𝓞 K` and of `(𝓞 K/f𝓞 K) × (𝓞 K/g𝓞 K)` have the same cardinality. -/
theorem card_units_conductorQuotient_mul (K : Type*) [Field K] [NumberField K]
    {f g : ℕ} (h : Nat.Coprime f g) :
    Nat.card ((𝓞 K ⧸ conductorIdeal K (f * g))ˣ) =
      Nat.card ((𝓞 K ⧸ conductorIdeal K f)ˣ) *
        Nat.card ((𝓞 K ⧸ conductorIdeal K g)ˣ) := by
  rw [conductorIdeal_mul]
  let e : (𝓞 K ⧸ conductorIdeal K f * conductorIdeal K g)ˣ ≃*
      (𝓞 K ⧸ conductorIdeal K f)ˣ × (𝓞 K ⧸ conductorIdeal K g)ˣ :=
    (Units.mapEquiv
      (Ideal.quotientMulEquivQuotientProd _ _ (conductorIdeal_isCoprime K h)).toMulEquiv).trans
      MulEquiv.prodUnits
  rw [Nat.card_congr e.toEquiv, Nat.card_prod]

/-- **CRT for `ZMod`.**  For coprime `f, g`, the unit groups of `ZMod (fg)` and
of `ZMod f × ZMod g` have the same cardinality. -/
theorem card_units_zmod_mul {f g : ℕ} (h : Nat.Coprime f g) :
    Nat.card (ZMod (f * g))ˣ = Nat.card (ZMod f)ˣ * Nat.card (ZMod g)ˣ := by
  let e : (ZMod (f * g))ˣ ≃* (ZMod f)ˣ × (ZMod g)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits
  rw [Nat.card_congr e.toEquiv, Nat.card_prod]

/-! ## 2. The congruence unit number and its multiplicativity -/

/-- **The congruence unit number** `#(𝓞 K/f𝓞 K)^× / #(ℤ/f)^×`.

Because the reduction `(ℤ/f)^× → (𝓞 K/f𝓞 K)^×` is injective, this ratio is the
index of the embedded integer units in the units of the conductor quotient. -/
def orderCongruenceUnitNumber (K : Type*) [Field K] [NumberField K] (f : ℕ) : ℝ :=
  (Nat.card ((𝓞 K ⧸ conductorIdeal K f)ˣ) : ℝ) / (Nat.card (ZMod f)ˣ : ℝ)

/-- At `f = 1` the congruence unit number is `1`. -/
theorem orderCongruenceUnitNumber_one (K : Type*) [Field K] [NumberField K] :
    orderCongruenceUnitNumber K 1 = 1 := by
  unfold orderCongruenceUnitNumber
  rw [conductorIdeal_one]
  simp

/-- **Multiplicativity of the congruence unit number** for coprime conductors. -/
theorem orderCongruenceUnitNumber_mul_coprime (K : Type*) [Field K] [NumberField K]
    {f g : ℕ} (hf : 0 < f) (hg : 0 < g) (h : Nat.Coprime f g) :
    orderCongruenceUnitNumber K (f * g) =
      orderCongruenceUnitNumber K f * orderCongruenceUnitNumber K g := by
  unfold orderCongruenceUnitNumber
  rw [card_units_conductorQuotient_mul K h, card_units_zmod_mul h]
  have hf0 : (Nat.card (ZMod f)ˣ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := (ZMod f)ˣ)).ne'
  have hg0 : (Nat.card (ZMod g)ˣ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := (ZMod g)ˣ)).ne'
  push_cast
  field_simp

/-- Multiplicativity over a finite family of pairwise coprime positive integers. -/
theorem orderCongruenceUnitNumber_finset_prod (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (s : Finset ι) (a : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < a i)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (a i) (a j)) :
    orderCongruenceUnitNumber K (∏ i ∈ s, a i) =
      ∏ i ∈ s, orderCongruenceUnitNumber K (a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [orderCongruenceUnitNumber_one]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hposx : 0 < a x := hpos x (Finset.mem_insert_self x s)
    have hposs : ∀ i ∈ s, 0 < a i := fun i hi => hpos i (Finset.mem_insert_of_mem hi)
    have hcops : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (a i) (a j) :=
      fun i hi j hj hij =>
        hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hcopx : Nat.Coprime (a x) (∏ i ∈ s, a i) := by
      rw [Nat.coprime_prod_right_iff]
      intro i hi
      exact hcop x (Finset.mem_insert_self x s) i (Finset.mem_insert_of_mem hi)
        (fun h => hx (h ▸ hi))
    rw [orderCongruenceUnitNumber_mul_coprime K hposx (Finset.prod_pos hposs) hcopx,
      ih hposs hcops]

/-! ## 3. The conductor factor `∏_{p | f}(1 - χ(p)/p)` -/

/-- The conductor factor at a prime power is the single local factor. -/
theorem orderConductorFactor_prime_pow (D₀ : ℤ) {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    orderConductorFactor D₀ (p ^ k) = 1 - kroneckerRealChi D₀ p / (p : ℝ) := by
  rw [← conductorProductOf_kroneckerRealChi]
  exact conductorProductOf_prime_pow kroneckerRealChi D₀ hp hk

/-- The conductor factor is multiplicative for coprime conductors. -/
theorem orderConductorFactor_mul_coprime (D₀ : ℤ) {f g : ℕ} (h : Nat.Coprime f g) :
    orderConductorFactor D₀ (f * g) =
      orderConductorFactor D₀ f * orderConductorFactor D₀ g := by
  rw [← conductorProductOf_kroneckerRealChi, ← conductorProductOf_kroneckerRealChi,
    ← conductorProductOf_kroneckerRealChi]
  exact conductorProductOf_mul_coprime kroneckerRealChi D₀ h

/-! ## 4. The isolated local prime-power statement -/

/-- **The local prime-power congruence index formula.**

This is the genuine local computation of the conductor quotient `𝓞 K / p^k𝓞 K`:
the units of the residue ring, divided by the integer units `(ℤ/p^k)^×`, have
cardinality `p^k·(1 - χ(p)/p)`.  Equivalently, this is the local factor of the
order class-number formula, with `χ(p) = 1, -1, 0` according as `p` splits,
is inert, or ramifies in `K`. -/
def OrderCongruenceIndexPrimePower : Prop :=
  ∀ (D₀ : ℤ) (hD : IsFundamentalDiscriminant D₀) (p k : ℕ),
    p.Prime → 0 < k →
    letI : Fact (Irreducible (QuadPoly D₀)) :=
      ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
    orderCongruenceUnitNumber (ImaginaryQuadraticField D₀) (p ^ k) =
      (p ^ k : ℝ) * (1 - kroneckerRealChi D₀ p / (p : ℝ))

/-- **The global congruence index formula.**  The congruence unit number of the
conductor order is `f · ∏_{p | f}(1 - χ(p)/p)`. -/
def OrderCongruenceIndexFormula : Prop :=
  ∀ (D₀ : ℤ) (f : ℕ) (hD : IsFundamentalDiscriminant D₀), 0 < f →
    letI : Fact (Irreducible (QuadPoly D₀)) :=
      ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
    orderCongruenceUnitNumber (ImaginaryQuadraticField D₀) f =
      (f : ℝ) * orderConductorFactor D₀ f

/-- **Reduction from prime powers to the global congruence index formula.**

Using the prime factorization `f = ∏_{p | f} p^{v_p(f)}`, the multiplicativity of
the congruence unit number for coprime conductors, and the prime-power local
statement, we obtain the global formula.  No global formula is assumed. -/
theorem orderCongruenceIndexFormula_of_primePower
    (hloc : OrderCongruenceIndexPrimePower) : OrderCongruenceIndexFormula := by
  intro D₀ f hD hf
  letI : Fact (Irreducible (QuadPoly D₀)) :=
    ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
  let K := ImaginaryQuadraticField D₀
  have hf0 : f ≠ 0 := Nat.pos_iff_ne_zero.mp hf
  have hfac : f = ∏ p ∈ f.primeFactors, p ^ f.factorization p :=
    Nat.prod_primeFactors_pow_factorization hf0
  calc
    orderCongruenceUnitNumber K f =
        orderCongruenceUnitNumber K (∏ p ∈ f.primeFactors, p ^ f.factorization p) := by
      exact congrArg (orderCongruenceUnitNumber K) hfac
    _ = ∏ p ∈ f.primeFactors, orderCongruenceUnitNumber K (p ^ f.factorization p) := by
      apply orderCongruenceUnitNumber_finset_prod
      · intro p hp
        exact pow_pos (Nat.pos_of_mem_primeFactors hp) _
      · intro p hp q hq hpq
        exact Nat.coprime_pow_primes _ _
          (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hpq
    _ = ∏ p ∈ f.primeFactors,
          ((p ^ f.factorization p : ℝ) *
            (1 - kroneckerRealChi D₀ p / (p : ℝ))) := by
      apply Finset.prod_congr rfl
      intro p hp
      exact hloc D₀ hD p (f.factorization p) (Nat.prime_of_mem_primeFactors hp)
        (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hf0
          (Nat.dvd_of_mem_primeFactors hp))
    _ = (∏ p ∈ f.primeFactors, (p ^ f.factorization p : ℝ)) *
          ∏ p ∈ f.primeFactors, (1 - kroneckerRealChi D₀ p / (p : ℝ)) :=
      Finset.prod_mul_distrib
    _ = (f : ℝ) * orderConductorFactor D₀ f := by
      have hcast : (∏ p ∈ f.primeFactors, ((p ^ f.factorization p : ℕ) : ℝ)) = (f : ℝ) := by
        rw [← Nat.cast_prod, ← hfac]
      rw [show (∏ p ∈ f.primeFactors, (↑p : ℝ) ^ f.factorization p) =
            (∏ p ∈ f.primeFactors, ((p ^ f.factorization p : ℕ) : ℝ)) by
          apply Finset.prod_congr rfl
          intro p hp
          rw [Nat.cast_pow]]
      rw [hcast]
      simp [orderConductorFactor]

/-! ## 5. The structural exact-sequence input and the target -/

/-- **The relative Picard congruence formula.**

This is the cardinal form of the exact sequence
`1 → (𝓞 K)^× → (𝓞 K/f𝓞 K)^×/(ℤ/f)^× → Pic(O_f) → Pic(𝓞 K) → 1`
restricted to the relative Picard group:

`#Pic(𝓞 K / O_f) · [𝓞 K^× : O_f^×] = orderCongruenceUnitNumber K f`.

It is the statement that the relative Picard group is the cokernel of the
global unit map into the congruence quotient. -/
def OrderRelativePicCongruenceFormula : Prop :=
  ∀ (D₀ : ℤ) (f : ℕ) (hD : IsFundamentalDiscriminant D₀), 0 < f →
    letI : Fact (Irreducible (QuadPoly D₀)) :=
      ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
    orderRelativePicNumber (ImaginaryQuadraticField D₀) f *
        ((orderUnitSubgroup (ImaginaryQuadraticField D₀) f).index : ℝ) =
      orderCongruenceUnitNumber (ImaginaryQuadraticField D₀) f

/-- The structural formula and the congruence index formula give
`OrderUnitIndexFormula`. -/
theorem orderUnitIndexFormula_of_congruence
    (hcong : OrderCongruenceIndexFormula)
    (hrel : OrderRelativePicCongruenceFormula) : OrderUnitIndexFormula := by
  intro D₀ f hD hf
  letI : Fact (Irreducible (QuadPoly D₀)) :=
    ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
  rw [hrel D₀ f hD hf, hcong D₀ f hD hf]

/-- Consequently the relative Picard index formula holds. -/
theorem orderRelativePicIndexFormula_of_congruence
    (hcong : OrderCongruenceIndexFormula)
    (hrel : OrderRelativePicCongruenceFormula) : OrderRelativePicIndexFormula :=
  relativePicIndexFormula_of_unitIndexFormula
    (orderUnitIndexFormula_of_congruence hcong hrel)

/-- **Main reduction.**  The local prime-power congruence computation and the
relative Picard congruence formula imply the relative index formula. -/
theorem orderRelativePicIndexFormula_of_primePower_congruence
    (hloc : OrderCongruenceIndexPrimePower)
    (hrel : OrderRelativePicCongruenceFormula) : OrderRelativePicIndexFormula :=
  orderRelativePicIndexFormula_of_congruence
    (orderCongruenceIndexFormula_of_primePower hloc) hrel

/-- Conversely, the unit-index formula and the congruence index formula give
the relative Picard congruence formula. -/
theorem relativePicCongruenceFormula_of_unitIndexFormula
    (hcong : OrderCongruenceIndexFormula)
    (hunit : OrderUnitIndexFormula) : OrderRelativePicCongruenceFormula := by
  intro D₀ f hD hf
  letI : Fact (Irreducible (QuadPoly D₀)) :=
    ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
  rw [hunit D₀ f hD hf, hcong D₀ f hD hf]

/-- The congruence and unit-index forms of the relative Picard statement are
equivalent once the congruence unit number is computed. -/
theorem orderRelativePicCongruenceFormula_iff_unitIndexFormula
    (hcong : OrderCongruenceIndexFormula) :
    OrderRelativePicCongruenceFormula ↔ OrderUnitIndexFormula :=
  ⟨orderUnitIndexFormula_of_congruence hcong,
    relativePicCongruenceFormula_of_unitIndexFormula hcong⟩

/-- Conversely, the target together with the congruence index formula recovers
the structural relative Picard congruence formula.  Hence, once the congruence
unit number is computed, the structural formula carries exactly the remaining
content of the target. -/
theorem relativePicCongruenceFormula_of_relativePicIndexFormula
    (hcong : OrderCongruenceIndexFormula)
    (hindex : OrderRelativePicIndexFormula) : OrderRelativePicCongruenceFormula :=
  relativePicCongruenceFormula_of_unitIndexFormula hcong
    (unitIndexFormula_of_relativePicIndexFormula hindex)

/-- **Exactness of the isolation.**  Under the congruence index formula, the
relative Picard congruence formula and the relative index formula are
equivalent. -/
theorem orderRelativePicIndexFormula_iff_congruence
    (hcong : OrderCongruenceIndexFormula) :
    OrderRelativePicIndexFormula ↔ OrderRelativePicCongruenceFormula :=
  ⟨relativePicCongruenceFormula_of_relativePicIndexFormula hcong,
    orderRelativePicIndexFormula_of_congruence hcong⟩

/-- **From the local input to the order class-number relation.**  Together
with the standard surjectivity of the Picard restriction map, the local
prime-power computation and the relative Picard congruence formula imply
`OrderPicConductorRelation`. -/
theorem orderPicConductorRelation_of_primePower_congruence
    (hsurj : OrderPicRestrictionSurjective)
    (hloc : OrderCongruenceIndexPrimePower)
    (hrel : OrderRelativePicCongruenceFormula) :
    OrderPicConductorRelation :=
  orderPicConductorRelation_of_inputs hsurj
    (orderRelativePicIndexFormula_of_primePower_congruence hloc hrel)

/-! ## 6. The endpoint `f = 1` -/

/-- At `f = 1` the conductor order is the maximal order, so the order unit
subgroup is everything. -/
theorem orderUnitSubgroup_one_eq_top (K : Type*) [Field K] [NumberField K] :
    orderUnitSubgroup K 1 = ⊤ := by
  rw [orderUnitSubgroup, eq_top_iff]
  rintro x -
  let e := (conductorOrderOneRingEquiv K).toMulEquiv
  refine ⟨(Units.mapEquiv e).symm x, ?_⟩
  have he : (conductorOrderToRingOfIntegers K 1).toMonoidHom = e.toMonoidHom := by
    ext y
    rfl
  rw [he]
  apply Units.ext
  simp

/-- The unit index at `f = 1` is `1`. -/
theorem orderUnitSubgroup_index_one (K : Type*) [Field K] [NumberField K] :
    (orderUnitSubgroup K 1).index = 1 := by
  rw [orderUnitSubgroup_one_eq_top, Subgroup.index_top]

/-- **The relative Picard congruence formula at `f = 1`.** -/
theorem orderRelativePicCongruence_at_one {D₀ : ℤ}
    (hD : IsFundamentalDiscriminant D₀) :
    letI : Fact (Irreducible (QuadPoly D₀)) :=
      ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
    orderRelativePicNumber (ImaginaryQuadraticField D₀) 1 *
        ((orderUnitSubgroup (ImaginaryQuadraticField D₀) 1).index : ℝ) =
      orderCongruenceUnitNumber (ImaginaryQuadraticField D₀) 1 := by
  letI : Fact (Irreducible (QuadPoly D₀)) :=
    ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
  rw [orderRelativePicNumber_one, orderUnitSubgroup_index_one,
    orderCongruenceUnitNumber_one]
  norm_num

/-- **The congruence index formula at `f = 1`.** -/
theorem orderCongruenceIndex_at_one {D₀ : ℤ}
    (hD : IsFundamentalDiscriminant D₀) :
    letI : Fact (Irreducible (QuadPoly D₀)) :=
      ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
    orderCongruenceUnitNumber (ImaginaryQuadraticField D₀) 1 =
      (1 : ℝ) * orderConductorFactor D₀ 1 := by
  letI : Fact (Irreducible (QuadPoly D₀)) :=
    ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
  rw [orderCongruenceUnitNumber_one]
  simp [orderConductorFactor]

end

#print axioms card_units_conductorQuotient_mul
#print axioms orderCongruenceUnitNumber_mul_coprime
#print axioms orderCongruenceUnitNumber_finset_prod
#print axioms orderCongruenceIndexFormula_of_primePower
#print axioms orderUnitIndexFormula_of_congruence
#print axioms orderRelativePicIndexFormula_of_primePower_congruence
#print axioms orderRelativePicIndexFormula_iff_congruence
#print axioms orderPicConductorRelation_of_primePower_congruence
#print axioms orderUnitSubgroup_one_eq_top
#print axioms orderRelativePicCongruence_at_one

end Cogentic.RandomizedL27OrderIndex
