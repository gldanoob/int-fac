import Cogentic.RandomizedL27OrderIndex
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.NumberTheory.NumberField.Ideal.Basic

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-!
# L27: the local prime-power congruence index

`Cogentic.RandomizedL27OrderIndex` isolated the local computation

`orderCongruenceUnitNumber K (p^k) = p^k · (1 - χ(p)/p)`

as `OrderCongruenceIndexPrimePower`, and proved that it implies the global
congruence index formula (via CRT multiplicativity) and hence the relative
Picard index formula.

The present file attacks the local statement itself.  The main new input is a
purely ring-theoretic computation:

* for a Dedekind domain `S`, a maximal ideal `P ≠ ⊥` and `n > 0`,
  `#(S / P^n)^× = q^(n-1) · (q - 1)` where `q = #(S / P)`
  (`card_units_quotient_prime_pow`).

Combining this with the Chinese remainder theorem gives the unit count of
`𝓞 K / p^k 𝓞 K` for each splitting type of `p`:

* split: `#(𝓞 K / p^k 𝓞 K)^× = (p^(k-1)(p-1))^2`;
* inert: `#(𝓞 K / p^k 𝓞 K)^× = p^(2k-2)(p^2 - 1)`;
* ramified: `#(𝓞 K / p^k 𝓞 K)^× = p^(2k-1)(p - 1)`.

Dividing by `#(ZMod (p^k))^× = p^(k-1)(p-1)` yields respectively
`p^k(1 - 1/p)`, `p^k(1 + 1/p)` and `p^k`, which is the desired formula with
`χ(p) = 1, -1, 0`.

The only input not available in Mathlib is the classical **local splitting
law** identifying these three cases with the Kronecker symbol.  We isolate it
as the explicit statement `PrimePowerSplittingData`: for each prime `p` either
`p` splits as two primes of norm `p` (and `χ(p) = 1`), is inert as one prime of
norm `p^2` (and `χ(p) = -1`), or ramifies as the square of a prime of norm `p`
(and `χ(p) = 0`).  This is a statement about ideals of `𝓞 K`, strictly smaller
than the unit-count formula, and we prove that it implies
`OrderCongruenceIndexPrimePower` and hence all the global reductions.

No `sorry`, `admit`, `axiom`, or `native_decide` is used, and no class number,
weight or `L`-value is set to zero.
-/

namespace Cogentic.RandomizedL27OrderIndexProof

open NumberField
open Cogentic.RandomizedL27OrderIndex
open Cogentic.RandomizedL27OrderConductor
open Cogentic.RandomizedL27OrderResidue
open Cogentic.RandomizedL27OrderZeta
open Cogentic.RandomizedL27ClassNumberFormula
open Cogentic.RandomizedL27OrderPic

noncomputable section

/-! ## 1. The local unit count for a prime power of a maximal ideal -/

/-- Cardinality of the quotient by a power of a maximal ideal in a Dedekind
domain: `#(S / P^n) = #(S / P)^n`. -/
theorem card_quotient_prime_pow
    {S : Type*} [CommRing S] [IsDedekindDomain S]
    (P : Ideal S) [P.IsMaximal] (hP : P ≠ ⊥) (n : ℕ) :
    Nat.card (S ⧸ P ^ n) = (Nat.card (S ⧸ P)) ^ n := by
  have h := cardQuot_pow_of_prime (S := S) (P := P) hP (i := n)
  simpa [Submodule.cardQuot_apply] using h

/-- The kernel ideal `P / P^n` has cardinality `q^(n-1)`, where `q = #(S / P)`. -/
theorem card_kernel_prime_pow
    {S : Type*} [CommRing S] [IsDedekindDomain S]
    (P : Ideal S) [P.IsMaximal] (hP : P ≠ ⊥) {n : ℕ} (hn : 0 < n)
    [Finite (S ⧸ P)] :
    Nat.card (Submodule.map (Submodule.mkQ (P ^ n)) (P : Submodule S S)) =
      (Nat.card (S ⧸ P)) ^ (n - 1) := by
  have hle : (P ^ n : Ideal S) ≤ P := Ideal.pow_le_self hn.ne'
  have hmul := Submodule.card_quotient_mul_card_quotient
    (P : Submodule S S) ((P ^ n : Ideal S) : Submodule S S) hle
  have hpow := card_quotient_prime_pow (S := S) P hP n
  rw [hpow] at hmul
  haveI : Nonempty (S ⧸ P) := ⟨0⟩
  have hq : 0 < Nat.card (S ⧸ P) := Nat.card_pos
  have hqpow : (Nat.card (S ⧸ P)) ^ n =
      (Nat.card (S ⧸ P)) ^ (n - 1) * Nat.card (S ⧸ P) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [pow_succ]
  rw [hqpow] at hmul
  exact Nat.mul_right_cancel hq hmul

/-- For `t` in the image of `P` in `S ⧸ P^n`, the element `1 + t` is a unit. -/
def unitOfMem
    {S : Type*} [CommRing S] [IsDedekindDomain S]
    (P : Ideal S) [P.IsMaximal] {n : ℕ} (hn : 0 < n)
    [Finite (S ⧸ P)]
    (t : S ⧸ P ^ n)
    (ht : t ∈ Submodule.map (Submodule.mkQ (P ^ n)) (P : Submodule S S)) :
    (S ⧸ P ^ n)ˣ := by
  classical
  let x := Classical.choose (Submodule.mem_map.mp ht)
  have hspec := Classical.choose_spec (Submodule.mem_map.mp ht)
  have hxP : x ∈ (P : Submodule S S) := hspec.1
  have hxnot : 1 + x ∉ P := by
    intro hmem
    have h1 : (1 : S) ∈ P := by
      have := Ideal.sub_mem P hmem hxP
      simpa using this
    exact (Ideal.IsMaximal.ne_top inferInstance) ((P.eq_top_iff_one).mpr h1)
  exact (Ideal.Quotient.isUnit_mk_pow_of_notMem (I := P) hxnot).unit

theorem unitOfMem_val
    {S : Type*} [CommRing S] [IsDedekindDomain S]
    (P : Ideal S) [P.IsMaximal] {n : ℕ} (hn : 0 < n)
    [Finite (S ⧸ P)]
    (t : S ⧸ P ^ n)
    (ht : t ∈ Submodule.map (Submodule.mkQ (P ^ n)) (P : Submodule S S)) :
    (unitOfMem P hn t ht : S ⧸ P ^ n) = 1 + t := by
  classical
  unfold unitOfMem
  rw [IsUnit.unit_spec, map_add, map_one]
  congr 1
  exact (Classical.choose_spec (Submodule.mem_map.mp ht)).2

/-- **The local unit count.**  In a Dedekind domain `S`, the units of
`S / P^n` number `q^(n-1) · (q - 1)`, where `q = #(S / P)` is the residue
cardinality of the maximal ideal `P`. -/
theorem card_units_quotient_prime_pow
    {S : Type*} [CommRing S] [IsDedekindDomain S]
    (P : Ideal S) [P.IsMaximal] (hP : P ≠ ⊥) {n : ℕ} (hn : 0 < n)
    [Finite (S ⧸ P)] :
    Nat.card (S ⧸ P ^ n)ˣ =
      (Nat.card (S ⧸ P)) ^ (n - 1) * (Nat.card (S ⧸ P) - 1) := by
  letI : Field (S ⧸ P) := Ideal.Quotient.field P
  have hle : P ^ n ≤ P := Ideal.pow_le_self hn.ne'
  let f : (S ⧸ P ^ n)ˣ →* (S ⧸ P)ˣ :=
    Units.map (Ideal.Quotient.factor hle)
  have hf_surj : Function.Surjective f := by
    intro v
    obtain ⟨x, hx⟩ : ∃ x : S, Ideal.Quotient.mk P x = (v : S ⧸ P) :=
      Ideal.Quotient.mk_surjective v.val
    have hxnot : x ∉ P := by
      intro hmem
      have hzero : Ideal.Quotient.mk P x = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
      rw [hzero] at hx
      exact v.ne_zero hx.symm
    have hunit : IsUnit (Ideal.Quotient.mk (P ^ n) x) :=
      Ideal.Quotient.isUnit_mk_pow_of_notMem (I := P) hxnot
    refine ⟨hunit.unit, ?_⟩
    apply Units.ext
    change Ideal.Quotient.factor hle (Ideal.Quotient.mk (P ^ n) x) = (v : S ⧸ P)
    rw [Ideal.Quotient.factor_mk]
    exact hx
  have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  have hquot : Nat.card ((S ⧸ P ^ n)ˣ ⧸ f.ker) = Nat.card (S ⧸ P)ˣ := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
    have hrange : f.range = ⊤ := MonoidHom.range_eq_top.mpr hf_surj
    rw [hrange, Subgroup.card_top]
  rw [hquot] at hcard
  have hker : Nat.card f.ker =
      Nat.card (Submodule.map (Submodule.mkQ (P ^ n)) (P : Submodule S S)) := by
    let e : f.ker ≃ Submodule.map (Submodule.mkQ (P ^ n)) (P : Submodule S S) :=
      { toFun := fun u => ⟨(u.1 : S ⧸ P ^ n) - 1, by
          have hu : Ideal.Quotient.factor hle (u.1 : S ⧸ P ^ n) = 1 := by
            have h := congrArg (fun v : (S ⧸ P)ˣ => (v : S ⧸ P)) u.2
            exact h
          have hmem : (u.1 : S ⧸ P ^ n) - 1 ∈ RingHom.ker (Ideal.Quotient.factor hle) := by
            rw [RingHom.mem_ker, map_sub, hu, map_one, sub_self]
          rw [Ideal.Quotient.factor_ker] at hmem
          obtain ⟨a, haP, haeq⟩ := (Ideal.mem_map_iff_of_surjective
            (Ideal.Quotient.mk (P ^ n)) Ideal.Quotient.mk_surjective).mp hmem
          exact Submodule.mem_map.mpr ⟨a, haP, haeq⟩⟩
        invFun := fun t => by
          have ht : (t : S ⧸ P ^ n) ∈
              Submodule.map (Submodule.mkQ (P ^ n)) (P : Submodule S S) := t.2
          refine ⟨unitOfMem P hn (t : S ⧸ P ^ n) ht, ?_⟩
          apply Units.ext
          change Ideal.Quotient.factor hle
            ((unitOfMem P hn (t : S ⧸ P ^ n) ht : (S ⧸ P ^ n)ˣ) : S ⧸ P ^ n) = 1
          rw [unitOfMem_val, map_add, map_one]
          have ht' : (t : S ⧸ P ^ n) ∈
              Ideal.map (Ideal.Quotient.mk (P ^ n)) P := by
            obtain ⟨a, haP, haeq⟩ := Submodule.mem_map.mp ht
            exact (Ideal.mem_map_iff_of_surjective
              (Ideal.Quotient.mk (P ^ n)) Ideal.Quotient.mk_surjective).mpr ⟨a, haP, haeq⟩
          have hfac : Ideal.Quotient.factor hle (t : S ⧸ P ^ n) = 0 := by
            rw [← RingHom.mem_ker]
            rw [Ideal.Quotient.factor_ker]
            exact ht'
          rw [hfac, add_zero]
        left_inv := by
          intro u
          apply Subtype.ext
          apply Units.ext
          have hker : (u.1 : S ⧸ P ^ n) - 1 ∈
              Submodule.map (Submodule.mkQ (P ^ n)) (P : Submodule S S) := by
            have hu : Ideal.Quotient.factor hle (u.1 : S ⧸ P ^ n) = 1 := by
              have h := congrArg (fun v : (S ⧸ P)ˣ => (v : S ⧸ P)) u.2
              exact h
            have hmem : (u.1 : S ⧸ P ^ n) - 1 ∈
                RingHom.ker (Ideal.Quotient.factor hle) := by
              rw [RingHom.mem_ker, map_sub, hu, map_one, sub_self]
            rw [Ideal.Quotient.factor_ker] at hmem
            obtain ⟨a, haP, haeq⟩ := (Ideal.mem_map_iff_of_surjective
              (Ideal.Quotient.mk (P ^ n)) Ideal.Quotient.mk_surjective).mp hmem
            exact Submodule.mem_map.mpr ⟨a, haP, haeq⟩
          change ((unitOfMem P hn ((u.1 : S ⧸ P ^ n) - 1) hker :
            (S ⧸ P ^ n)ˣ) : S ⧸ P ^ n) = _
          rw [unitOfMem_val]
          ring
        right_inv := by
          intro t
          apply Subtype.ext
          change ((unitOfMem P hn (t : S ⧸ P ^ n) t.2 : S ⧸ P ^ n) - 1) = _
          rw [unitOfMem_val]
          ring }
    exact Nat.card_congr e
  rw [hker, card_kernel_prime_pow P hP hn] at hcard
  have hunits : Nat.card (S ⧸ P)ˣ = Nat.card (S ⧸ P) - 1 := Nat.card_units (S ⧸ P)
  rw [hunits] at hcard
  rw [mul_comm] at hcard
  exact hcard

/-- Multiplicativity of the unit count for coprime ideals (CRT). -/
theorem card_units_quotient_mul_coprime
    {S : Type*} [CommRing S] [IsDedekindDomain S]
    {I J : Ideal S} (h : IsCoprime I J) :
    Nat.card (S ⧸ I * J)ˣ = Nat.card (S ⧸ I)ˣ * Nat.card (S ⧸ J)ˣ := by
  let e : (S ⧸ I * J)ˣ ≃* (S ⧸ I)ˣ × (S ⧸ J)ˣ :=
    (Units.mapEquiv (Ideal.quotientMulEquivQuotientProd I J h).toMulEquiv).trans
      MulEquiv.prodUnits
  rw [Nat.card_congr e.toEquiv, Nat.card_prod]

/-! ## 2. The three local splitting types -/

/-- **Split case.**  If `p` factors as the product of two distinct maximal
ideals of residue cardinality `p`, then the units of `S / p^k` number
`(p^(k-1)(p-1))^2`. -/
theorem card_units_span_split
    {S : Type*} [CommRing S] [IsDedekindDomain S]
    {p : ℕ} (hp : p.Prime)
    {P Q : Ideal S} [P.IsMaximal] [Q.IsMaximal]
    (hP : P ≠ ⊥) (hQ : Q ≠ ⊥) (hPQ : P ≠ Q)
    (hfac : Ideal.span {(p : S)} = P * Q)
    (hPn : Nat.card (S ⧸ P) = p) (hQn : Nat.card (S ⧸ Q) = p)
    {k : ℕ} (hk : 0 < k) :
    Nat.card (S ⧸ Ideal.span {(p : S)} ^ k)ˣ =
      (p ^ (k - 1) * (p - 1)) ^ 2 := by
  haveI : Finite (S ⧸ P) := Nat.finite_of_card_ne_zero (by rw [hPn]; exact hp.ne_zero)
  haveI : Finite (S ⧸ Q) := Nat.finite_of_card_ne_zero (by rw [hQn]; exact hp.ne_zero)
  have hspan : Ideal.span {(p : S)} ^ k = P ^ k * Q ^ k := by
    rw [hfac, mul_pow]
  rw [hspan, card_units_quotient_mul_coprime (Ideal.isCoprime_of_isMaximal hPQ).pow]
  rw [card_units_quotient_prime_pow P hP hk, card_units_quotient_prime_pow Q hQ hk,
    hPn, hQn]
  ring

/-- **Inert case.**  If `p` generates a maximal ideal of residue cardinality
`p^2`, then the units of `S / p^k` number `(p^2)^(k-1) · (p^2 - 1)`. -/
theorem card_units_span_inert
    {S : Type*} [CommRing S] [IsDedekindDomain S]
    {p : ℕ} (hp : p.Prime)
    {P : Ideal S} [P.IsMaximal] (hP : P ≠ ⊥)
    (hfac : Ideal.span {(p : S)} = P)
    (hPn : Nat.card (S ⧸ P) = p ^ 2)
    {k : ℕ} (hk : 0 < k) :
    Nat.card (S ⧸ Ideal.span {(p : S)} ^ k)ˣ =
      (p ^ 2) ^ (k - 1) * (p ^ 2 - 1) := by
  haveI : Finite (S ⧸ P) := Nat.finite_of_card_ne_zero (by rw [hPn]; exact pow_ne_zero _ hp.ne_zero)
  rw [hfac, card_units_quotient_prime_pow P hP hk, hPn]

/-- **Ramified case.**  If `p` generates the square of a maximal ideal of
residue cardinality `p`, then the units of `S / p^k` number
`p^(2k-1) · (p - 1)`. -/
theorem card_units_span_ramified
    {S : Type*} [CommRing S] [IsDedekindDomain S]
    {p : ℕ} (hp : p.Prime)
    {P : Ideal S} [P.IsMaximal] (hP : P ≠ ⊥)
    (hfac : Ideal.span {(p : S)} = P ^ 2)
    (hPn : Nat.card (S ⧸ P) = p)
    {k : ℕ} (hk : 0 < k) :
    Nat.card (S ⧸ Ideal.span {(p : S)} ^ k)ˣ =
      p ^ (2 * k - 1) * (p - 1) := by
  haveI : Finite (S ⧸ P) := Nat.finite_of_card_ne_zero (by rw [hPn]; exact hp.ne_zero)
  have hspan : Ideal.span {(p : S)} ^ k = P ^ (2 * k) := by
    rw [hfac, pow_mul]
  rw [hspan, card_units_quotient_prime_pow P hP (by omega) , hPn]

/-! ## 3. The conductor ideal and the arithmetic of `ZMod` -/

/-- The conductor ideal at `p^k` is the `k`-th power of the conductor ideal at `p`. -/
theorem conductorIdeal_prime_pow (K : Type*) [Field K] [NumberField K] (p k : ℕ) :
    conductorIdeal K (p ^ k) = conductorIdeal K p ^ k := by
  unfold conductorIdeal
  rw [Nat.cast_pow, ← Ideal.span_singleton_pow]

/-- The number of units of `ZMod (p^k)`. -/
theorem card_units_zmod_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    Nat.card (ZMod (p ^ k))ˣ = p ^ (k - 1) * (p - 1) := by
  haveI : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hk]

/-! ## 4. Real arithmetic for the three local factors -/

theorem cast_prime_pow_sub_one {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k) :
    ((p ^ (k - 1) * (p - 1) : ℕ) : ℝ) =
      (p : ℝ) ^ k * (1 - 1 / (p : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hkpow : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * (p : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp [pow_succ]
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  rw [hkpow]
  field_simp [hp0]

theorem cast_prime_pow_sub_one_ne_zero {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k) :
    ((p ^ (k - 1) * (p - 1) : ℕ) : ℝ) ≠ 0 := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  have hpos : (0 : ℝ) < (p : ℝ) ^ (k - 1) * ((p : ℝ) - 1) :=
    mul_pos (pow_pos hp0 _) hp1
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  exact hpos.ne'

/-- Explicit cast of the inert numerator as `p^k(1+1/p)` times the denominator. -/
theorem cast_inert {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k) :
    (((p ^ 2) ^ (k - 1) * (p ^ 2 - 1) : ℕ) : ℝ) =
      ((p : ℝ) ^ k * (1 + 1 / (p : ℝ))) *
        ((p ^ (k - 1) * (p - 1) : ℕ) : ℝ) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hkpow : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * (p : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp [pow_succ]
  have h1 : ((p ^ 2 - 1 : ℕ) : ℝ) = (p : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub (by exact Nat.succ_le_of_lt (pow_pos hp.pos 2)), Nat.cast_pow,
      Nat.cast_one]
  have h2 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have h3 : (((p ^ 2) ^ (k - 1) : ℕ) : ℝ) =
      ((p : ℝ) ^ (k - 1)) ^ 2 := by
    rw [Nat.cast_pow, Nat.cast_pow]
    conv_lhs => rw [← pow_mul]
    rw [show (2 : ℕ) * (k - 1) = (k - 1) + (k - 1) by omega, pow_add]
    ring
  rw [Nat.cast_mul, h1, h3, Nat.cast_mul, Nat.cast_pow, h2, hkpow]
  field_simp [hp0]
  ring

/-- Split local factor: `(p^(k-1)(p-1))^2 / (p^(k-1)(p-1)) = p^k(1 - 1/p)`. -/
theorem ratio_split {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k) :
    (((p ^ (k - 1) * (p - 1)) ^ 2 : ℕ) : ℝ) /
        ((p ^ (k - 1) * (p - 1) : ℕ) : ℝ) =
      (p : ℝ) ^ k * (1 - 1 / (p : ℝ)) := by
  have hne := cast_prime_pow_sub_one_ne_zero hp hk
  rw [show (((p ^ (k - 1) * (p - 1)) ^ 2 : ℕ) : ℝ) =
      ((p ^ (k - 1) * (p - 1) : ℕ) : ℝ) * ((p ^ (k - 1) * (p - 1) : ℕ) : ℝ) by
    push_cast
    ring]
  rw [mul_div_cancel_right₀ _ hne]
  exact cast_prime_pow_sub_one hp hk

/-- Inert local factor: `(p^2)^(k-1)(p^2-1) / (p^(k-1)(p-1)) = p^k(1 + 1/p)`. -/
theorem ratio_inert {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k) :
    (((p ^ 2) ^ (k - 1) * (p ^ 2 - 1) : ℕ) : ℝ) /
        ((p ^ (k - 1) * (p - 1) : ℕ) : ℝ) =
      (p : ℝ) ^ k * (1 + 1 / (p : ℝ)) := by
  have hne := cast_prime_pow_sub_one_ne_zero hp hk
  rw [cast_inert hp hk, mul_div_cancel_right₀ _ hne]

/-- Explicit cast of the ramified numerator as `p^k` times the denominator. -/
theorem cast_ramified {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k) :
    ((p ^ (2 * k - 1) * (p - 1) : ℕ) : ℝ) =
      (p : ℝ) ^ k * ((p ^ (k - 1) * (p - 1) : ℕ) : ℝ) := by
  have hexp : 2 * k - 1 = k + (k - 1) := by omega
  have hck : (p : ℝ) ^ (2 * k - 1) = (p : ℝ) ^ k * (p : ℝ) ^ (k - 1) := by
    rw [hexp, pow_add]
  have h2 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  rw [Nat.cast_mul, Nat.cast_pow, hck, Nat.cast_mul, Nat.cast_pow, h2]
  ring

/-- Ramified local factor: `p^(2k-1)(p-1) / (p^(k-1)(p-1)) = p^k`. -/
theorem ratio_ramified {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k) :
    ((p ^ (2 * k - 1) * (p - 1) : ℕ) : ℝ) /
        ((p ^ (k - 1) * (p - 1) : ℕ) : ℝ) = (p : ℝ) ^ k := by
  have hne := cast_prime_pow_sub_one_ne_zero hp hk
  rw [cast_ramified hp hk, mul_div_cancel_right₀ _ hne]

/-! ## 5. The local statement for the concrete imaginary quadratic field -/

/-- `p` splits as two distinct primes of residue cardinality `p`. -/
def SplitAt (K : Type*) [Field K] [NumberField K] (p : ℕ) : Prop :=
  ∃ P Q : Ideal (𝓞 K), P.IsMaximal ∧ Q.IsMaximal ∧ P ≠ Q ∧
    Ideal.span {(p : 𝓞 K)} = P * Q ∧
    Nat.card (𝓞 K ⧸ P) = p ∧ Nat.card (𝓞 K ⧸ Q) = p

/-- `p` is inert: it generates one prime of residue cardinality `p^2`. -/
def InertAt (K : Type*) [Field K] [NumberField K] (p : ℕ) : Prop :=
  ∃ P : Ideal (𝓞 K), P.IsMaximal ∧
    Ideal.span {(p : 𝓞 K)} = P ∧ Nat.card (𝓞 K ⧸ P) = p ^ 2

/-- `p` ramifies: it generates the square of a prime of residue cardinality `p`. -/
def RamifiedAt (K : Type*) [Field K] [NumberField K] (p : ℕ) : Prop :=
  ∃ P : Ideal (𝓞 K), P.IsMaximal ∧
    Ideal.span {(p : 𝓞 K)} = P ^ 2 ∧ Nat.card (𝓞 K ⧸ P) = p

/-- **The local splitting law.**  For every prime `p`, exactly one of the three
splitting types occurs, and the Kronecker character records which:
`χ(p) = 1` for split, `χ(p) = -1` for inert, `χ(p) = 0` for ramified.

This is the classical splitting law for primes in a quadratic field, expressed
directly in terms of the ideals of `𝓞 K`.  It is strictly weaker than the
unit-count formula proved below. -/
def PrimePowerSplittingData (D₀ : ℤ) (hD : IsFundamentalDiscriminant D₀) (p : ℕ) : Prop :=
  letI : Fact (Irreducible (QuadPoly D₀)) :=
    ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
  (kroneckerRealChi D₀ p = 1 ∧ SplitAt (ImaginaryQuadraticField D₀) p) ∨
  (kroneckerRealChi D₀ p = -1 ∧ InertAt (ImaginaryQuadraticField D₀) p) ∨
  (kroneckerRealChi D₀ p = 0 ∧ RamifiedAt (ImaginaryQuadraticField D₀) p)

/-- The split case of the local statement. -/
theorem orderCongruenceUnitNumber_prime_pow_split
    {D₀ : ℤ} (hD : IsFundamentalDiscriminant D₀)
    [Fact (Irreducible (QuadPoly D₀))]
    {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k)
    {P Q : Ideal (𝓞 (ImaginaryQuadraticField D₀))} [P.IsMaximal] [Q.IsMaximal]
    (hPQ : P ≠ Q)
    (hfac : Ideal.span {(p : 𝓞 (ImaginaryQuadraticField D₀))} = P * Q)
    (hPn : Nat.card (𝓞 (ImaginaryQuadraticField D₀) ⧸ P) = p)
    (hQn : Nat.card (𝓞 (ImaginaryQuadraticField D₀) ⧸ Q) = p)
    (hchi : kroneckerRealChi D₀ p = 1) :
    orderCongruenceUnitNumber (ImaginaryQuadraticField D₀) (p ^ k) =
      (p ^ k : ℝ) * (1 - kroneckerRealChi D₀ p / (p : ℝ)) := by
  let K := ImaginaryQuadraticField D₀
  haveI : NeZero P := inferInstance
  haveI : NeZero Q := inferInstance
  have hnum : Nat.card (𝓞 K ⧸ conductorIdeal K (p ^ k))ˣ =
      (p ^ (k - 1) * (p - 1)) ^ 2 := by
    rw [conductorIdeal_prime_pow K p k]
    exact card_units_span_split (S := 𝓞 K) hp (NeZero.ne P) (NeZero.ne Q) hPQ hfac hPn hQn hk
  have hden : Nat.card (ZMod (p ^ k))ˣ = p ^ (k - 1) * (p - 1) :=
    card_units_zmod_prime_pow hp hk
  unfold orderCongruenceUnitNumber
  rw [hnum, hden, hchi]
  exact ratio_split hp hk

/-- The inert case of the local statement. -/
theorem orderCongruenceUnitNumber_prime_pow_inert
    {D₀ : ℤ} (hD : IsFundamentalDiscriminant D₀)
    [Fact (Irreducible (QuadPoly D₀))]
    {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k)
    {P : Ideal (𝓞 (ImaginaryQuadraticField D₀))} [P.IsMaximal]
    (hfac : Ideal.span {(p : 𝓞 (ImaginaryQuadraticField D₀))} = P)
    (hPn : Nat.card (𝓞 (ImaginaryQuadraticField D₀) ⧸ P) = p ^ 2)
    (hchi : kroneckerRealChi D₀ p = -1) :
    orderCongruenceUnitNumber (ImaginaryQuadraticField D₀) (p ^ k) =
      (p ^ k : ℝ) * (1 - kroneckerRealChi D₀ p / (p : ℝ)) := by
  let K := ImaginaryQuadraticField D₀
  haveI : NeZero P := inferInstance
  have hnum : Nat.card (𝓞 K ⧸ conductorIdeal K (p ^ k))ˣ =
      (p ^ 2) ^ (k - 1) * (p ^ 2 - 1) := by
    rw [conductorIdeal_prime_pow K p k]
    exact card_units_span_inert (S := 𝓞 K) hp (NeZero.ne P) hfac hPn hk
  have hden : Nat.card (ZMod (p ^ k))ˣ = p ^ (k - 1) * (p - 1) :=
    card_units_zmod_prime_pow hp hk
  unfold orderCongruenceUnitNumber
  rw [hnum, hden, hchi]
  have h := ratio_inert hp hk
  simpa [neg_div, sub_neg_eq_add] using h

/-- The ramified case of the local statement. -/
theorem orderCongruenceUnitNumber_prime_pow_ramified
    {D₀ : ℤ} (hD : IsFundamentalDiscriminant D₀)
    [Fact (Irreducible (QuadPoly D₀))]
    {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k)
    {P : Ideal (𝓞 (ImaginaryQuadraticField D₀))} [P.IsMaximal]
    (hfac : Ideal.span {(p : 𝓞 (ImaginaryQuadraticField D₀))} = P ^ 2)
    (hPn : Nat.card (𝓞 (ImaginaryQuadraticField D₀) ⧸ P) = p)
    (hchi : kroneckerRealChi D₀ p = 0) :
    orderCongruenceUnitNumber (ImaginaryQuadraticField D₀) (p ^ k) =
      (p ^ k : ℝ) * (1 - kroneckerRealChi D₀ p / (p : ℝ)) := by
  let K := ImaginaryQuadraticField D₀
  haveI : NeZero P := inferInstance
  have hnum : Nat.card (𝓞 K ⧸ conductorIdeal K (p ^ k))ˣ =
      p ^ (2 * k - 1) * (p - 1) := by
    rw [conductorIdeal_prime_pow K p k]
    exact card_units_span_ramified (S := 𝓞 K) hp (NeZero.ne P) hfac hPn hk
  have hden : Nat.card (ZMod (p ^ k))ˣ = p ^ (k - 1) * (p - 1) :=
    card_units_zmod_prime_pow hp hk
  unfold orderCongruenceUnitNumber
  rw [hnum, hden, hchi]
  simpa using ratio_ramified hp hk

/-- **The local prime-power statement from the splitting law.** -/
theorem orderCongruenceUnitNumber_prime_pow_of_splittingData
    {D₀ : ℤ} (hD : IsFundamentalDiscriminant D₀)
    [Fact (Irreducible (QuadPoly D₀))] {p k : ℕ}
    (hp : p.Prime) (hk : 0 < k)
    (hdata : PrimePowerSplittingData D₀ hD p) :
    orderCongruenceUnitNumber (ImaginaryQuadraticField D₀) (p ^ k) =
      (p ^ k : ℝ) * (1 - kroneckerRealChi D₀ p / (p : ℝ)) := by
  dsimp only [PrimePowerSplittingData] at hdata
  rcases hdata with ⟨hchi, hsplit⟩ | ⟨hchi, hinert⟩ | ⟨hchi, hram⟩
  · obtain ⟨P, Q, hPmax, hQmax, hPQ, hfac, hPn, hQn⟩ := hsplit
    letI : P.IsMaximal := hPmax
    letI : Q.IsMaximal := hQmax
    exact orderCongruenceUnitNumber_prime_pow_split hD hp hk hPQ hfac hPn hQn hchi
  · obtain ⟨P, hPmax, hfac, hPn⟩ := hinert
    letI : P.IsMaximal := hPmax
    exact orderCongruenceUnitNumber_prime_pow_inert hD hp hk hfac hPn hchi
  · obtain ⟨P, hPmax, hfac, hPn⟩ := hram
    letI : P.IsMaximal := hPmax
    exact orderCongruenceUnitNumber_prime_pow_ramified hD hp hk hfac hPn hchi

/-- **`OrderCongruenceIndexPrimePower` from the local splitting law.** -/
theorem orderCongruenceIndexPrimePower_of_splittingData
    (h : ∀ (D₀ : ℤ) (hD : IsFundamentalDiscriminant D₀) (p : ℕ),
      p.Prime → PrimePowerSplittingData D₀ hD p) :
    OrderCongruenceIndexPrimePower := by
  intro D₀ hD p k hp hk
  letI : Fact (Irreducible (QuadPoly D₀)) :=
    ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
  exact orderCongruenceUnitNumber_prime_pow_of_splittingData hD hp hk (h D₀ hD p hp)

/-! ## 6. Global assembly -/

/-- **The global congruence index formula** from the local splitting law. -/
theorem orderCongruenceIndexFormula_of_splittingData
    (h : ∀ (D₀ : ℤ) (hD : IsFundamentalDiscriminant D₀) (p : ℕ),
      p.Prime → PrimePowerSplittingData D₀ hD p) :
    OrderCongruenceIndexFormula :=
  orderCongruenceIndexFormula_of_primePower (orderCongruenceIndexPrimePower_of_splittingData h)

/-- **The relative Picard index formula** from the local splitting law and the
structural exact-sequence input. -/
theorem orderRelativePicIndexFormula_of_splittingData_congruence
    (h : ∀ (D₀ : ℤ) (hD : IsFundamentalDiscriminant D₀) (p : ℕ),
      p.Prime → PrimePowerSplittingData D₀ hD p)
    (hrel : OrderRelativePicCongruenceFormula) :
    OrderRelativePicIndexFormula :=
  orderRelativePicIndexFormula_of_primePower_congruence
    (orderCongruenceIndexPrimePower_of_splittingData h) hrel

/-- **The order unit-index formula** from the local splitting law and the
structural exact-sequence input. -/
theorem orderUnitIndexFormula_of_splittingData
    (h : ∀ (D₀ : ℤ) (hD : IsFundamentalDiscriminant D₀) (p : ℕ),
      p.Prime → PrimePowerSplittingData D₀ hD p)
    (hrel : OrderRelativePicCongruenceFormula) :
    OrderUnitIndexFormula :=
  orderUnitIndexFormula_of_congruence
    (orderCongruenceIndexFormula_of_splittingData h) hrel

/-- **The order class-number relation** from the local splitting law, the
structural exact-sequence input, and surjectivity of the Picard restriction
map. -/
theorem orderPicConductorRelation_of_splittingData
    (hsurj : OrderPicRestrictionSurjective)
    (h : ∀ (D₀ : ℤ) (hD : IsFundamentalDiscriminant D₀) (p : ℕ),
      p.Prime → PrimePowerSplittingData D₀ hD p)
    (hrel : OrderRelativePicCongruenceFormula) :
    OrderPicConductorRelation :=
  orderPicConductorRelation_of_primePower_congruence hsurj
    (orderCongruenceIndexPrimePower_of_splittingData h) hrel

end

#print axioms card_quotient_prime_pow
#print axioms card_kernel_prime_pow
#print axioms card_units_quotient_prime_pow
#print axioms card_units_quotient_mul_coprime
#print axioms card_units_span_split
#print axioms card_units_span_inert
#print axioms card_units_span_ramified
#print axioms conductorIdeal_prime_pow
#print axioms card_units_zmod_prime_pow
#print axioms ratio_split
#print axioms ratio_inert
#print axioms ratio_ramified
#print axioms orderCongruenceUnitNumber_prime_pow_of_splittingData
#print axioms orderCongruenceIndexPrimePower_of_splittingData
#print axioms orderCongruenceIndexFormula_of_splittingData
#print axioms orderRelativePicIndexFormula_of_splittingData_congruence
#print axioms orderUnitIndexFormula_of_splittingData
#print axioms orderPicConductorRelation_of_splittingData

end Cogentic.RandomizedL27OrderIndexProof
