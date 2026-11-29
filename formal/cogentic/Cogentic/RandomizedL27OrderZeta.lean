import Cogentic.RandomizedL27OrderConductor
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

/-!
# L27: the order zeta function as a restricted Euler product

This file continues `Cogentic.RandomizedL27OrderConductor`.  The latter isolated
the non-maximal-order class-number formula as `OrderConductorEulerProduct` and
reduced it to the existence of an order zeta function `z` with

* `OrderZetaEulerProduct`: `z(s) = ζ_K(s) ∏_{p|f} (1 - χ(p) p^{-s})` for
  `Re s > 1`, and
* `OrderZetaResidue`: `lim_{s→1} (s-1) z(s) = 2π h(D₀f²)/(w(D₀f²)√(D₀f²))`.

Here we construct such a `z` by its Euler product over rational primes.  The
local factor at `p ∤ f` is the two-factor Dedekind factor
`(1-p^{-s})^{-1}(1-χ(p)p^{-s})^{-1}`; at `p | f` it is the single order factor
`(1-p^{-s})^{-1}`.  This is the restricted Euler product of the order
`O_f = ℤ + f𝓞_K`: primes not dividing the conductor behave as in `𝓞_K`, while
at a prime dividing the conductor the proper (invertible) prime of `O_f` has
norm `p`; the additional primes of `O_f` lying over `p` are non-invertible and
do not contribute to the order zeta function.

We then prove, using the `tree` factorization `ζ_K = ζ_ℚ · L(χ)` and the
Euler products for `ζ_ℚ` and `L(χ)`, that this restricted product equals
`ζ_K(s) ∏_{p|f}(1 - χ(p)p^{-s})` for `Re s > 1`.  No analytic continuation is
used; the identity is the finite local cancellation at the primes of the
conductor.  This realizes the algebraic local-factor content of the
ideal/prime bijection between `O_f` and `𝓞_K` without formalizing the ideal
bijection itself.

What remains is exactly the analytic residue at `s = 1`: the value of the
order zeta's residue is the order class number.  We isolate this as
`OrderZetaResidueInput` and show that it is equivalent to the order-conductor
formula, then rebuild the class-number reduction.

No `sorry`, `admit`, `axiom`, or `native_decide` is used.
-/

namespace Cogentic.RandomizedL27OrderZeta

open NumberField
open scoped BigOperators Real
open Filter Topology

open Cogentic.RandomizedL27OrderConductor
open Cogentic.RandomizedL27ClassNumber
open Cogentic.RandomizedL27ClassNumberFormula
open Cogentic.RandomizedL27ClassNumberTree
open Cogentic.RandomizedL27ConductorTree

noncomputable section

/-! ## 1. The restricted Euler product -/

/-- The local Euler factor of the order `O_f = ℤ + f𝓞_K` at a rational prime
`p`.

* If `p | f`, the proper (invertible) prime of `O_f` above `p` has norm `p`,
  so the factor is `(1-p^{-s})^{-1}`; the non-invertible primes above `p` are
  not counted by the order zeta function.
* If `p ∤ f`, the local factor is the usual Dedekind factor
  `(1-p^{-s})^{-1}(1-χ(p)p^{-s})^{-1}`. -/
def orderLocalFactor (χ : ℕ → ℂ) (f : ℕ) (p : ℕ) (s : ℂ) : ℂ :=
  if p ∈ f.primeFactors then (1 - (p : ℂ) ^ (-s))⁻¹
  else (1 - (p : ℂ) ^ (-s))⁻¹ * (1 - χ p * (p : ℂ) ^ (-s))⁻¹

/-- The underlying natural number of a prime index.  We use this explicit
function instead of the subtype coercion to avoid reducibility friction between
`Nat.Primes` and its definition as a subtype. -/
def primeVal (p : Nat.Primes) : ℕ := p.1

/-- The primality proof of a prime index. -/
theorem primeProof (p : Nat.Primes) : Nat.Prime (primeVal p) := p.2

/-- **The order zeta function by its restricted Euler product.**  This is the
Euler product over the (invertible) primes of `O_f`, written over rational
primes: the local factors at the conductor primes are replaced by the single
order factor.  Defined for all `s`, but used for `Re s > 1`, where the product
converges. -/
def orderZetaEuler (χ : ℕ → ℂ) (f : ℕ) (s : ℂ) : ℂ :=
  ∏' p : Nat.Primes, orderLocalFactor χ f (primeVal p) s

/-- At `f = 1` the order is maximal, so the restricted product is the full
Dedekind product. -/
theorem orderZetaEuler_one (χ : ℕ → ℂ) (s : ℂ) :
    orderZetaEuler χ 1 s =
      ∏' p : Nat.Primes,
        ((1 - (primeVal p : ℂ) ^ (-s))⁻¹ * (1 - χ (primeVal p) * (primeVal p : ℂ) ^ (-s))⁻¹) := by
  unfold orderZetaEuler orderLocalFactor
  apply tprod_congr
  intro p
  simp

/-- A total choice of a `Nat.Primes` structure on a natural number: the identity
on primes, with an arbitrary fallback on non-primes. -/
def conductorPrimeOf (p : ℕ) : Nat.Primes :=
  if hp : p.Prime then (⟨p, hp⟩ : Nat.Primes) else ⟨2, Nat.prime_two⟩

theorem conductorPrimeOf_of_mem {f p : ℕ} (hp : p ∈ f.primeFactors) :
    conductorPrimeOf p = ⟨p, Nat.prime_of_mem_primeFactors hp⟩ := by
  unfold conductorPrimeOf
  rw [dif_pos (Nat.prime_of_mem_primeFactors hp)]

/-- The finite set of rational primes dividing `f`, as a `Finset` of primes. -/
def conductorPrimes (f : ℕ) : Finset Nat.Primes :=
  f.primeFactors.image conductorPrimeOf

theorem mem_conductorPrimes {f p : ℕ} (hp : p.Prime) :
    (⟨p, hp⟩ : Nat.Primes) ∈ conductorPrimes f ↔ p ∈ f.primeFactors := by
  unfold conductorPrimes
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q, hq, hqe⟩
    have hq' := Nat.prime_of_mem_primeFactors hq
    rw [conductorPrimeOf_of_mem hq] at hqe
    have hqp : q = p := congrArg (fun r : Nat.Primes => r.1) hqe
    simpa [hqp] using hq
  · intro h
    exact ⟨p, h, conductorPrimeOf_of_mem h⟩

/-- The finite product defining the conductor correction, over `Nat.Primes`. -/
theorem conductorPrimes_prod (χ : ℕ → ℂ) (f : ℕ) (s : ℂ) :
    (∏ p ∈ conductorPrimes f, (1 - χ (primeVal p) * (primeVal p : ℂ) ^ (-s))) =
      ∏ p ∈ f.primeFactors, (1 - χ p * (p : ℂ) ^ (-s)) := by
  unfold conductorPrimes
  rw [Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro p hp
    rw [conductorPrimeOf_of_mem hp]
    rfl
  · intro a ha b hb hab
    rw [conductorPrimeOf_of_mem ha, conductorPrimeOf_of_mem hb] at hab
    exact congrArg (fun q : Nat.Primes => q.1) hab

theorem mem_conductorPrimes_iff (f : ℕ) (p : Nat.Primes) :
    p ∈ conductorPrimes f ↔ primeVal p ∈ f.primeFactors :=
  mem_conductorPrimes (f := f) (p := primeVal p) (primeProof p)

/-! ## 2. The local factors and the Euler-product identity -/

/-- The local factor `1 - χ(p)p^{-s}` is nonzero for `Re s > 1`, because
`|χ(p)| ≤ 1` and `|p^{-s}| < 1`. -/
theorem one_sub_mul_cpow_ne_zero {χ : ℕ → ℂ}
    (hχ : ∀ p : ℕ, ‖χ p‖ ≤ 1) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re) :
    1 - χ p * (p : ℂ) ^ (-s) ≠ 0 := by
  intro hzero
  have heq : χ p * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.1 hzero).symm
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  have hcpow : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hp0]
    simp
  have hple : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [hcpow, Real.rpow_neg hp0.le]
    have hgt : 1 < (p : ℝ) ^ s.re := Real.one_lt_rpow hpR (by linarith)
    simpa using inv_lt_one_of_one_lt₀ hgt
  have hnorm : ‖χ p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    calc ‖χ p‖ * ‖(p : ℂ) ^ (-s)‖ ≤ 1 * ‖(p : ℂ) ^ (-s)‖ :=
          mul_le_mul_of_nonneg_right (hχ p) (norm_nonneg _)
      _ = ‖(p : ℂ) ^ (-s)‖ := one_mul _
      _ < 1 := hple
  rw [heq, norm_one] at hnorm
  exact lt_irrefl _ hnorm

/-- The finite conductor correction, as a `HasProd` over `Nat.Primes`. -/
theorem hasProd_conductorCorrection {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (f : ℕ) (s : ℂ) :
    HasProd (fun p : Nat.Primes =>
        if p ∈ conductorPrimes f then (1 - χ (primeVal p) * (primeVal p : ℂ) ^ (-s)) else 1)
      (∏ p ∈ conductorPrimes f, (1 - χ (primeVal p) * (primeVal p : ℂ) ^ (-s))) := by
  have h := Finset.hasProd (conductorPrimes f)
    (fun p : Nat.Primes => 1 - χ (primeVal p) * (primeVal p : ℂ) ^ (-s))
  rw [hasProd_subtype_iff_mulIndicator] at h
  refine HasProd.congr_fun h ?_
  intro p
  by_cases hp : p ∈ conductorPrimes f
  · rw [Set.mulIndicator_of_mem hp, if_pos hp]
  · rw [Set.mulIndicator_of_notMem hp, if_neg hp]

/-- **The Euler-product identity of the order zeta function.**  For a quadratic
field `K`, the restricted Euler product with the conductor local factors
replaced by `(1-p^{-s})⁻¹` equals
`ζ_K(s) ∏_{p|f}(1 - χ(p)p^{-s})` for `Re s > 1`, where `χ` is the Kronecker
character of `K`.

This is the local cancellation at the conductor: at `p | f` the order factor
`(1-p^{-s})⁻¹` differs from the Dedekind factor by exactly the removed factor
`1 - χ(p)p^{-s}`. -/
theorem orderZetaEuler_eq_dedekind
    {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    (f : ℕ) {s : ℂ} (hs : 1 < s.re) :
    orderZetaEuler
        (fun p => GroundTheory.Global.Quadratic.kronecker K p) f s =
      NumberField.dedekindZeta K s *
        ∏ p ∈ f.primeFactors,
          (1 - GroundTheory.Global.Quadratic.kronecker K p * (p : ℂ) ^ (-s)) := by
  let κ : DirichletCharacter ℂ (GroundTheory.Global.Quadratic.level K) :=
    GroundTheory.Global.Quadratic.kronecker K
  have hζ : HasProd (fun p : Nat.Primes =>
      (1 - (primeVal p : ℂ) ^ (-s))⁻¹ * (1 - κ (primeVal p) * (primeVal p : ℂ) ^ (-s))⁻¹)
      (riemannZeta s * DirichletCharacter.LFunction κ s) := by
    have hL : HasProd (fun p : Nat.Primes =>
        (1 - κ (primeVal p) * (primeVal p : ℂ) ^ (-s))⁻¹)
        (DirichletCharacter.LFunction κ s) := by
      rw [DirichletCharacter.LFunction_eq_LSeries κ hs]
      exact DirichletCharacter.LSeries_eulerProduct_hasProd κ hs
    exact (riemannZeta_eulerProduct_hasProd hs).mul hL
  have hd := hasProd_conductorCorrection κ f s
  have hmain := hζ.mul hd
  have hmain' : HasProd
      (fun p : Nat.Primes => orderLocalFactor (fun p => κ p) f (primeVal p) s)
      ((riemannZeta s * DirichletCharacter.LFunction κ s) *
        ∏ p ∈ conductorPrimes f, (1 - κ (primeVal p) * (primeVal p : ℂ) ^ (-s))) := by
    refine HasProd.congr_fun hmain ?_
    intro p
    by_cases hp : primeVal p ∈ f.primeFactors
    · have hpc : p ∈ conductorPrimes f := (mem_conductorPrimes_iff f p).2 hp
      have hne : 1 - κ (primeVal p) * (primeVal p : ℂ) ^ (-s) ≠ 0 :=
        one_sub_mul_cpow_ne_zero (fun q => DirichletCharacter.norm_le_one (χ := κ) q)
          (primeProof p) hs
      have hbc : (1 - κ (primeVal p) * (primeVal p : ℂ) ^ (-s))⁻¹ *
          (1 - κ (primeVal p) * (primeVal p : ℂ) ^ (-s)) = 1 := inv_mul_cancel₀ hne
      simp only [orderLocalFactor, hp, hpc, if_true]
      rw [mul_assoc, hbc, mul_one]
    · have hpc : p ∉ conductorPrimes f := fun h => hp ((mem_conductorPrimes_iff f p).1 h)
      simp only [orderLocalFactor, hp, hpc, if_false, mul_one]
  rw [orderZetaEuler, hmain'.tprod_eq,
    conductorPrimes_prod (χ := fun n => κ n) (f := f) (s := s),
    GroundTheory.Global.Quadratic.dedekindZeta_eq_mul K hs]

/-- **`OrderZetaEulerProduct` for the restricted Euler product.**  The only
arithmetic input is that the real function `chi` agrees with the complex
Kronecker character on the primes dividing the conductor; this is where the
quadratic character's values at `p | f` are used. -/
theorem orderZetaEulerProduct_kroneckerOf
    {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    (chi : ℕ → ℝ) (f : ℕ)
    (hchi : ∀ p ∈ f.primeFactors,
      ((chi p : ℝ) : ℂ) = GroundTheory.Global.Quadratic.kronecker K p) :
    OrderZetaEulerProduct K chi f
      (orderZetaEuler
        (fun p => GroundTheory.Global.Quadratic.kronecker K p) f) := by
  intro s hs
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  rw [orderZetaEuler_eq_dedekind (K := K) f hs']
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  rw [hchi p hp]

/-! ## 3. The concrete Kronecker character -/

/-- The complex Kronecker character of `ℚ(√-D₀)` at `p`. -/
abbrev kroneckerC (D₀ : ℤ) [Fact (Irreducible (QuadPoly D₀))] : ℕ → ℂ :=
  fun p => GroundTheory.Global.Quadratic.kronecker (ImaginaryQuadraticField D₀) p

/-- **The real-valuedness statement at `2`.**  This is now a theorem
(`kroneckerTwoReal`), kept as a named `Prop` because it isolates the only
arithmetic input used by the Euler-product construction. -/
def KroneckerTwoReal (D₀ : ℤ) [Fact (Irreducible (QuadPoly D₀))] : Prop :=
  ((kroneckerC D₀ 2).re : ℂ) = kroneckerC D₀ 2

/-- **The Kronecker character is quadratic.**  Its square is the trivial
character.  The proof evaluates both sides at a unit, approximates the unit by
an odd prime (Dirichlet), and uses `kronecker_apply_prime`.  This avoids any
special argument at `2`. -/
theorem kronecker_mul_self (K : Type) [Field K] [NumberField K]
    [Algebra.IsQuadraticExtension ℚ K] :
    GroundTheory.Global.Quadratic.kronecker K *
      GroundTheory.Global.Quadratic.kronecker K = 1 := by
  apply MulChar.ext
  intro a
  let N := GroundTheory.Global.Quadratic.level K
  obtain ⟨p, hpgt, hpp, hpa⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := N) a.isUnit (2 * N)
  letI : Fact p.Prime := ⟨hpp⟩
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hp2 : p ≠ 2 := by omega
  have hkr : GroundTheory.Global.Quadratic.kronecker K a =
      GroundTheory.Global.Quadratic.kronecker K p := by
    rw [← hpa]
  have hrepr : GroundTheory.Global.Quadratic.kronecker K p =
      (legendreSym p (NumberField.discr K) : ℂ) :=
    GroundTheory.Global.Quadratic.kronecker_apply_prime K p hp2
  have hne : GroundTheory.Global.Quadratic.kronecker K a ≠ 0 := by
    have hnorm := DirichletCharacter.unit_norm_eq_one
      (χ := GroundTheory.Global.Quadratic.kronecker K) a
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hpne : GroundTheory.Global.Quadratic.kronecker K p ≠ 0 := by
    rw [← hkr]
    exact hne
  have hpndvd : ¬ (p : ℤ) ∣ NumberField.discr K := by
    intro hdvd
    have hzero : (NumberField.discr K : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (NumberField.discr K) p).2 hdvd
    have hleg : legendreSym p (NumberField.discr K) = 0 :=
      (legendreSym.eq_zero_iff p _).2 hzero
    apply hpne
    rw [hrepr, hleg]
    norm_num
  have hDne : (NumberField.discr K : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd (NumberField.discr K) p]
    exact hpndvd
  have hsq : GroundTheory.Global.Quadratic.kronecker K a *
      GroundTheory.Global.Quadratic.kronecker K a = 1 := by
    rw [hkr, hrepr]
    rcases legendreSym.eq_one_or_neg_one (p := p) hDne with h1 | h1 <;>
      rw [h1] <;> norm_num
  rw [MulChar.mul_apply, MulChar.one_apply a.isUnit]
  exact hsq

/-- **The Kronecker character is real-valued at every natural number.**  A
quadratic Dirichlet character takes only the values `0`, `1`, `-1`. -/
theorem kroneckerC_re_eq (D₀ : ℤ) [Fact (Irreducible (QuadPoly D₀))] (n : ℕ) :
    ((kroneckerC D₀ n).re : ℂ) = kroneckerC D₀ n := by
  have hsq := kronecker_mul_self (ImaginaryQuadraticField D₀)
  by_cases hn : IsUnit (n : ZMod (GroundTheory.Global.Quadratic.level
      (ImaginaryQuadraticField D₀)))
  · have hv : (kroneckerC D₀ n) * (kroneckerC D₀ n) = 1 := by
      have h := congrArg (fun χ : DirichletCharacter ℂ
          (GroundTheory.Global.Quadratic.level (ImaginaryQuadraticField D₀)) =>
            χ (n : ZMod (GroundTheory.Global.Quadratic.level
              (ImaginaryQuadraticField D₀)))) hsq
      simpa [kroneckerC, MulChar.mul_apply, MulChar.one_apply hn] using h
    have hv' : kroneckerC D₀ n ^ 2 = 1 := by simpa [pow_two] using hv
    rcases sq_eq_one_iff.1 hv' with h1 | h1
    · rw [h1]; norm_num
    · rw [h1]; norm_num
  · have h0 : kroneckerC D₀ n = 0 := by
      exact MulChar.map_nonunit _ hn
    rw [h0]; norm_num

/-- The arithmetic input at `2` is hence automatic. -/
theorem kroneckerTwoReal (D₀ : ℤ) [Fact (Irreducible (QuadPoly D₀))] :
    KroneckerTwoReal D₀ :=
  kroneckerC_re_eq D₀ 2

/-- At an odd prime divisor of `f`, the Kronecker character is real. -/
theorem kroneckerC_re_eq_of_mem_primeFactors_odd
    {D₀ : ℤ} [Fact (Irreducible (QuadPoly D₀))] {f : ℕ} (h2 : ¬ 2 ∣ f)
    {p : ℕ} (hp : p ∈ f.primeFactors) :
    ((kroneckerC D₀ p).re : ℂ) = kroneckerC D₀ p := by
  have hp2 : p ≠ 2 := by
    intro h
    exact h2 (h ▸ Nat.dvd_of_mem_primeFactors hp)
  letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  unfold kroneckerC
  rw [GroundTheory.Global.Quadratic.kronecker_apply_prime
    (K := ImaginaryQuadraticField D₀) p hp2]
  simp

/-- At every prime divisor of `f`, the Kronecker character is real, assuming
the single value at `2` is real. -/
theorem kroneckerC_re_eq_of_mem_primeFactors
    {D₀ : ℤ} [Fact (Irreducible (QuadPoly D₀))] (h2real : KroneckerTwoReal D₀)
    {f : ℕ} {p : ℕ} (hp : p ∈ f.primeFactors) :
    ((kroneckerC D₀ p).re : ℂ) = kroneckerC D₀ p := by
  by_cases hp2 : p = 2
  · simpa [KroneckerTwoReal, kroneckerC, hp2] using h2real
  · letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    unfold kroneckerC
    rw [GroundTheory.Global.Quadratic.kronecker_apply_prime
      (K := ImaginaryQuadraticField D₀) p hp2]
    simp

/-- **The order Euler product for the concrete imaginary quadratic field.**
This is unconditional: real-valuedness of the Kronecker character is proved in
`kroneckerC_re_eq`. -/
theorem orderZetaEulerProduct_kronecker
    {D₀ : ℤ} (hD : IsFundamentalDiscriminant D₀)
    [Fact (Irreducible (QuadPoly D₀))] (f : ℕ) :
    OrderZetaEulerProduct (ImaginaryQuadraticField D₀)
      (fun p => (kroneckerC D₀ p).re) f
      (orderZetaEuler (kroneckerC D₀) f) :=
  orderZetaEulerProduct_kroneckerOf
    (K := ImaginaryQuadraticField D₀)
    (fun p => (kroneckerC D₀ p).re) f
    (fun p _ => kroneckerC_re_eq D₀ p)

/-- The canonical real-valued Kronecker character, extended by `0` at
non-positive discriminants so that it is a total function `ℤ → ℕ → ℝ`. -/
noncomputable def kroneckerRealChi (D₀ : ℤ) (p : ℕ) : ℝ :=
  if h : 0 < D₀ then
    letI : Fact (Irreducible (QuadPoly D₀)) := ⟨irreducible_quadraticPoly h⟩
    (kroneckerC D₀ p).re
  else 0

theorem kroneckerRealChi_of_pos {D₀ : ℤ} (h : 0 < D₀) (p : ℕ) :
    kroneckerRealChi D₀ p =
      letI : Fact (Irreducible (QuadPoly D₀)) := ⟨irreducible_quadraticPoly h⟩
      (kroneckerC D₀ p).re := by
  unfold kroneckerRealChi
  rw [dif_pos h]

/-- The same Euler product, with the canonical total real character
`kroneckerRealChi`. -/
theorem orderZetaEulerProduct_kroneckerRealChi
    {D₀ : ℤ} (hD : IsFundamentalDiscriminant D₀)
    [Fact (Irreducible (QuadPoly D₀))] (f : ℕ) :
    OrderZetaEulerProduct (ImaginaryQuadraticField D₀)
      (kroneckerRealChi D₀) f
      (orderZetaEuler (kroneckerC D₀) f) := by
  intro s hs
  have hDpos := isFundamentalDiscriminant_pos hD
  have h := orderZetaEulerProduct_kronecker hD f s hs
  rw [h]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  rw [kroneckerRealChi_of_pos hDpos]

/-- **The order Euler product for odd conductors.**  For odd `f` no input at
`2` is needed. -/
theorem orderZetaEulerProduct_kronecker_odd
    {D₀ : ℤ} (hD : IsFundamentalDiscriminant D₀)
    [Fact (Irreducible (QuadPoly D₀))] {f : ℕ} (h2 : ¬ 2 ∣ f) :
    OrderZetaEulerProduct (ImaginaryQuadraticField D₀)
      (fun p => (kroneckerC D₀ p).re) f
      (orderZetaEuler (kroneckerC D₀) f) :=
  orderZetaEulerProduct_kroneckerOf
    (K := ImaginaryQuadraticField D₀)
    (fun p => (kroneckerC D₀ p).re) f
    (fun p hp => kroneckerC_re_eq_of_mem_primeFactors_odd h2 hp)

/-! ## 4. The residue input and the class-number reduction -/

/-- **The exact remaining analytic input.**  For every order discriminant
`D₀ f²`, the restricted Euler product `orderZetaEuler` has the analytic
class-number residue at `s = 1`.  This is the only input not proved here; it is
the analytic continuation of the order zeta function through `Re s = 1`. -/
def OrderZetaResidueInput (classNumber weight : ℤ → ℝ) : Prop :=
  ∀ (D₀ : ℤ) (f : ℕ) (hD : IsFundamentalDiscriminant D₀), 0 < f →
    letI : Fact (Irreducible (QuadPoly D₀)) :=
      ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
    OrderZetaResidue (classNumber (D₀ * (f : ℤ) ^ 2))
      (weight (D₀ * (f : ℤ) ^ 2)) (D₀ * (f : ℤ) ^ 2)
      (orderZetaEuler (kroneckerC D₀) f)

/-- The character agreement needed to identify the abstract `chi` with the
concrete Kronecker character on the primes dividing the conductor. -/
def CompatibleChi (chi : ℤ → ℕ → ℝ) : Prop :=
  ∀ (D₀ : ℤ) (f : ℕ) (hD : IsFundamentalDiscriminant D₀) (hf : 0 < f)
    (p : ℕ), p ∈ f.primeFactors →
    letI : Fact (Irreducible (QuadPoly D₀)) :=
      ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
    ((chi D₀ p : ℝ) : ℂ) = kroneckerC D₀ p

theorem compatibleChi_kroneckerRealChi : CompatibleChi kroneckerRealChi := by
  intro D₀ f hD hf p hp
  letI : Fact (Irreducible (QuadPoly D₀)) :=
    ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
  rw [kroneckerRealChi_of_pos (isFundamentalDiscriminant_pos hD)]
  exact kroneckerC_re_eq D₀ p

/-- **Order-conductor formula from the residue input.**  The Euler-product
identity is proved, so the order-conductor formula follows from the single
residue assertion `OrderZetaResidueInput`. -/
theorem orderConductorEulerProduct_of_orderZetaResidueInput
    {classNumber weight L1 : ℤ → ℝ} {chi : ℤ → ℕ → ℝ}
    (hL : ∀ D : ℤ, IsFundamentalDiscriminant D → L1 D = treeL1 D)
    (hL1inv : L1OrderInvariant L1)
    (hweight : OrderWeightPositive weight)
    (hchi : CompatibleChi chi)
    (hres : OrderZetaResidueInput classNumber weight) :
    OrderConductorEulerProduct classNumber weight L1 chi := by
  apply orderConductorEulerProduct_of_orderZeta hL hL1inv hweight
  intro D₀ f hD hf
  letI : Fact (Irreducible (QuadPoly D₀)) :=
    ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
  refine ⟨orderZetaEuler (kroneckerC D₀) f, ?_, ?_⟩
  · exact orderZetaEulerProduct_kroneckerOf
      (K := ImaginaryQuadraticField D₀)
      (fun p => chi D₀ p) f (fun p hp => hchi D₀ f hD hf p hp)
  · exact hres D₀ f hD hf

/-- **The concrete order-conductor formula from the residue input.**  Here the
character is the canonical real Kronecker character, so there is no auxiliary
character hypothesis. -/
theorem orderConductorEulerProduct_kronecker_of_orderZetaResidueInput
    {classNumber weight L1 : ℤ → ℝ}
    (hL : ∀ D : ℤ, IsFundamentalDiscriminant D → L1 D = treeL1 D)
    (hL1inv : L1OrderInvariant L1)
    (hweight : OrderWeightPositive weight)
    (hres : OrderZetaResidueInput classNumber weight) :
    OrderConductorEulerProduct classNumber weight L1 kroneckerRealChi := by
  apply orderConductorEulerProduct_of_orderZeta hL hL1inv hweight
  intro D₀ f hD hf
  letI : Fact (Irreducible (QuadPoly D₀)) :=
    ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
  exact ⟨orderZetaEuler (kroneckerC D₀) f,
    orderZetaEulerProduct_kroneckerRealChi hD f, hres D₀ f hD hf⟩

/-- The restricted Euler product agrees, for `Re s > 1`, with the explicit
Euler-product function of `RandomizedL27OrderConductor`. -/
theorem orderZetaEuler_eventuallyEq_orderZetaFromEuler
    {D₀ : ℤ} [Fact (Irreducible (QuadPoly D₀))]
    {chi : ℕ → ℝ} (f : ℕ)
    (hchi : ∀ p ∈ f.primeFactors, ((chi p : ℝ) : ℂ) = kroneckerC D₀ p) :
    (fun s : ℝ => orderZetaEuler (kroneckerC D₀) f (s : ℂ)) =ᶠ[𝓝[>] 1]
      (fun s : ℝ => orderZetaFromEuler (ImaginaryQuadraticField D₀) chi f (s : ℂ)) := by
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  rw [orderZetaEuler_eq_dedekind (K := ImaginaryQuadraticField D₀) f hs']
  simp only [orderZetaFromEuler]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  rw [hchi p hp]

/-- **Converse: the residue input follows from the order-conductor formula.**
Thus `OrderZetaResidueInput` is not an additional assumption: together with the
Euler product it is exactly the non-maximal-order class-number formula. -/
theorem orderZetaResidueInput_of_orderConductorEulerProduct
    {classNumber weight L1 : ℤ → ℝ} {chi : ℤ → ℕ → ℝ}
    (hL : ∀ D : ℤ, IsFundamentalDiscriminant D → L1 D = treeL1 D)
    (hL1inv : L1OrderInvariant L1)
    (hweight : OrderWeightPositive weight)
    (hchi : CompatibleChi chi)
    (heuler : OrderConductorEulerProduct classNumber weight L1 chi) :
    OrderZetaResidueInput classNumber weight := by
  intro D₀ f hD hf
  letI : Fact (Irreducible (QuadPoly D₀)) :=
    ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
  have hfrom := (orderZetaResidue_of_eulerProduct hL hL1inv hweight heuler hD hf).2
  have heq := orderZetaEuler_eventuallyEq_orderZetaFromEuler (D₀ := D₀) f
    (fun p hp => hchi D₀ f hD hf p hp)
  unfold OrderZetaResidue at hfrom ⊢
  refine hfrom.congr' ?_
  filter_upwards [heq] with s hs
  rw [hs]

/-- **Exactness of the reduction.**  For the canonical Kronecker character,
the order-conductor formula is equivalent to the single residue input. -/
theorem orderConductorEulerProduct_iff_orderZetaResidueInput
    {classNumber weight L1 : ℤ → ℝ}
    (hL : ∀ D : ℤ, IsFundamentalDiscriminant D → L1 D = treeL1 D)
    (hL1inv : L1OrderInvariant L1)
    (hweight : OrderWeightPositive weight) :
    OrderConductorEulerProduct classNumber weight L1 kroneckerRealChi ↔
      OrderZetaResidueInput classNumber weight := by
  constructor
  · intro heuler
    exact orderZetaResidueInput_of_orderConductorEulerProduct hL hL1inv hweight
      compatibleChi_kroneckerRealChi heuler
  · intro hres
    exact orderConductorEulerProduct_kronecker_of_orderZetaResidueInput
      hL hL1inv hweight hres

end

#print axioms orderZetaEuler
#print axioms orderZetaEuler_eq_dedekind
#print axioms orderZetaEulerProduct_kronecker
#print axioms kronecker_mul_self
#print axioms kroneckerC_re_eq
#print axioms orderConductorEulerProduct_kronecker_of_orderZetaResidueInput
#print axioms orderZetaResidueInput_of_orderConductorEulerProduct
#print axioms compatibleChi_kroneckerRealChi
#print axioms orderConductorEulerProduct_iff_orderZetaResidueInput

end Cogentic.RandomizedL27OrderZeta
