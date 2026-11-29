import Cogentic.RandomizedL27HurwitzArithmetic
import Cogentic.RandomizedPaperEndpointWave45
import Cogentic.RandomizedL27MaximalOrder

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

/-!
# L27: the Hurwitz class number defined as the standard divisor sum

`Cogentic.RandomizedL27ClassNumberFormula` isolated the Hurwitz order
decomposition

`H(D₀ f²) = Σ_{g | f} 2 h(D₀ g²) / w(D₀ g²)`

as an input `HurwitzOrderDecomposition`, and
`Cogentic.RandomizedL27HurwitzArithmetic` showed that everything else on the
order-conductor side is arithmetic.  This file closes the definitional gap: if
`H` is *defined* by the right-hand side, then

* `HurwitzOrderDecomposition` holds by construction, and
* `NonMaximalOrderConductorFormula` reduces to the arithmetic identity for the
  chosen `classNumber`/`weight` once the conductor product is defined as the
  ratio of the two sides.

## What is definitional

For a fundamental discriminant `D₀` and a conductor `f`, the Hurwitz class
number is the weighted sum of the order class numbers.  Taking that as the
definition requires choosing, for every Frobenius discriminant `D`, its
fundamental part `D₀` and conductor `f` with `D = D₀ f²`.  The
order/conductor cover `orderConductorCover` supplies such a choice
(`fundamentalCover`), and the arithmetic lemma `fundamental_mul_sq_unique`
shows that the choice is unique.  Consequently the divisor sum is independent
of the presentation: this is `hurwitzOrderDecomposition_defined`.

The conductor product is *defined* from the class number and the weight by

`conductorProductFromClassNumber D₀ f =
   (h(D₀ f²)/w(D₀ f²)) / (√(D₀ f²) · L(1, χ_D) / (2π))`,

which makes `NonMaximalOrderConductorFormula` a division identity
(`nonMaximalOrderConductorFormula_defined`).  What remains of the conductor is
the geometric bound `φ(f)/f ≤ conductorProduct D₀ f`.

## What remains

After these definitions the class-number side of L27 has exactly three
residuals:

1. `FundamentalOrderRealization classNumber weight L1` — Mathlib's residue
   formula together with the identification `res = L(1, χ_D)` at the maximal
   order, and the standard invariants of `ℚ(√-D)`;
2. `ConductorProductResidual` — the geometric conductor bound and the
   positivity of the order class numbers and weights;
3. `SiegelLowerResidual` — the uniform positive lower bound on `L(1, χ_D)`.

`L27HurwitzAssemblyInputs` is rebuilt from these (`toHurwitzAssembly`), and a
Wave-45 L27 variant is defined and transported to the Wave-45 endpoint.

No `sorry`, `admit`, `axiom`, `native_decide`, or zero count is used.
-/

namespace Cogentic.RandomizedL27HurwitzDefined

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
open Cogentic.RandomizedL27ClassNumberFormula
open Cogentic.RandomizedL27HurwitzArithmetic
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

universe u v

noncomputable section

/-! ## 1. Uniqueness of the fundamental discriminant presentation -/

/-- **The squarefree part is unique.**  If `a s² = b t²` with `a` and `b`
squarefree and `s,t > 0`, then `a = b`. -/
theorem sq_mul_squarefree_unique {a b s t : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hs : 0 < s) (ht : 0 < t) (h : a * s ^ 2 = b * t ^ 2) : a = b := by
  apply Nat.eq_of_factorization_eq ha.ne_zero hb.ne_zero
  intro p
  have hfac := congrArg (fun n : ℕ => n.factorization p) h
  rw [show s ^ 2 = s * s by ring, show t ^ 2 = t * t by ring,
      Nat.factorization_mul ha.ne_zero (mul_ne_zero hs.ne' hs.ne'),
      Nat.factorization_mul hb.ne_zero (mul_ne_zero ht.ne' ht.ne'),
      Nat.factorization_mul hs.ne_zero hs.ne',
      Nat.factorization_mul ht.ne_zero ht.ne'] at hfac
  simp only [Finsupp.coe_add, Pi.add_apply] at hfac
  have ha1 := ha.natFactorization_le_one p
  have hb1 := hb.natFactorization_le_one p
  omega

/-- **A fundamental discriminant is its squarefree part times `1²` or `2²`.**
In the `3 (mod 4)` case the squarefree part is `D` itself; in the `0 (mod 4)`
case it is `D/4` and the square is `2²`. -/
theorem fundamental_sq_mul {D : ℤ} (h : IsFundamentalDiscriminant D) :
    ∃ q s : ℕ, Squarefree q ∧ D.natAbs = q * s ^ 2 ∧
      ((s = 1 ∧ q % 4 = 3) ∨ (s = 2 ∧ (q % 4 = 1 ∨ q % 4 = 2))) := by
  obtain ⟨hpos, hcases⟩ := h
  have hDcast : (D.natAbs : ℤ) = D := Int.natAbs_of_nonneg hpos.le
  rcases hcases with ⟨hmod, hsf⟩ | ⟨hmod, hsf, hmod4⟩
  · refine ⟨D.natAbs, 1, ?_, ?_, Or.inl ⟨rfl, ?_⟩⟩
    · exact Int.squarefree_natAbs.mpr hsf
    · simp
    · have hc : (((D.natAbs % 4 : ℕ)) : ℤ) = 3 := by
        rw [Int.natCast_mod, hDcast]
        norm_num
        exact hmod
      exact_mod_cast hc
  · refine ⟨D.natAbs / 4, 2, ?_, ?_, Or.inr ⟨rfl, ?_⟩⟩
    · have hq : (((D.natAbs / 4 : ℕ)) : ℤ) = D / 4 := by
        rw [Int.natCast_div, hDcast]
        norm_num
      rw [← Int.squarefree_natCast, hq]
      exact hsf
    · have hmod0 : D.natAbs % 4 = 0 := by
        have hc : (((D.natAbs % 4 : ℕ)) : ℤ) = 0 := by
          rw [Int.natCast_mod, hDcast]
          norm_num
          rw [Int.dvd_iff_emod_eq_zero]
          exact hmod
        exact_mod_cast hc
      have hdvd : 4 ∣ D.natAbs := Nat.dvd_of_mod_eq_zero hmod0
      obtain ⟨k, hk⟩ := hdvd
      rw [hk]
      have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [h4, Nat.mul_div_cancel_left k (by norm_num : 0 < 2 ^ 2)]
      ring
    · have hc : ((((D.natAbs / 4) % 4 : ℕ)) : ℤ) = ((D / 4) % 4) := by
        rw [Int.natCast_mod]
        congr 1
        rw [Int.natCast_div, hDcast]
        norm_num
      have hc' : ((((D.natAbs / 4) % 4 : ℕ)) : ℤ) = 1 ∨
          (((D.natAbs / 4) % 4 : ℕ) : ℤ) = 2 := by
        rcases hmod4 with h1 | h2
        · left; rw [hc, h1]
        · right; rw [hc, h2]
      rcases hc' with h1 | h2
      · left; exact_mod_cast h1
      · right; exact_mod_cast h2

/-- **The fundamental discriminant presentation is unique.**  If `D₀ f² = D₁ g²`
with `D₀,D₁` fundamental and `f,g > 0`, then `D₀ = D₁` and `f = g`. -/
theorem fundamental_mul_sq_unique {D₀ D₁ : ℤ} {f g : ℕ}
    (h0 : IsFundamentalDiscriminant D₀) (h1 : IsFundamentalDiscriminant D₁)
    (hf : 0 < f) (hg : 0 < g)
    (h : D₀ * (f : ℤ) ^ 2 = D₁ * (g : ℤ) ^ 2) :
    D₀ = D₁ ∧ f = g := by
  obtain ⟨q₀, s₀, hq₀, hd₀, hs₀⟩ := fundamental_sq_mul h0
  obtain ⟨q₁, s₁, hq₁, hd₁, hs₁⟩ := fundamental_sq_mul h1
  have hq₀pos : 0 < q₀ := Nat.pos_of_ne_zero (Squarefree.ne_zero hq₀)
  have hq₁pos : 0 < q₁ := Nat.pos_of_ne_zero (Squarefree.ne_zero hq₁)
  have hnat : D₀.natAbs * f ^ 2 = D₁.natAbs * g ^ 2 := by
    have hc := congrArg Int.natAbs h
    simpa [Int.natAbs_mul, Int.natAbs_pow] using hc
  rw [hd₀, hd₁] at hnat
  have hs0pos : 0 < s₀ := by
    rcases hs₀ with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
  have hs1pos : 0 < s₁ := by
    rcases hs₁ with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
  have hqeq : q₀ = q₁ := by
    refine sq_mul_squarefree_unique (a := q₀) (b := q₁) (s := s₀ * f)
      (t := s₁ * g) hq₀ hq₁ (Nat.mul_pos hs0pos hf) (Nat.mul_pos hs1pos hg) ?_
    calc
      q₀ * (s₀ * f) ^ 2 = q₀ * s₀ ^ 2 * f ^ 2 := by ring
      _ = q₁ * s₁ ^ 2 * g ^ 2 := hnat
      _ = q₁ * (s₁ * g) ^ 2 := by ring
  have hsf : s₀ * f = s₁ * g := by
    have h' : q₀ * (s₀ * f) ^ 2 = q₀ * (s₁ * g) ^ 2 := by
      calc
        q₀ * (s₀ * f) ^ 2 = q₀ * s₀ ^ 2 * f ^ 2 := by ring
        _ = q₁ * s₁ ^ 2 * g ^ 2 := hnat
        _ = q₀ * (s₁ * g) ^ 2 := by rw [hqeq]; ring
    have hsq : (s₀ * f) ^ 2 = (s₁ * g) ^ 2 :=
      Nat.mul_left_cancel hq₀pos h'
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq
  have hss : s₀ = s₁ := by
    rcases hs₀ with ⟨e0, hmod0⟩ | ⟨e0, hmod0⟩ <;>
      rcases hs₁ with ⟨e1, hmod1⟩ | ⟨e1, hmod1⟩
    · omega
    · exfalso
      rw [hqeq] at hmod0
      omega
    · exfalso
      rw [hqeq] at hmod0
      omega
    · omega
  have hfg : f = g := by
    rw [hss] at hsf
    exact Nat.mul_left_cancel hs1pos hsf
  refine ⟨?_, hfg⟩
  have hcast : (D₀.natAbs : ℤ) = (D₁.natAbs : ℤ) := by
    rw [hd₀, hd₁, hqeq, hss]
  rw [← Int.natAbs_of_nonneg (isFundamentalDiscriminant_pos h0).le,
      ← Int.natAbs_of_nonneg (isFundamentalDiscriminant_pos h1).le]
  exact_mod_cast hcast

/-! ## 2. The canonical cover and the definitional Hurwitz class number -/

/-- A Frobenius discriminant scaled by a positive square is again Frobenius. -/
theorem isFrobeniusDiscriminant_mul_sq {D₀ : ℤ} (hD : IsFrobeniusDiscriminant D₀)
    {f : ℕ} (hf : 0 < f) : IsFrobeniusDiscriminant (D₀ * (f : ℤ) ^ 2) := by
  obtain ⟨p, hp, t, ht, rfl⟩ := hD
  refine ⟨p * f ^ 2, Nat.mul_pos hp (pow_pos hf 2), t * f, ?_, ?_⟩
  · unfold traceDisc
    push_cast
    have hfz : (0 : ℤ) < (f : ℤ) := by exact_mod_cast hf
    have hpos : (0 : ℤ) < (f : ℤ) ^ 2 * (4 * (p : ℤ) - t ^ 2) :=
      mul_pos (pow_pos hfz 2) ht
    convert hpos using 1 <;> ring
  · unfold traceDisc
    push_cast
    ring

/-- The fundamental part chosen by the order/conductor cover. -/
noncomputable def coverCore (D : ℤ) (hD : IsFrobeniusDiscriminant D) : ℤ :=
  Classical.choose (orderConductorCover D hD)

/-- The conductor chosen by the order/conductor cover. -/
noncomputable def coverConductor (D : ℤ) (hD : IsFrobeniusDiscriminant D) : ℕ :=
  Classical.choose (Classical.choose_spec (orderConductorCover D hD))

theorem coverConductor_spec (D : ℤ) (hD : IsFrobeniusDiscriminant D) :
    IsFundamentalDiscriminant (coverCore D hD) ∧ 0 < coverConductor D hD ∧
      D = coverCore D hD * (coverConductor D hD : ℤ) ^ 2 :=
  Classical.choose_spec (Classical.choose_spec (orderConductorCover D hD))

theorem coverCore_fundamental (D : ℤ) (hD : IsFrobeniusDiscriminant D) :
    IsFundamentalDiscriminant (coverCore D hD) :=
  (coverConductor_spec D hD).1

theorem coverConductor_pos (D : ℤ) (hD : IsFrobeniusDiscriminant D) :
    0 < coverConductor D hD :=
  (coverConductor_spec D hD).2.1

theorem cover_decomp (D : ℤ) (hD : IsFrobeniusDiscriminant D) :
    D = coverCore D hD * (coverConductor D hD : ℤ) ^ 2 :=
  (coverConductor_spec D hD).2.2

/-- **The Hurwitz class number defined by the standard divisor sum.** -/
noncomputable def hurwitzDefined (classNumber weight : ℤ → ℝ) (D : ℤ) : ℝ :=
  if hD : IsFrobeniusDiscriminant D then
    ∑ g ∈ (coverConductor D hD).divisors,
      2 * (classNumber (coverCore D hD * (g : ℤ) ^ 2) /
        weight (coverCore D hD * (g : ℤ) ^ 2))
  else 0

theorem hurwitzDefined_eq (classNumber weight : ℤ → ℝ) {D : ℤ}
    (hD : IsFrobeniusDiscriminant D) :
    hurwitzDefined classNumber weight D =
      ∑ g ∈ (coverConductor D hD).divisors,
        2 * (classNumber (coverCore D hD * (g : ℤ) ^ 2) /
          weight (coverCore D hD * (g : ℤ) ^ 2)) := by
  unfold hurwitzDefined
  exact dif_pos hD

/-- **`HurwitzOrderDecomposition` holds by construction.**  The definition of
`hurwitzDefined` is the divisor sum over the canonical cover; uniqueness of the
fundamental presentation (`fundamental_mul_sq_unique`) identifies the canonical
cover of `D₀ f²` with `(D₀,f)`, so the decomposition is definitional. -/
theorem hurwitzOrderDecomposition_defined (classNumber weight : ℤ → ℝ) :
    HurwitzOrderDecomposition (hurwitzDefined classNumber weight) classNumber weight := by
  intro D₀ f hD0 hf
  have hF : IsFrobeniusDiscriminant (D₀ * (f : ℤ) ^ 2) :=
    isFrobeniusDiscriminant_mul_sq (isFrobeniusDiscriminant_of_fundamental hD0) hf
  rw [hurwitzDefined_eq classNumber weight hF]
  obtain ⟨hcore, hcond_eq⟩ :=
    fundamental_mul_sq_unique (coverCore_fundamental _ hF) hD0
      (coverConductor_pos _ hF) hf
      (by rw [← cover_decomp _ hF])
  rw [hcore, hcond_eq]

/-! ## 3. The conductor product defined as the arithmetic identity -/

/-- **The conductor product of the chosen `classNumber`/`weight`.**  It is the
ratio of the weighted order class number to the conductor-free main term, so the
non-maximal order/conductor formula is a division identity. -/
noncomputable def conductorProductFromClassNumber
    (classNumber weight L1 : ℤ → ℝ) (D₀ : ℤ) (f : ℕ) : ℝ :=
  if f = 1 then 1
  else (classNumber (D₀ * (f : ℤ) ^ 2) / weight (D₀ * (f : ℤ) ^ 2)) /
    (Real.sqrt ((D₀ * (f : ℤ) ^ 2 : ℤ) : ℝ) * L1 (D₀ * (f : ℤ) ^ 2) /
      (2 * Real.pi))

@[simp]
theorem conductorProductFromClassNumber_one
    (classNumber weight L1 : ℤ → ℝ) (D₀ : ℤ) :
    conductorProductFromClassNumber classNumber weight L1 D₀ 1 = 1 := by
  unfold conductorProductFromClassNumber
  rfl

/-- **The non-maximal order/conductor formula is definitional** for the
conductor product defined as the ratio: away from the zero main term, the
formula is `base * (left / base) = left`. -/
theorem nonMaximalOrderConductorFormula_defined
    {classNumber weight L1 : ℤ → ℝ}
    (hL1 : ∀ D : ℤ, IsFrobeniusDiscriminant D → 0 < L1 D) :
    NonMaximalOrderConductorFormula classNumber weight L1
      (conductorProductFromClassNumber classNumber weight L1) := by
  intro D₀ f hD0 hf
  have hF : IsFrobeniusDiscriminant (D₀ * (f : ℤ) ^ 2) :=
    isFrobeniusDiscriminant_mul_sq (isFrobeniusDiscriminant_of_fundamental hD0)
      (by omega)
  have hDpos : (0 : ℝ) < ((D₀ * (f : ℤ) ^ 2 : ℤ) : ℝ) := by
    exact_mod_cast isFrobeniusDiscriminant_pos hF
  have hsqrt : 0 < Real.sqrt ((D₀ * (f : ℤ) ^ 2 : ℤ) : ℝ) :=
    Real.sqrt_pos.mpr hDpos
  have hbase : Real.sqrt ((D₀ * (f : ℤ) ^ 2 : ℤ) : ℝ) *
      L1 (D₀ * (f : ℤ) ^ 2) / (2 * Real.pi) ≠ 0 := by
    have := hL1 _ hF
    positivity
  unfold conductorProductFromClassNumber
  rw [if_neg (by omega : f ≠ 1)]
  exact (mul_div_cancel₀ _ hbase).symm

/-! ## 4. The residual bundles -/

/-- **The conductor-product residual.**  The geometric bound on the ratio
conductor product, together with the positivity of the order class number and
the weight.  These are the arithmetic properties of the non-maximal orders. -/
structure ConductorProductResidual (classNumber weight L1 : ℤ → ℝ) : Prop where
  /-- `φ(f)/f ≤ conductorProduct D₀ f`: the standard Euler-product comparison. -/
  geometric : ConductorProductGeometric
    (conductorProductFromClassNumber classNumber weight L1)
  /-- The order class number is positive on the order discriminants. -/
  class_pos : OrderClassNumberPositive classNumber
  /-- The unit weight is positive on the order discriminants. -/
  weight_pos : OrderWeightPositive weight

/-- **The Siegel lower-bound residual** in explicit form. -/
structure SiegelLowerResidual (L1 : ℤ → ℝ) where
  /-- The uniform lower bound. -/
  l : ℝ
  /-- Positivity of the bound. -/
  l_pos : 0 < l
  /-- The bound holds on every Frobenius discriminant. -/
  l_one_lower : ∀ D : ℤ, IsFrobeniusDiscriminant D → l ≤ L1 D

/-- **The complete class-number residual of L27.**  The classical arithmetic
data (`classNumber`, `weight`, `L1`) with exactly three residual fields:
the maximal-order realization, the conductor-product bound and the Siegel
lower bound. -/
structure HurwitzDefinedResiduals where
  /-- The order class number. -/
  classNumber : ℤ → ℝ
  /-- The unit weight. -/
  weight : ℤ → ℝ
  /-- The quadratic `L`-value. -/
  L1 : ℤ → ℝ
  /-- Mathlib's residue formula and the maximal-order invariants. -/
  fundamentalOrderRealization : FundamentalOrderRealization classNumber weight L1
  /-- The conductor product and its arithmetic properties. -/
  conductor : ConductorProductResidual classNumber weight L1
  /-- The Siegel lower bound. -/
  siegel : SiegelLowerResidual L1

namespace HurwitzDefinedResiduals

variable (R : HurwitzDefinedResiduals)

/-- The conductor product associated with the residual data. -/
noncomputable def conductorProduct : ℤ → ℕ → ℝ :=
  conductorProductFromClassNumber R.classNumber R.weight R.L1

/-- The fundamental-order class-number formula, from the realization. -/
theorem fundamentalFormula :
    ∀ D : ℤ, IsFundamentalDiscriminant D →
      R.classNumber D =
        (R.weight D / (2 * Real.pi)) * Real.sqrt (D : ℝ) * R.L1 D :=
  fundamentalDirichletClassNumberFormula R.fundamentalOrderRealization

/-- The `L`-value is positive on Frobenius discriminants. -/
theorem L1_pos : ∀ D : ℤ, IsFrobeniusDiscriminant D → 0 < R.L1 D := by
  intro D hD
  exact lt_of_lt_of_le R.siegel.l_pos (R.siegel.l_one_lower D hD)

/-- The conductor product is normalized at `f = 1` by construction. -/
theorem conductor_one : ConductorProductNormalized R.conductorProduct :=
  fun D₀ => conductorProductFromClassNumber_one R.classNumber R.weight R.L1 D₀

end HurwitzDefinedResiduals

/-! ## 5. The effective weight and the Dirichlet class-number input -/

/-- The weight multiplied by the conductor product.  This is the weight for
which the order class number satisfies the *unweighted* Dirichlet formula:
the conductor factor is absorbed into the weight. -/
noncomputable def effectiveWeightOf (classNumber weight L1 : ℤ → ℝ) (D : ℤ) : ℝ :=
  if hD : IsFrobeniusDiscriminant D then
    weight D * conductorProductFromClassNumber classNumber weight L1
      (coverCore D hD) (coverConductor D hD)
  else weight D

theorem effectiveWeightOf_eq (classNumber weight L1 : ℤ → ℝ) {D : ℤ}
    (hD : IsFrobeniusDiscriminant D) :
    effectiveWeightOf classNumber weight L1 D =
      weight D * conductorProductFromClassNumber classNumber weight L1
        (coverCore D hD) (coverConductor D hD) := by
  unfold effectiveWeightOf
  exact dif_pos hD

namespace HurwitzDefinedResiduals

variable (R : HurwitzDefinedResiduals)

/-- The effective weight of the residual data. -/
noncomputable def effectiveWeight : ℤ → ℝ :=
  effectiveWeightOf R.classNumber R.weight R.L1

theorem effectiveWeight_eq {D : ℤ} (hD : IsFrobeniusDiscriminant D) :
    R.effectiveWeight D =
      R.weight D * R.conductorProduct (coverCore D hD) (coverConductor D hD) :=
  effectiveWeightOf_eq R.classNumber R.weight R.L1 hD

/-- **The weighted order conductor formula** from the fundamental formula, the
definitional non-maximal identity, the weight positivity and the normalization
at `f = 1`. -/
theorem weightedFormula :
    WeightedOrderConductorFormula R.classNumber R.weight R.L1 R.conductorProduct :=
  weightedOrderConductorFormula_of_fundamental R.fundamentalFormula
    (nonMaximalOrderConductorFormula_defined R.L1_pos)
    R.conductor.weight_pos R.conductor_one

/-- **The unweighted Dirichlet formula for the effective weight.**  Dividing by
the effective weight removes the conductor factor, so the order class number
satisfies the conductor-free Dirichlet formula. -/
theorem dirichletFormula :
    DirichletClassNumberFormula R.classNumber R.L1 R.effectiveWeight := by
  intro D hD
  rw [R.effectiveWeight_eq hD]
  let D₀ := coverCore D hD
  let f := coverConductor D hD
  have hdf : D = D₀ * (f : ℤ) ^ 2 := cover_decomp D hD
  have hf : 0 < f := coverConductor_pos D hD
  have hD0 : IsFundamentalDiscriminant D₀ := coverCore_fundamental D hD
  have hwpos : 0 < R.weight D := by
    rw [hdf]
    exact R.conductor.weight_pos D₀ f hD0 hf
  have hw : R.weight D ≠ 0 := hwpos.ne'
  have hmain : R.classNumber D / R.weight D =
      Real.sqrt ((D₀ * (f : ℤ) ^ 2 : ℤ) : ℝ) * R.L1 (D₀ * (f : ℤ) ^ 2) /
          (2 * Real.pi) * R.conductorProduct D₀ f := by
    rw [hdf]
    exact R.weightedFormula D₀ f hD0 hf
  calc
    R.classNumber D = (R.classNumber D / R.weight D) * R.weight D :=
      (div_mul_cancel₀ _ hw).symm
    _ = (Real.sqrt ((D₀ * (f : ℤ) ^ 2 : ℤ) : ℝ) * R.L1 (D₀ * (f : ℤ) ^ 2) /
          (2 * Real.pi) * R.conductorProduct D₀ f) * R.weight D := by rw [hmain]
    _ = (R.weight D * R.conductorProduct D₀ f / (2 * Real.pi)) *
          Real.sqrt (D : ℝ) * R.L1 D := by
      rw [hdf]
      ring

/-- The effective weight is positive on Frobenius discriminants. -/
theorem effectiveWeight_pos : UnitWeightPositive R.effectiveWeight := by
  intro D hD
  rw [R.effectiveWeight_eq hD]
  have hD0 := coverCore_fundamental D hD
  have hf := coverConductor_pos D hD
  have hw : 0 < R.weight D := by
    rw [cover_decomp D hD]
    exact R.conductor.weight_pos _ _ hD0 hf
  have hP : 0 < R.conductorProduct (coverCore D hD) (coverConductor D hD) := by
    have hgeo : (Nat.totient (coverConductor D hD) : ℝ) /
        (coverConductor D hD : ℝ) ≤
        R.conductorProduct (coverCore D hD) (coverConductor D hD) :=
      R.conductor.geometric _ _ hD0 hf
    have hphi : 0 < (Nat.totient (coverConductor D hD) : ℝ) /
        (coverConductor D hD : ℝ) := by
      apply div_pos
      · exact_mod_cast Nat.totient_pos.mpr hf
      · exact_mod_cast hf
    exact lt_of_lt_of_le hphi hgeo
  exact mul_pos hw hP

/-- The effective weight is positive on the order discriminants. -/
theorem orderWeightPositive_effective : OrderWeightPositive R.effectiveWeight :=
  fun D₀ g hD0 hg => R.effectiveWeight_pos _ (isFrobeniusDiscriminant_mul_sq
    (isFrobeniusDiscriminant_of_fundamental hD0) hg)

/-- The order class number is nonnegative on the order discriminants. -/
theorem orderClassNumberNonneg : OrderClassNumberNonneg R.classNumber :=
  fun D₀ g hD0 hg => (R.conductor.class_pos (D₀ * (g : ℤ) ^ 2)
    (isFrobeniusDiscriminant_mul_sq (isFrobeniusDiscriminant_of_fundamental hD0) hg)).le

/-- **The Hurwitz class number dominates the weighted order class number.**
The `g = f` term of the definitional divisor sum is `2 h/w`, and all terms are
nonnegative. -/
theorem dominates :
    HurwitzDominatesWeightedClassNumber (hurwitzDefined R.classNumber R.effectiveWeight)
      R.classNumber R.effectiveWeight :=
  hurwitzDominates_of_orderDecomposition orderConductorCover
    (hurwitzOrderDecomposition_defined R.classNumber R.effectiveWeight)
    R.orderWeightPositive_effective R.orderClassNumberNonneg

/-- **The reconstructed Dirichlet class-number input.**  The Hurwitz class
number is the definitional divisor sum; the effective weight absorbs the
conductor factor; the class number is the chosen order class number. -/
noncomputable def classNumberInput :
    DirichletClassNumberInput (hurwitzDefined R.classNumber R.effectiveWeight) R.L1 where
  classNumber := R.classNumber
  weight := R.effectiveWeight
  formula := R.dirichletFormula
  weight_pos := R.effectiveWeight_pos
  classNumber_pos := R.conductor.class_pos
  hurwitz_dominates := R.dominates

/-- The Hurwitz lower bound carried by the reconstructed input. -/
theorem hurwitzFormulaLower :
    HurwitzClassNumberFormulaLower
      (hurwitzDefined R.classNumber R.effectiveWeight) R.L1
      classNumberFormulaConstant :=
  R.classNumberInput.hurwitzFormulaLower

/-- The reconstructed input has the canonical Hurwitz class number. -/
theorem classNumberInput_hurwitz :
    R.classNumberInput.classNumber = R.classNumber := rfl

/-- The reconstructed input has the effective weight. -/
theorem classNumberInput_weight :
    R.classNumberInput.weight = R.effectiveWeight := rfl

end HurwitzDefinedResiduals

/-! ## 6. Rebuilding `L27HurwitzAssemblyInputs` -/

/-- **Rebuild `L27HurwitzAssemblyInputs`.**  The class-number side is the
definitional construction; the curve/geometry fields are passed through.  The
remaining inputs are the three residual bundles of `HurwitzDefinedResiduals`
and the geometric data of the L27 curve model. -/
noncomputable def toHurwitzAssembly {I : L27_1Inputs}
    (R : HurwitzDefinedResiduals)
    (θ : ℝ) (hθ : 0 < θ)
    (hkappa : I.κ ≤ (classNumberFormulaConstant * R.siegel.l) * Real.sqrt θ)
    (hcentral : CentralTraceWindow I.p I.smooth θ)
    (p_prime : ∀ n, (I.p n).Prime)
    (hwater : ∀ n, WaterhouseWeightedModelCount (I.p n) (p_prime n)
      (hurwitzDefined R.classNumber R.effectiveWeight))
    (hdom : ∀ n j, rawCurveOrderCount I.p p_prime n j ≤ I.orderCount n j)
    (hfiber : JLineFiberInput I.p I.orderCount I.orderTop)
    (hp4 : ∀ n, 4 ≤ I.p n) : L27HurwitzAssemblyInputs I where
  hurwitz := hurwitzDefined R.classNumber R.effectiveWeight
  L1 := R.L1
  classInput := R.classNumberInput
  l := R.siegel.l
  l_pos := R.siegel.l_pos
  l_one_lower := R.siegel.l_one_lower
  θ := θ
  θ_pos := hθ
  kappa_le := hkappa
  central_trace := hcentral
  p_prime := p_prime
  waterhouse_model := hwater
  orderCount_dominates_raw := hdom
  fiber := hfiber
  p_ge_four := hp4

/-- The rebuilt assembly has the definitional Hurwitz class number. -/
theorem toHurwitzAssembly_hurwitz {I : L27_1Inputs} (R : HurwitzDefinedResiduals)
    (θ : ℝ) (hθ : 0 < θ)
    (hkappa : I.κ ≤ (classNumberFormulaConstant * R.siegel.l) * Real.sqrt θ)
    (hcentral : CentralTraceWindow I.p I.smooth θ)
    (p_prime : ∀ n, (I.p n).Prime)
    (hwater : ∀ n, WaterhouseWeightedModelCount (I.p n) (p_prime n)
      (hurwitzDefined R.classNumber R.effectiveWeight))
    (hdom : ∀ n j, rawCurveOrderCount I.p p_prime n j ≤ I.orderCount n j)
    (hfiber : JLineFiberInput I.p I.orderCount I.orderTop)
    (hp4 : ∀ n, 4 ≤ I.p n) :
    (toHurwitzAssembly R θ hθ hkappa hcentral p_prime hwater hdom hfiber hp4).hurwitz =
      hurwitzDefined R.classNumber R.effectiveWeight := rfl

/-- The rebuilt assembly has the reconstructed class-number input. -/
theorem toHurwitzAssembly_classInput {I : L27_1Inputs} (R : HurwitzDefinedResiduals)
    (θ : ℝ) (hθ : 0 < θ)
    (hkappa : I.κ ≤ (classNumberFormulaConstant * R.siegel.l) * Real.sqrt θ)
    (hcentral : CentralTraceWindow I.p I.smooth θ)
    (p_prime : ∀ n, (I.p n).Prime)
    (hwater : ∀ n, WaterhouseWeightedModelCount (I.p n) (p_prime n)
      (hurwitzDefined R.classNumber R.effectiveWeight))
    (hdom : ∀ n j, rawCurveOrderCount I.p p_prime n j ≤ I.orderCount n j)
    (hfiber : JLineFiberInput I.p I.orderCount I.orderTop)
    (hp4 : ∀ n, 4 ≤ I.p n) :
    (toHurwitzAssembly R θ hθ hkappa hcentral p_prime hwater hdom hfiber hp4).classInput =
      R.classNumberInput := rfl

/-! ## 7. A Wave-45 L27 variant with the definitional class number -/

/-- **The Wave-45 L27 block with the Hurwitz class number defined.**  Compared
with `Wave44L27Inputs`, the six class-number fields
`hurwitz, L1, classInput, l, l_pos, l_one_lower` are replaced by the residual
bundle `residuals`; the kill-law, curve and budget fields are unchanged. -/
structure Wave45L27DefinedInputs (J : L27_1SupportInputs) where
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
  /-- The three class-number residuals. -/
  residuals : HurwitzDefinedResiduals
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

namespace Wave45L27DefinedInputs

variable {J : L27_1SupportInputs}

/-- **Fill the Wave-44 block.**  The class-number fields are the definitional
Hurwitz class number, the reconstructed input and the Siegel bound. -/
noncomputable def toWave44L27Inputs (W : Wave45L27DefinedInputs J) :
    Wave44L27Inputs J where
  gcdFailCount := W.gcdFailCount
  noFac := W.noFac
  noFac_eq := W.noFac_eq
  bad_le_noFac := W.bad_le_noFac
  fullKill := W.fullKill
  cutoff := W.cutoff
  hurwitz := hurwitzDefined W.residuals.classNumber W.residuals.effectiveWeight
  L1 := W.residuals.L1
  classInput := W.residuals.classNumberInput
  l := W.residuals.siegel.l
  l_pos := W.residuals.siegel.l_pos
  l_one_lower := W.residuals.siegel.l_one_lower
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

/-- The filled Hurwitz class number is the definitional divisor sum. -/
theorem toWave44L27Inputs_hurwitz (W : Wave45L27DefinedInputs J) :
    W.toWave44L27Inputs.hurwitz =
      hurwitzDefined W.residuals.classNumber W.residuals.effectiveWeight := rfl

/-- The filled class-number input is the reconstructed one. -/
theorem toWave44L27Inputs_classInput (W : Wave45L27DefinedInputs J) :
    W.toWave44L27Inputs.classInput = W.residuals.classNumberInput := rfl

/-- The filled `L`-lower bound is the Siegel residual. -/
theorem toWave44L27Inputs_l (W : Wave45L27DefinedInputs J) :
    W.toWave44L27Inputs.l = W.residuals.siegel.l := rfl

/-- The filled Wave-43 block. -/
noncomputable def toWave43L27Inputs (W : Wave45L27DefinedInputs J) :
    Cogentic.RandomizedPaperEndpointWave43.Wave43L27Inputs J :=
  W.toWave44L27Inputs.toWave43L27Inputs

/-- The filled Wave-41 block. -/
noncomputable def toWave41L27Inputs (W : Wave45L27DefinedInputs J) :
    Cogentic.RandomizedPaperEndpointWave41.Wave41L27Inputs J :=
  W.toWave44L27Inputs.toWave41L27Inputs

/-- The Hurwitz lower bound carried by the variant. -/
theorem hurwitzFormulaLower (W : Wave45L27DefinedInputs J) :
    HurwitzClassNumberFormulaLower W.toWave44L27Inputs.hurwitz
      W.toWave44L27Inputs.L1 classNumberFormulaConstant :=
  W.toWave44L27Inputs.classInput.hurwitzFormulaLower

end Wave45L27DefinedInputs

/-- **The Wave-45 combined residual record with the definitional class-number
block.**  It is `PaperResidualFor45` with `l27_finish` given by the variant. -/
structure PaperResidualFor45Defined (line : DirichletLZerosOnLine)
    (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i))
    (E : ∀ n, 3 ≤ n → HardEpochData n) (D : ℝ) where
  l19 : Wave15L19Inputs
  l20_2 : SaddleConcentrationSource
  l20_4 : Wave14L20_4Source
  l21 : Wave27L21Inputs
  l27_data : L27_1SupportInputs
  l27_finish : Wave45L27DefinedInputs l27_data
  l30 : Wave31L30Inputs
  l34 : Wave39L34Inputs K ι N χ
  p1 : SubexpPrepassInput
  c1 : C1Inputs E
  c2 : C2Inputs E
  c3 : C3Inputs E
  c4 : C4Inputs E D
  concrete : ∀ n, 3 ≤ n → ConcreteEpochData n
  concrete_eq : ∀ n (hN : 3 ≤ n), E n hN = (concrete n hN).toHardEpochData
  c5Data : Wave15C5Data concrete
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave45Slots line l19 l20_2 l20_4 l21 l27_data
        l27_finish.toWave44L27Inputs l30 l34 p1).total n

namespace PaperResidualFor45Defined

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **Transport to the Wave-45 record.**  Only the L27 finish is reassembled;
the L34 block and all other data are kept verbatim. -/
noncomputable def toPaperResidualFor45
    (I : PaperResidualFor45Defined line K ι N χ E D) :
    PaperResidualFor45 line K ι N χ E D where
  l19 := I.l19
  l20_2 := I.l20_2
  l20_4 := I.l20_4
  l21 := I.l21
  l27_data := I.l27_data
  l27_finish := I.l27_finish.toWave44L27Inputs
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

/-- The L27 finish is the filled Wave-44 block. -/
theorem toPaperResidualFor45_l27_finish
    (I : PaperResidualFor45Defined line K ι N χ E D) :
    I.toPaperResidualFor45.l27_finish = I.l27_finish.toWave44L27Inputs := rfl

/-- The L34 block is preserved verbatim. -/
theorem toPaperResidualFor45_l34
    (I : PaperResidualFor45Defined line K ι N χ E D) :
    I.toPaperResidualFor45.l34 = I.l34 := rfl

/-- Transport to `FullyDischargedInputs`. -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor45Defined line K ι N χ E D) : FullyDischargedInputs E D :=
  I.toPaperResidualFor45.toFullyDischargedInputs

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor45Defined line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

end PaperResidualFor45Defined

/-- **Wave-45 endpoint with the definitional L27 block.** -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave45DefinedInputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor45Defined line K ι N χ (E s) D) →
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
    serialized_assembled_balancedEnvelopeInfimum_from_wave45Inputs line
  refine ⟨k, sound, ?_⟩
  intro K instK instNF ι instF instDec N instN χ E hI
  exact hmain K ι N χ E fun s D hvalid => (hI s D hvalid).toPaperResidualFor45

/-! ## 8. Residual accounting -/

/-- The field names of the variant, in declaration order. -/
def wave45DefinedL27FieldNames : List String :=
  ["gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
   "residuals", "θ", "θ_pos", "kappa_le", "central_trace", "p_prime",
   "waterhouse_model", "orderCount_dominates_raw", "fiber", "p_ge_four", "budget"]

theorem wave45DefinedL27FieldNames_length : wave45DefinedL27FieldNames.length = 17 := rfl

/-- **The exact residual list of the Wave-45 defined variant.**  Relative to
`wave45RemainingFieldNames`, the six class-number entries
`hurwitz, L1, classInput, l, l_pos, l_one_lower` are replaced by exactly
`fundamentalOrderRealization`, `conductorProduct` and `siegelLower`. -/
def wave45DefinedRemainingFieldNames : List String :=
  ["zetaRH", "localCount", "hbuchstab", "hparity",
   "fundamentalOrderRealization", "conductorProduct", "siegelLower", "θ", "θ_pos",
   "kappa_le", "central_trace", "p_prime", "waterhouse_model",
   "orderCount_dominates_raw", "fiber", "p_ge_four",
   "hasseSupport",
   "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
   "budgetArithmetic",
   "factorization", "cheb", "rangeArithmetic",
   "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"]

theorem wave45DefinedRemainingFieldNames_exact :
    wave45DefinedRemainingFieldNames =
      ["zetaRH", "localCount", "hbuchstab", "hparity",
       "fundamentalOrderRealization", "conductorProduct", "siegelLower", "θ", "θ_pos",
       "kappa_le", "central_trace", "p_prime", "waterhouse_model",
       "orderCount_dominates_raw", "fiber", "p_ge_four",
       "hasseSupport",
       "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
       "budgetArithmetic",
       "factorization", "cheb", "rangeArithmetic",
       "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"] := rfl

theorem wave45DefinedRemainingFieldNames_length :
    wave45DefinedRemainingFieldNames.length = 36 := rfl

/-- **Exactly the three class-number residuals.** -/
theorem wave45Defined_classNumber_residuals :
    wave45DefinedRemainingFieldNames.contains "fundamentalOrderRealization" = true ∧
      wave45DefinedRemainingFieldNames.contains "conductorProduct" = true ∧
      wave45DefinedRemainingFieldNames.contains "siegelLower" = true :=
  ⟨by decide, by decide, by decide⟩

/-- **`hurwitz` and `classInput` are no longer residual entries.** -/
theorem wave45Defined_no_defined_classNumber_entries :
    wave45DefinedRemainingFieldNames.all
        (fun s => decide (s ≠ "hurwitz" ∧ s ≠ "classInput" ∧ s ≠ "l" ∧
          s ≠ "l_pos" ∧ s ≠ "l_one_lower")) = true := by
  decide

/-- **The list is the Wave-45 list with the six class-number entries replaced by
the three residuals.** -/
theorem wave45DefinedRemainingFieldNames_eq_wave45 :
    wave45DefinedRemainingFieldNames =
      (wave45RemainingFieldNames.filter
        (fun s => decide (s ≠ "hurwitz" ∧ s ≠ "L1" ∧ s ≠ "classInput" ∧
          s ≠ "l" ∧ s ≠ "l_pos" ∧ s ≠ "l_one_lower"))).take 4 ++
      ["fundamentalOrderRealization", "conductorProduct", "siegelLower"] ++
      (wave45RemainingFieldNames.filter
        (fun s => decide (s ≠ "hurwitz" ∧ s ≠ "L1" ∧ s ≠ "classInput" ∧
          s ≠ "l" ∧ s ≠ "l_pos" ∧ s ≠ "l_one_lower"))).drop 4 := by
  decide

/-! ## Axiom audit -/

#print axioms sq_mul_squarefree_unique
#print axioms fundamental_sq_mul
#print axioms fundamental_mul_sq_unique
#print axioms isFrobeniusDiscriminant_mul_sq
#print axioms hurwitzOrderDecomposition_defined
#print axioms nonMaximalOrderConductorFormula_defined
#print axioms HurwitzDefinedResiduals.weightedFormula
#print axioms HurwitzDefinedResiduals.dirichletFormula
#print axioms HurwitzDefinedResiduals.effectiveWeight_pos
#print axioms HurwitzDefinedResiduals.dominates
#print axioms HurwitzDefinedResiduals.classNumberInput
#print axioms HurwitzDefinedResiduals.hurwitzFormulaLower
#print axioms toHurwitzAssembly
#print axioms Wave45L27DefinedInputs.toWave44L27Inputs
#print axioms Wave45L27DefinedInputs.hurwitzFormulaLower
#print axioms PaperResidualFor45Defined.toPaperResidualFor45
#print axioms PaperResidualFor45Defined.toFullyDischargedInputs
#print axioms serialized_assembled_balancedEnvelopeInfimum_from_wave45DefinedInputs
#print axioms wave45DefinedRemainingFieldNames_exact
#print axioms wave45Defined_classNumber_residuals
#print axioms wave45DefinedRemainingFieldNames_eq_wave45

end
end Cogentic.RandomizedL27HurwitzDefined
