import Cogentic.RandomizedPaperEndpointWave57
import Cogentic.RandomizedL27OrderPic

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# Wave 58: the order Picard decomposition of the conductor residual

Wave 57 (`Cogentic.RandomizedPaperEndpointWave57`) still carried the L27
`conductorProduct` residual: the order-conductor Euler product, equivalently
`ConductorProductResidual` for the order class number and unit weight.

`Cogentic.RandomizedL27OrderPic` decomposes this arithmetic content into two
standard facts about the conductor order `O_f = ℤ + f·𝓞 K`:

* `OrderPicRestrictionSurjective`: the restriction map
  `Pic(O_f) → Pic(𝓞 K)` is surjective (extend ideal classes / choose a
  representative coprime to the conductor), and
* `OrderRelativePicIndexFormula`: the relative Picard group
  `Pic(𝓞 K / O_f)` has cardinality
  `f · ∏_{p|f}(1 - χ(p)/p) · w(O_f)/w(O_K)`
  (the standard order class-number index formula).  Its equivalent standard
  form is `OrderUnitIndexFormula`.

`orderPicConductorRelation_of_inputs` proves that these two inputs imply the
order class-number relation `OrderPicConductorRelation`, which in turn yields
the order-conductor Euler product, hence `ConductorProductResidual`.

This file replaces the Wave-57 `conductorProduct` residual by exactly these two
inputs.  The new class-number bundle `OrderPicTreeResiduals` keeps the class
number, the unit weight, the fundamental(s) identifications and Siegel's lower
bound; it derives

* `OrderPicConductorRelation` from the two inputs,
* the order-conductor Euler product, and
* the full `ConductorProductResidual` (geometric bound, class-number positivity
  and weight positivity),

so that it converts to the Wave-47 `OrderTreeResiduals`.

`Wave58L27Inputs` is the Wave-54 L27 block with the decomposed residual bundle,
and `PaperResidualFor58` is the Wave-57 record built on it.  We prove
`PaperResidualFor58 → FullyDischargedInputs` directly and derive the endpoint
`serialized_assembled_balancedEnvelopeInfimum_from_wave58Inputs`.

The residual list is the Wave-57 list with `conductorProduct` replaced by
`orderPicSurjective` and `orderRelativePicIndex`; `cheb` and the three L34 range
facts remain derived.

No `sorry`, `admit`, `axiom`, or `native_decide` is used, and no loss,
probability, count, class number or `L`-value is set to zero.
-/

noncomputable section

namespace Cogentic.RandomizedPaperEndpointWave58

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
open Cogentic.RandomizedL27ClassNumberTree
open Cogentic.RandomizedL27ConductorTree
open Cogentic.RandomizedL27Deuring
open Cogentic.RandomizedL27Fiber
open Cogentic.RandomizedL27GcdModel
open Cogentic.RandomizedL27Hasse
open Cogentic.RandomizedL27Hurwitz
open Cogentic.RandomizedL27HurwitzAssembly
open Cogentic.RandomizedL27HurwitzArithmetic
open Cogentic.RandomizedL27HurwitzDefined
open Cogentic.RandomizedL27KillData
open Cogentic.RandomizedL27KillLaw
open Cogentic.RandomizedL27KillBudgetFinish
open Cogentic.RandomizedL27OrderConductor
open Cogentic.RandomizedL27OrderPic
open Cogentic.RandomizedL27OrderResidue
open Cogentic.RandomizedL27OrderZeta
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
open Cogentic.RandomizedL34AbelianCheb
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
open Cogentic.RandomizedL34EffectiveChebotarev
open Cogentic.RandomizedL34Sides
open Cogentic.RandomizedL34Range
open Cogentic.RandomizedL34RangeArithmetic
open Cogentic.RandomizedL34RangeChosen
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
open Cogentic.RandomizedPaperEndpointWave46
open Cogentic.RandomizedPaperEndpointWave49
open Cogentic.RandomizedPaperEndpointWave55
open Cogentic.RandomizedPaperEndpointWave57
open Cogentic.RandomizedPaperLeafStatements
open Cogentic.RandomizedPreprocessing
open Cogentic.RandomizedSerializedDriver
open Cogentic.RandomizedUniversalSchedule
open Cogentic.RandomizedWave17Audit
open Cogentic.RandomizedL34NoZeroFree
open Cogentic.RandomizedL30DeadFields
open Cogentic.RandomizedL27HurwitzDead

universe u v

/-! ## 1. Positivity of the conductor factor -/

/-- **The real Kronecker character is bounded above by one.**  A quadratic
Dirichlet character takes only the values `0`, `1` and `-1`, so its real part is
at most one. -/
theorem kroneckerC_re_le_one (D₀ : ℤ) [Fact (Irreducible (QuadPoly D₀))] (n : ℕ) :
    (kroneckerC D₀ n).re ≤ 1 := by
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
  · have h0 : kroneckerC D₀ n = 0 := MulChar.map_nonunit _ hn
    rw [h0]; norm_num

/-- The total real Kronecker character is at most one. -/
theorem kroneckerRealChi_le_one (D₀ : ℤ) (p : ℕ) : kroneckerRealChi D₀ p ≤ 1 := by
  by_cases h : 0 < D₀
  · letI : Fact (Irreducible (QuadPoly D₀)) := ⟨irreducible_quadraticPoly h⟩
    rw [kroneckerRealChi_of_pos h]
    exact kroneckerC_re_le_one D₀ p
  · unfold kroneckerRealChi
    rw [dif_neg h]
    norm_num

/-- **The order conductor factor is positive.**  Each local factor
`1 - χ(p)/p` is at least `1 - 1/p > 0`. -/
theorem orderConductorFactor_pos {D₀ : ℤ} (hD : IsFundamentalDiscriminant D₀)
    {f : ℕ} (hf : 0 < f) : 0 < orderConductorFactor D₀ f := by
  have hgeo := conductorProductGeometric_of_chi kroneckerRealChi kroneckerRealChi_le_one
    D₀ f hD hf
  rw [conductorProductOf_kroneckerRealChi] at hgeo
  have hphi : 0 < (Nat.totient f : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr hf)
  have hfR : (0 : ℝ) < (f : ℝ) := by exact_mod_cast hf
  have hratio : 0 < (Nat.totient f : ℝ) / (f : ℝ) := div_pos hphi hfR
  exact lt_of_lt_of_le hratio hgeo

/-- **The order Picard number is positive** once the order class-number
relation holds: at `f = 1` it is the field class number, and the relation
identifies it with the positive class number times the conductor factor. -/
theorem orderPicNumber_pos_of_orderPicConductorRelation
    (hpic : OrderPicConductorRelation) {D₀ : ℤ} (hD : IsFundamentalDiscriminant D₀)
    {f : ℕ} (hf : 0 < f) :
    letI : Fact (Irreducible (QuadPoly D₀)) :=
      ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
    0 < orderPicNumber (ImaginaryQuadraticField D₀) f := by
  letI : Fact (Irreducible (QuadPoly D₀)) :=
    ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
  let K := ImaginaryQuadraticField D₀
  have hrel := hpic D₀ f hD hf
  have hclass1 : 0 < orderPicNumber K 1 := by
    rw [orderPicNumber_one_eq_classNumber]
    exact_mod_cast NumberField.classNumber_pos K
  have hw1 : 0 < orderUnitWeight K 1 := orderUnitWeight_pos K 1
  have hwf : 0 < orderUnitWeight K f := orderUnitWeight_pos K f
  have hfR : (0 : ℝ) < (f : ℝ) := by exact_mod_cast hf
  have hP : 0 < orderConductorFactor D₀ f := orderConductorFactor_pos hD hf
  have hposR : 0 < orderPicNumber K 1 * orderUnitWeight K f * (f : ℝ) *
      orderConductorFactor D₀ f :=
    mul_pos (mul_pos (mul_pos hclass1 hwf) hfR) hP
  rcases lt_or_ge 0 (orderPicNumber K f) with h | h
  · exact h
  · exfalso
    have hL : orderPicNumber K f * orderUnitWeight K 1 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h hw1.le
    linarith [hrel]


/-! ## 2. The decomposed class-number residual bundle -/

/-- **The Wave-58 class-number residual bundle.**

It is the Wave-57 residual bundle `OrderTreeResiduals` with the
`conductorProduct` residual replaced by the two order Picard inputs

* `pic_restriction_surjective : OrderPicRestrictionSurjective`, and
* `relative_pic_index : OrderRelativePicIndexFormula`.

The class number and unit weight are identified with the Picard cardinality and
the order unit weight at every order discriminant, and the quadratic `L`-value is
the tree value `treeL1` of the fundamental character.  Siegel's lower bound is
retained.  The conductor residual is *derived*, not assumed. -/
structure OrderPicTreeResiduals where
  /-- The order class number. -/
  classNumber : ℤ → ℝ
  /-- The unit weight. -/
  weight : ℤ → ℝ
  /-- At a fundamental discriminant the order class number is the field class
  number realized by the tree field. -/
  fundamental_classNumber : ∀ D : ℤ, IsFundamentalDiscriminant D →
    classNumber D = treeClassNumber D
  /-- At a fundamental discriminant the weight is the field torsion order. -/
  fundamental_weight : ∀ D : ℤ, IsFundamentalDiscriminant D →
    weight D = treeWeight D
  /-- At each order discriminant the class number is the Picard cardinality. -/
  classNumber_eq_orderPicNumber : ∀ (D₀ : ℤ) (f : ℕ)
      (hD : IsFundamentalDiscriminant D₀), 0 < f →
    letI : Fact (Irreducible (QuadPoly D₀)) :=
      ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
    classNumber (D₀ * (f : ℤ) ^ 2) = orderPicNumber (ImaginaryQuadraticField D₀) f
  /-- At each order discriminant the weight is the order unit weight. -/
  weight_eq_orderUnitWeight : ∀ (D₀ : ℤ) (f : ℕ)
      (hD : IsFundamentalDiscriminant D₀), 0 < f →
    letI : Fact (Irreducible (QuadPoly D₀)) :=
      ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
    weight (D₀ * (f : ℤ) ^ 2) = orderUnitWeight (ImaginaryQuadraticField D₀) f
  /-- **Order-Picard input 1**: the restriction `Pic(O_f) → Pic(𝓞 K)` is
  surjective. -/
  pic_restriction_surjective : OrderPicRestrictionSurjective
  /-- **Order-Picard input 2**: the relative Picard index formula. -/
  relative_pic_index : OrderRelativePicIndexFormula
  /-- The uniform Siegel lower bound for the quadratic `L`-value. -/
  siegel : SiegelLowerResidual treeL1

namespace OrderPicTreeResiduals

variable (R : OrderPicTreeResiduals)

/-- The quadratic `L`-value of the bundle: the tree value of the fundamental
Kronecker character. -/
noncomputable def L1 (_R : OrderPicTreeResiduals) : ℤ → ℝ := treeL1

/-- At a fundamental discriminant the `L`-value is the tree value, by
definition. -/
theorem fundamental_L1 (D : ℤ) (_hD : IsFundamentalDiscriminant D) :
    R.L1 D = treeL1 D := rfl

/-- The effective weight, with the conductor product absorbed. -/
noncomputable def effectiveWeight (R : OrderPicTreeResiduals) : ℤ → ℝ :=
  effectiveWeightOf R.classNumber R.weight treeL1

/-- **The order class-number relation**, derived from the two order Picard
inputs. -/
theorem orderPicConductorRelation (R : OrderPicTreeResiduals) :
    OrderPicConductorRelation :=
  orderPicConductorRelation_of_inputs R.pic_restriction_surjective
    R.relative_pic_index

/-- **The order-conductor Euler product**, derived from the class-number
identifications and the order Picard relation. -/
theorem eulerProduct (R : OrderPicTreeResiduals) :
    OrderConductorEulerProduct R.classNumber R.weight treeL1 kroneckerRealChi :=
  orderConductorEulerProduct_of_orderPicConductorRelation
    R.classNumber_eq_orderPicNumber R.weight_eq_orderUnitWeight
    R.orderPicConductorRelation

/-- **The unit weight is positive**, from `orderUnitWeight_pos`. -/
theorem weightPositive (R : OrderPicTreeResiduals) :
    OrderWeightPositive R.weight := by
  intro D₀ g hD hg
  letI : Fact (Irreducible (QuadPoly D₀)) :=
    ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
  rw [R.weight_eq_orderUnitWeight D₀ g hD hg]
  exact orderUnitWeight_pos (ImaginaryQuadraticField D₀) g

/-- **The order class number is positive**, from the order Picard relation and
the positivity of the conductor factor. -/
theorem classPositive (R : OrderPicTreeResiduals) :
    OrderClassNumberPositive R.classNumber := by
  intro D hD
  let D₀ := coverCore D hD
  let g := coverConductor D hD
  have hdf : D = D₀ * (g : ℤ) ^ 2 := cover_decomp D hD
  have hD0 : IsFundamentalDiscriminant D₀ := coverCore_fundamental D hD
  have hg : 0 < g := coverConductor_pos D hD
  rw [hdf, R.classNumber_eq_orderPicNumber D₀ g hD0 hg]
  exact orderPicNumber_pos_of_orderPicConductorRelation
    R.orderPicConductorRelation hD0 hg

/-- **The conductor residual is derived**: the geometric conductor bound,
together with class-number and weight positivity. -/
theorem conductorResidual (R : OrderPicTreeResiduals) :
    ConductorProductResidual R.classNumber R.weight treeL1 := by
  refine conductorProductResidual_of_eulerProduct_and_siegel
    (classNumber := R.classNumber) (weight := R.weight) (L1 := treeL1)
    (chi := kroneckerRealChi) ?_ R.eulerProduct kroneckerRealChi_le_one
    R.siegel R.weightPositive R.classPositive
  intro D hD
  rw [R.fundamental_classNumber D hD, R.fundamental_weight D hD]
  exact treeFundamentalClassNumberFormula hD

/-- **Convert to the Wave-47 residual bundle**, filling the conductor residual
with the derived one. -/
noncomputable def toOrderTreeResiduals (R : OrderPicTreeResiduals) :
    OrderTreeResiduals where
  classNumber := R.classNumber
  weight := R.weight
  L1 := treeL1
  fundamental_classNumber := R.fundamental_classNumber
  fundamental_weight := R.fundamental_weight
  fundamental_L1 := fun _ _ => rfl
  conductor := R.conductorResidual
  siegel := R.siegel

/-- The converted bundle has the derived effective weight. -/
theorem toOrderTreeResiduals_effectiveWeight (R : OrderPicTreeResiduals) :
    R.toOrderTreeResiduals.effectiveWeight = R.effectiveWeight := rfl

/-- The converted bundle has the same class number. -/
theorem toOrderTreeResiduals_classNumber (R : OrderPicTreeResiduals) :
    R.toOrderTreeResiduals.classNumber = R.classNumber := rfl

/-- Convert to `HurwitzDefinedResiduals`. -/
noncomputable def toHurwitzDefinedResiduals (R : OrderPicTreeResiduals) :
    HurwitzDefinedResiduals :=
  R.toOrderTreeResiduals.toHurwitzDefinedResiduals

@[simp]
theorem toHurwitzDefinedResiduals_classNumber (R : OrderPicTreeResiduals) :
    R.toHurwitzDefinedResiduals.classNumber = R.classNumber := rfl

@[simp]
theorem toHurwitzDefinedResiduals_effectiveWeight (R : OrderPicTreeResiduals) :
    R.toHurwitzDefinedResiduals.effectiveWeight = R.effectiveWeight := rfl

/-- **The equivalent unit-index form.**  Since `OrderRelativePicIndexFormula`
and `OrderUnitIndexFormula` are equivalent, a bundle stated with the standard
unit-index formula derives the same conductor residual. -/
noncomputable def ofUnitIndexFormula
    (classNumber weight : ℤ → ℝ)
    (fundamental_classNumber : ∀ D : ℤ, IsFundamentalDiscriminant D →
      classNumber D = treeClassNumber D)
    (fundamental_weight : ∀ D : ℤ, IsFundamentalDiscriminant D →
      weight D = treeWeight D)
    (classNumber_eq_orderPicNumber : ∀ (D₀ : ℤ) (f : ℕ)
        (hD : IsFundamentalDiscriminant D₀), 0 < f →
      letI : Fact (Irreducible (QuadPoly D₀)) :=
        ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
      classNumber (D₀ * (f : ℤ) ^ 2) =
        orderPicNumber (ImaginaryQuadraticField D₀) f)
    (weight_eq_orderUnitWeight : ∀ (D₀ : ℤ) (f : ℕ)
        (hD : IsFundamentalDiscriminant D₀), 0 < f →
      letI : Fact (Irreducible (QuadPoly D₀)) :=
        ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
      weight (D₀ * (f : ℤ) ^ 2) = orderUnitWeight (ImaginaryQuadraticField D₀) f)
    (pic_restriction_surjective : OrderPicRestrictionSurjective)
    (unit_index : OrderUnitIndexFormula)
    (siegel : SiegelLowerResidual treeL1) : OrderPicTreeResiduals where
  classNumber := classNumber
  weight := weight
  fundamental_classNumber := fundamental_classNumber
  fundamental_weight := fundamental_weight
  classNumber_eq_orderPicNumber := classNumber_eq_orderPicNumber
  weight_eq_orderUnitWeight := weight_eq_orderUnitWeight
  pic_restriction_surjective := pic_restriction_surjective
  relative_pic_index := relativePicIndexFormula_of_unitIndexFormula unit_index
  siegel := siegel

end OrderPicTreeResiduals

/-! ## 3. The Wave-58 L27 block -/

/-- **The Wave-58 L27 block.**  It is the Wave-54 block with the class-number
residual bundle `OrderTreeResiduals` replaced by `OrderPicTreeResiduals`, in
which the `conductorProduct` residual is replaced by the two order Picard
inputs.  All other fields are unchanged. -/
structure Wave58L27Inputs (J : L27_1SupportInputs) where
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
  /-- The decomposed class-number residuals. -/
  residuals : OrderPicTreeResiduals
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
  /-- The explicit curve-count and cofactor budget parameters. -/
  budget : L27BudgetSupportInputs J

namespace Wave58L27Inputs

variable {J : L27_1SupportInputs}

/-- **Fill the Wave-54 block**: the decomposed residual bundle converts to the
Wave-47 bundle by deriving the conductor residual. -/
noncomputable def toWave54L27Inputs (W : Wave58L27Inputs J) :
    Wave54L27Inputs J where
  gcdFailCount := W.gcdFailCount
  noFac := W.noFac
  noFac_eq := W.noFac_eq
  bad_le_noFac := W.bad_le_noFac
  fullKill := W.fullKill
  cutoff := W.cutoff
  residuals := W.residuals.toOrderTreeResiduals
  θ := W.θ
  θ_pos := W.θ_pos
  kappa_le := W.kappa_le
  central_trace := W.central_trace
  p_prime := W.p_prime
  waterhouse_model := W.waterhouse_model
  orderCount_dominates_raw := W.orderCount_dominates_raw
  budget := W.budget

/-- The inserted residual bundle has the chosen order class number. -/
theorem toWave54L27Inputs_residuals_classNumber (W : Wave58L27Inputs J) :
    W.toWave54L27Inputs.residuals.classNumber = W.residuals.classNumber := rfl

/-- **The literal `RatedLeaf` of the Wave-58 block.** -/
noncomputable def toRatedLeaf (W : Wave58L27Inputs J) : RatedLeaf :=
  W.toWave54L27Inputs.toRatedLeaf

/-- **The loss is unchanged**: it is literally the parent ECM deficit `J.loss`. -/
theorem toRatedLeaf_loss (W : Wave58L27Inputs J) (n : ℕ) :
    W.toRatedLeaf.loss n = J.loss n := rfl

/-- A genuine (nonzero) loss wherever the per-curve failure is nonzero. -/
theorem toRatedLeaf_loss_pos (W : Wave58L27Inputs J) {n : ℕ}
    (h : 0 < J.splitFail n) : 0 < W.toRatedLeaf.loss n :=
  W.toWave54L27Inputs.toRatedLeaf_loss_pos h

end Wave58L27Inputs

/-! ## 4. The Wave-58 ledger and combined record -/

/-- **The Wave-58 ledger.**  It is the Wave-57 ledger with the L27 slot supplied
by the decomposed block `Wave58L27Inputs`. -/
noncomputable def wave58Slots (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_core : Wave58L27Inputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) : C5LossSlots :=
  fullyDischargedSlots (paperCertificate line) l19.toL19FullCertificate
    (wave14L20_2Leaf l20_2) l20_4.toSubexpLeaf
    (wave14L21_2Leaf l21.toL21_2LeafData)
    l27_core.toRatedLeaf l30.toSubexpLeaf (l34.ratedLeaf line)
    (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget)
    (wave14P1Leaf p1)

/-- **The Wave-58 ledger, term by term.**  The L27 slot is the literal ECM
deficit `J.loss`. -/
theorem wave58Slots_total_eq (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_core : Wave58L27Inputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) (n : ℕ) :
    (wave58Slots line l19 l20_2 l20_4 l21 l27_data l27_core l30 l34 p1).total n =
      (paperCertificate line).toInputs.loss n +
        (l19.toL19FullCertificate).toL19Inputs.poisson.loss n +
        (l19.toL19FullCertificate).toL19Inputs.zeroMode.loss n +
        (l19.toL19FullCertificate).toL19Inputs.thin.loss n +
        (wave14L20_2Leaf l20_2).loss n + l20_4.toSubexpLeaf.loss n +
        (wave14L21_2Leaf l21.toL21_2LeafData).loss n +
        l27_core.toRatedLeaf.loss n +
        l30.toSubexpLeaf.loss n + (l34.ratedLeaf line).loss n +
        (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget).loss n +
        (wave14P1Leaf p1).loss n := by
  simpa only [wave58Slots] using
    fullyDischargedSlots_total_eq (paperCertificate line)
      l19.toL19FullCertificate (wave14L20_2Leaf l20_2) l20_4.toSubexpLeaf
      (wave14L21_2Leaf l21.toL21_2LeafData) l27_core.toRatedLeaf
      l30.toSubexpLeaf (l34.ratedLeaf line)
      (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget)
      (wave14P1Leaf p1) n

/-- **The Wave-58 L27 slot is literally the parent ECM deficit `J.loss`.** -/
theorem wave58Slots_l27_loss_eq {J : L27_1SupportInputs}
    (l27_core : Wave58L27Inputs J) (n : ℕ) :
    l27_core.toRatedLeaf.loss n = J.loss n := rfl

/-- **The Wave-58 combined residual record.**

It is the Wave-57 record with the L27 block `l27_core : Wave54L27Inputs` replaced
by `Wave58L27Inputs`, in which the class-number residual is decomposed into the
two order Picard inputs.  The L34 block is still the Wave-57 block (no `cheb`,
no range data), and all other honest data are unchanged. -/
structure PaperResidualFor58 (line : DirichletLZerosOnLine)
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
  /-- The L21.2 analytic input. -/
  l21 : Wave27L21Inputs
  /-- The parent L27.1 ECM data without Hasse. -/
  l27_data : L27_1SupportInputs
  /-- **L27 with the conductor residual decomposed into order Picard data.** -/
  l27_core : Wave58L27Inputs l27_data
  /-- **L30 with only the H.3 failure data.** -/
  l30 : Wave52L30Inputs
  /-- **L34 specialised to the conductor-3 case, with `cheb` derived.** -/
  l34 : Wave57L34Inputs line K ι N χ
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
  /-- Adapter: the concrete C5 loss is dominated by the Wave-58 ledger. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave58Slots line l19 l20_2 l20_4 l21 l27_data l27_core
        l30 l34 p1).total n

namespace PaperResidualFor58

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **`PaperResidualFor58 → FullyDischargedInputs` directly.**  The L27 leaf is
the Wave-58 leaf (loss `J.loss`), the L30 leaf is the H.3 failure leaf, and the
L34 leaf is the Wave-57 leaf whose loss is the actual probe miss.  No vacuous
parent record is used. -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor58 line K ι N χ E D) : FullyDischargedInputs E D where
  l18_4 := paperCertificate line
  l19 := I.l19.toL19FullCertificate
  l20_2 := wave14L20_2Leaf I.l20_2
  l20_4 := I.l20_4.toSubexpLeaf
  l21_2 := wave14L21_2Leaf I.l21.toL21_2LeafData
  l27_1 := I.l27_core.toRatedLeaf
  l30 := I.l30.toSubexpLeaf
  l34 := I.l34.ratedLeaf line
  l4_l25_l36 := wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget
  p1 := wave14P1Leaf I.p1
  c1 := I.c1
  c2 := I.c2
  c3 := I.c3
  c4 := I.c4
  concrete := I.concrete
  concrete_eq := I.concrete_eq
  c5 := I.c5Data.toC5
  loss_le := by
    intro n hN
    simpa only [wave58Slots] using I.loss_le n hN

/-- The direct transport keeps the Wave-58 L27 leaf. -/
theorem toFullyDischargedInputs_l27
    (I : PaperResidualFor58 line K ι N χ E D) :
    I.toFullyDischargedInputs.l27_1 = I.l27_core.toRatedLeaf := rfl

/-- The direct transport keeps the Wave-57 L34 leaf. -/
theorem toFullyDischargedInputs_l34
    (I : PaperResidualFor58 line K ι N χ E D) :
    I.toFullyDischargedInputs.l34 = I.l34.ratedLeaf line := rfl

/-- **The L27 loss of the record is exactly the parent ECM deficit.** -/
theorem l27_loss_eq (I : PaperResidualFor58 line K ι N χ E D) (n : ℕ) :
    I.l27_core.toRatedLeaf.loss n = I.l27_data.loss n := rfl

/-- **The L34 loss of the record is exactly the actual probe miss.** -/
theorem l34_loss_eq (I : PaperResidualFor58 line K ι N χ E D) (n : ℕ) :
    (I.l34.ratedLeaf line).loss n = I.l34.actualMiss n :=
  I.l34.ratedLeaf_loss_eq line n

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor58 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

/-- The derived `OrderTreeResiduals` of the record. -/
def l27_residuals (I : PaperResidualFor58 line K ι N χ E D) :
    OrderTreeResiduals :=
  I.l27_core.residuals.toOrderTreeResiduals

/-- **The conductor residual is derived from the order Picard inputs.** -/
theorem l27_residuals_conductor
    (I : PaperResidualFor58 line K ι N χ E D) :
    ConductorProductResidual I.l27_core.residuals.classNumber
      I.l27_core.residuals.weight treeL1 :=
  I.l27_core.residuals.conductorResidual

/-- **The order class-number relation is derived.** -/
theorem l27_orderPicConductorRelation
    (I : PaperResidualFor58 line K ι N χ E D) :
    OrderPicConductorRelation :=
  I.l27_core.residuals.orderPicConductorRelation

/-- **The order-conductor Euler product is derived.** -/
theorem l27_eulerProduct (I : PaperResidualFor58 line K ι N χ E D) :
    OrderConductorEulerProduct I.l27_core.residuals.classNumber
      I.l27_core.residuals.weight treeL1 kroneckerRealChi :=
  I.l27_core.residuals.eulerProduct

/-- The two order Picard inputs of the record. -/
theorem l27_pic_inputs (I : PaperResidualFor58 line K ι N χ E D) :
    OrderPicRestrictionSurjective ∧ OrderRelativePicIndexFormula :=
  ⟨I.l27_core.residuals.pic_restriction_surjective,
    I.l27_core.residuals.relative_pic_index⟩

/-- Siegel's lower bound. -/
def l27_residuals_siegel (I : PaperResidualFor58 line K ι N χ E D) :
    SiegelLowerResidual treeL1 :=
  I.l27_core.residuals.siegel

/-- **The derived L34 `cheb` of the record.** -/
theorem l34_cheb (I : PaperResidualFor58 line K ι N χ E D) :
    ChebotarevResidualInput (wave57ErrorConstant line) I.l34.cZ
      (cutoff (chosenT I.l34.discLog)) I.l34.degree I.l34.count
      I.l34.liX I.l34.liBeta0 :=
  I.l34.cheb

/-- **The derived range data at the concrete constants.** -/
theorem l34_range_residual (I : PaperResidualFor58 line K ι N χ E D) :
    (∀ n, 0 < I.l34.degree n) ∧
      (∀ n, I.l34.degree n ≤ I.l34.discLog n) ∧
      (∀ n, Real.exp 1 ≤ I.l34.discLog n) :=
  I.l34.range_facts

end PaperResidualFor58

/-! ## 5. The Wave-58 endpoint -/

/-- **Wave-58 paper endpoint.**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`
and every balanced-schedule epoch family `E` carrying a `PaperResidualFor58`
record, the kernel driver outputs a permutation of `n.primeFactorsList` with
expected serialized bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

The L27 conductor residual is decomposed into the two order Picard inputs, and
the L34 `cheb` and range data are derived for the concrete conductor-3 case. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave58Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor58 line K ι N χ (E s) D) →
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
    serialized_assembled_balancedEnvelopeInfimum_from_fullyDischargedInputs line
  refine ⟨k, sound, ?_⟩
  intro K instK instNF ι instF instDec N instN χ E hI
  exact hmain E fun s D hvalid => (hI s D hvalid).toFullyDischargedInputs

/-! ## 6. Residual accounting -/

/-- **The field names of `OrderPicTreeResiduals`.**  There is no
`conductorProduct` field: the conductor residual is derived from the two order
Picard inputs. -/
def orderPicTreeResidualFieldNames : List String :=
  ["classNumber", "weight", "fundamental_classNumber", "fundamental_weight",
   "classNumber_eq_orderPicNumber", "weight_eq_orderUnitWeight",
   "pic_restriction_surjective", "relative_pic_index", "siegel"]

theorem orderPicTreeResidualFieldNames_length :
    orderPicTreeResidualFieldNames.length = 9 := rfl

/-- **`conductorProduct` is not a field of the Wave-58 bundle.** -/
theorem orderPicTree_no_conductorProduct :
    orderPicTreeResidualFieldNames.contains "conductorProduct" = false := by
  decide

/-- The two order Picard inputs are the only class-number residual names. -/
theorem orderPicTree_pic_fields :
    orderPicTreeResidualFieldNames.contains "pic_restriction_surjective" = true ∧
      orderPicTreeResidualFieldNames.contains "relative_pic_index" = true :=
  ⟨by decide, by decide⟩

/-- The class number and unit weight are still carried (they are the arithmetic
functions, not extra inputs). -/
theorem orderPicTree_class_fields :
    orderPicTreeResidualFieldNames.contains "classNumber" = true ∧
      orderPicTreeResidualFieldNames.contains "weight" = true :=
  ⟨by decide, by decide⟩

/-- **The exact Wave-58 residual list.**  It is the Wave-57 list with
`conductorProduct` replaced by `orderPicSurjective` and
`orderRelativePicIndex`.  `cheb` and the three L34 range facts are still absent
(they are derived for the concrete conductor-3 case). -/
def wave58RemainingFieldNames : List String :=
  ["zetaRH", "localCount",
   "orderPicSurjective", "orderRelativePicIndex", "siegelLower", "θ", "θ_pos",
   "kappa_le", "central_trace", "p_prime", "waterhouse_model",
   "orderCount_dominates_raw",
   "hasseSupport",
   "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
   "budgetArithmetic",
   "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"]

theorem wave58RemainingFieldNames_exact :
    wave58RemainingFieldNames =
      ["zetaRH", "localCount",
       "orderPicSurjective", "orderRelativePicIndex", "siegelLower", "θ", "θ_pos",
       "kappa_le", "central_trace", "p_prime", "waterhouse_model",
       "orderCount_dominates_raw",
       "hasseSupport",
       "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
       "budgetArithmetic",
       "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"] := rfl

theorem wave58RemainingFieldNames_length :
    wave58RemainingFieldNames.length = 29 := by
  rw [wave58RemainingFieldNames_exact]
  decide

/-- **The Wave-58 list is exactly the Wave-57 list with `conductorProduct`
replaced by the two order Picard inputs.** -/
theorem wave58RemainingFieldNames_eq_wave57_replace :
    wave58RemainingFieldNames =
      wave57RemainingFieldNames.flatMap
        (fun s => if s = "conductorProduct" then
          ["orderPicSurjective", "orderRelativePicIndex"] else [s]) := by
  rw [wave57RemainingFieldNames_exact]
  decide

/-- **`conductorProduct` is gone from the Wave-58 residual list.** -/
theorem wave58_no_conductorProduct_residual :
    wave58RemainingFieldNames.contains "conductorProduct" = false := by
  rw [wave58RemainingFieldNames_exact]
  decide

/-- **The two order Picard inputs are present.** -/
theorem wave58_pic_residuals_present :
    wave58RemainingFieldNames.contains "orderPicSurjective" = true ∧
      wave58RemainingFieldNames.contains "orderRelativePicIndex" = true :=
  ⟨by rw [wave58RemainingFieldNames_exact]; decide,
    by rw [wave58RemainingFieldNames_exact]; decide⟩

/-- **`cheb` is still gone.** -/
theorem wave58_no_cheb_residual :
    wave58RemainingFieldNames.contains "cheb" = false := by
  rw [wave58RemainingFieldNames_exact]
  decide

/-- **The three range facts are still gone.** -/
theorem wave58_no_range_residual :
    wave58RemainingFieldNames.contains "degree_pos" = false ∧
      wave58RemainingFieldNames.contains "degree_le_discLog" = false ∧
      wave58RemainingFieldNames.contains "discLog_ge_exp_one" = false :=
  ⟨by rw [wave58RemainingFieldNames_exact]; decide,
    by rw [wave58RemainingFieldNames_exact]; decide,
    by rw [wave58RemainingFieldNames_exact]; decide⟩

/-- **Every Wave-57 residual other than `conductorProduct` survives.** -/
theorem wave58_contains_wave57_except_conductor :
    (wave57RemainingFieldNames.filter
        (fun s => decide (s ≠ "conductorProduct"))).all
      (fun s => wave58RemainingFieldNames.contains s) = true := by
  rw [wave57RemainingFieldNames_exact]
  decide

/-- **The genuine residuals survive.** -/
theorem wave58_honest_residuals :
    wave58RemainingFieldNames.contains "zetaRH" = true ∧
      wave58RemainingFieldNames.contains "orderPicSurjective" = true ∧
      wave58RemainingFieldNames.contains "orderRelativePicIndex" = true ∧
      wave58RemainingFieldNames.contains "siegelLower" = true ∧
      wave58RemainingFieldNames.contains "hasseSupport" = true ∧
      wave58RemainingFieldNames.contains "l19" = true ∧
      wave58RemainingFieldNames.contains "l20_2" = true ∧
      wave58RemainingFieldNames.contains "l20_4" = true ∧
      wave58RemainingFieldNames.contains "c1" = true ∧
      wave58RemainingFieldNames.contains "c2" = true ∧
      wave58RemainingFieldNames.contains "c3" = true ∧
      wave58RemainingFieldNames.contains "c4" = true ∧
      wave58RemainingFieldNames.contains "concrete" = true ∧
      wave58RemainingFieldNames.contains "p1" = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **The field names of `PaperResidualFor58` itself.** -/
def wave58FieldNames : List String :=
  ["l19", "l20_2", "l20_4", "l21", "l27_data", "l27_core",
   "l30", "l34", "p1", "c1", "c2", "c3", "c4", "concrete", "concrete_eq",
   "c5Data", "loss_le"]

theorem wave58FieldNames_length : wave58FieldNames.length = 17 := rfl

end Cogentic.RandomizedPaperEndpointWave58

/-! ## Axiom audit -/

#print axioms Cogentic.RandomizedPaperEndpointWave58.kroneckerRealChi_le_one
#print axioms Cogentic.RandomizedPaperEndpointWave58.orderConductorFactor_pos
#print axioms Cogentic.RandomizedPaperEndpointWave58.orderPicNumber_pos_of_orderPicConductorRelation
#print axioms Cogentic.RandomizedPaperEndpointWave58.OrderPicTreeResiduals.orderPicConductorRelation
#print axioms Cogentic.RandomizedPaperEndpointWave58.OrderPicTreeResiduals.eulerProduct
#print axioms Cogentic.RandomizedPaperEndpointWave58.OrderPicTreeResiduals.classPositive
#print axioms Cogentic.RandomizedPaperEndpointWave58.OrderPicTreeResiduals.conductorResidual
#print axioms Cogentic.RandomizedPaperEndpointWave58.OrderPicTreeResiduals.toOrderTreeResiduals
#print axioms Cogentic.RandomizedPaperEndpointWave58.OrderPicTreeResiduals.ofUnitIndexFormula
#print axioms Cogentic.RandomizedPaperEndpointWave58.Wave58L27Inputs.toWave54L27Inputs
#print axioms Cogentic.RandomizedPaperEndpointWave58.PaperResidualFor58.toFullyDischargedInputs
#print axioms Cogentic.RandomizedPaperEndpointWave58.PaperResidualFor58.l27_residuals_conductor
#print axioms Cogentic.RandomizedPaperEndpointWave58.PaperResidualFor58.l27_orderPicConductorRelation
#print axioms Cogentic.RandomizedPaperEndpointWave58.serialized_assembled_balancedEnvelopeInfimum_from_wave58Inputs
#print axioms Cogentic.RandomizedPaperEndpointWave58.wave58RemainingFieldNames_exact
#print axioms Cogentic.RandomizedPaperEndpointWave58.wave58RemainingFieldNames_length
#print axioms Cogentic.RandomizedPaperEndpointWave58.wave58RemainingFieldNames_eq_wave57_replace
#print axioms Cogentic.RandomizedPaperEndpointWave58.wave58_no_conductorProduct_residual
