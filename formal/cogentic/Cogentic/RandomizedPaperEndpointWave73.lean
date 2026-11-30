import Cogentic.RandomizedPaperEndpointWave58
import Cogentic.RandomizedL27OrderPicSurjProof

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# Wave 73: the positive-conductor order-Picard residual

Wave 58 (`Cogentic.RandomizedPaperEndpointWave58`) reduced the order-conductor
Euler product to two order-Picard inputs

* `OrderPicRestrictionSurjective`: the restriction map `Pic(O_f) → Pic(𝓞 K)` is
  surjective, and
* `OrderRelativePicIndexFormula`: the relative Picard index formula.

The first input in Wave 58 is quantified over *all* conductors `f : ℕ`,
including `f = 0`.  At `f = 0` the order is `O_0 = ℤ + 0·𝓞 K = ℤ`, and the
surjectivity of `Pic(ℤ) → Pic(𝓞 K)` forces the field Picard group to be trivial.
Equivalently, the `f = 0` instance of `RepresentativeCoprimeTo` implies
`Subsingleton (Pic (𝓞 K))`
(`Cogentic.RandomizedL27OrderPicSurjProof.pic_subsingleton_of_representativeCoprimeTo_zero`).
Hence for every number field with nontrivial Picard group the Wave-58
`orderPicSurjective` field is unsatisfiable, and the Wave-58 headline record is
vacuous for those fields.

The proof file isolates the honest statement
`OrderPicRestrictionSurjectiveOfPos`, quantified only over positive conductors,
and proves `orderPicConductorRelation_of_inputs_pos`: the order class-number
relation only ever applies the restriction map at a positive conductor, so the
positive-conductor form loses nothing.

This file redoes the Wave-58 construction with that correction:

* `OrderPicTreeResidualsPos` is `OrderPicTreeResiduals` with
  `pic_restriction_surjective` replaced by
  `pic_restriction_surjective_pos : OrderPicRestrictionSurjectiveOfPos`; the
  relative index formula, the class-number/weight identifications and Siegel's
  bound are unchanged.
* `orderPicConductorRelation` is derived via
  `orderPicConductorRelation_of_inputs_pos`, then the Euler product and the full
  conductor residual exactly as in Wave 58.
* `Wave73L27Inputs` and `PaperResidualFor73` are the Wave-58 block and record
  with the corrected residual bundle.
* `toFullyDischargedInputs` and
  `serialized_assembled_balancedEnvelopeInfimum_from_wave73Inputs` are proved
  directly.

The exact residual list is the Wave-58 list with `orderPicSurjective` replaced
by `orderPicSurjectivePos`, which only quantifies over `0 < f`.  We prove that
the old name is absent (`wave73_no_orderPicSurjective_zero`) and that the new
one is present and positive-conductor only.

No `sorry`, `admit`, `axiom`, or `native_decide` is used, and no loss,
probability, count, class number or `L`-value is set to zero.
-/

noncomputable section

namespace Cogentic.RandomizedPaperEndpointWave73

open Filter Real
open NumberField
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
open Cogentic.RandomizedL27OrderPicSurj
open Cogentic.RandomizedL27OrderPicSurjProof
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
open Cogentic.RandomizedPaperEndpointWave58
open Cogentic.RandomizedPaperLeafStatements
open Cogentic.RandomizedPreprocessing
open Cogentic.RandomizedSerializedDriver
open Cogentic.RandomizedUniversalSchedule
open Cogentic.RandomizedWave17Audit
open Cogentic.RandomizedL34NoZeroFree
open Cogentic.RandomizedL30DeadFields
open Cogentic.RandomizedL27HurwitzDead

universe u v

/-! The `O_f`-algebra structure is declared `local` in the two order-Picard
files; we register the same declarations locally so that `Pic.mapAlgebra` at
the conductor order elaborates here exactly as it does there. -/
attribute [local instance] Cogentic.RandomizedL27OrderPicSurj.conductorOrderAlgebra
attribute [local instance] Cogentic.RandomizedL27OrderPicSurj.conductorOrderFaithfulSMul

/-! ## 1. The corrected class-number residual bundle -/

/-- **The Wave-73 class-number residual bundle.**

It is the Wave-58 `OrderPicTreeResiduals` with the uniformly quantified
`pic_restriction_surjective : OrderPicRestrictionSurjective` replaced by the
positive-conductor statement
`pic_restriction_surjective_pos : OrderPicRestrictionSurjectiveOfPos`.

The remaining fields are unchanged: the relative Picard index formula, the
identifications of the class number and unit weight with the order Picard
cardinality and the order unit weight, the fundamental-discriminant
identifications, and Siegel's lower bound.  The conductor residual is derived
from the positive-conductor relation, not assumed. -/
structure OrderPicTreeResidualsPos where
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
  /-- **Order-Picard input 1, corrected**: the restriction
  `Pic(O_f) → Pic(𝓞 K)` is surjective at every *positive* conductor.  The
  omitted `f = 0` instance is the degenerate one which would force a trivial
  Picard group. -/
  pic_restriction_surjective_pos : OrderPicRestrictionSurjectiveOfPos
  /-- **Order-Picard input 2**: the relative Picard index formula. -/
  relative_pic_index : OrderRelativePicIndexFormula
  /-- The uniform Siegel lower bound for the quadratic `L`-value. -/
  siegel : SiegelLowerResidual treeL1

namespace OrderPicTreeResidualsPos

variable (R : OrderPicTreeResidualsPos)

/-- The quadratic `L`-value of the bundle: the tree value of the fundamental
Kronecker character. -/
noncomputable def L1 (_R : OrderPicTreeResidualsPos) : ℤ → ℝ := treeL1

/-- At a fundamental discriminant the `L`-value is the tree value, by
definition. -/
theorem fundamental_L1 (D : ℤ) (_hD : IsFundamentalDiscriminant D) :
    R.L1 D = treeL1 D := rfl

/-- The effective weight, with the conductor product absorbed. -/
noncomputable def effectiveWeight (R : OrderPicTreeResidualsPos) : ℤ → ℝ :=
  effectiveWeightOf R.classNumber R.weight treeL1

/-- **The order class-number relation**, derived from the positive-conductor
surjectivity and the relative index formula.  This is exactly
`orderPicConductorRelation_of_inputs_pos`. -/
theorem orderPicConductorRelation (R : OrderPicTreeResidualsPos) :
    OrderPicConductorRelation :=
  orderPicConductorRelation_of_inputs_pos R.pic_restriction_surjective_pos
    R.relative_pic_index

/-- **The order-conductor Euler product**, derived from the class-number
identifications and the order Picard relation. -/
theorem eulerProduct (R : OrderPicTreeResidualsPos) :
    OrderConductorEulerProduct R.classNumber R.weight treeL1 kroneckerRealChi :=
  orderConductorEulerProduct_of_orderPicConductorRelation
    R.classNumber_eq_orderPicNumber R.weight_eq_orderUnitWeight
    R.orderPicConductorRelation

/-- **The unit weight is positive**, from `orderUnitWeight_pos`. -/
theorem weightPositive (R : OrderPicTreeResidualsPos) :
    OrderWeightPositive R.weight := by
  intro D₀ g hD hg
  letI : Fact (Irreducible (QuadPoly D₀)) :=
    ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
  rw [R.weight_eq_orderUnitWeight D₀ g hD hg]
  exact orderUnitWeight_pos (ImaginaryQuadraticField D₀) g

/-- **The order class number is positive**, from the order Picard relation and
the positivity of the conductor factor. -/
theorem classPositive (R : OrderPicTreeResidualsPos) :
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
theorem conductorResidual (R : OrderPicTreeResidualsPos) :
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
noncomputable def toOrderTreeResiduals (R : OrderPicTreeResidualsPos) :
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
theorem toOrderTreeResiduals_effectiveWeight (R : OrderPicTreeResidualsPos) :
    R.toOrderTreeResiduals.effectiveWeight = R.effectiveWeight := rfl

/-- The converted bundle has the same class number. -/
theorem toOrderTreeResiduals_classNumber (R : OrderPicTreeResidualsPos) :
    R.toOrderTreeResiduals.classNumber = R.classNumber := rfl

/-- Convert to `HurwitzDefinedResiduals`. -/
noncomputable def toHurwitzDefinedResiduals (R : OrderPicTreeResidualsPos) :
    HurwitzDefinedResiduals :=
  R.toOrderTreeResiduals.toHurwitzDefinedResiduals

@[simp]
theorem toHurwitzDefinedResiduals_classNumber (R : OrderPicTreeResidualsPos) :
    R.toHurwitzDefinedResiduals.classNumber = R.classNumber := rfl

@[simp]
theorem toHurwitzDefinedResiduals_effectiveWeight (R : OrderPicTreeResidualsPos) :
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
    (pic_restriction_surjective_pos : OrderPicRestrictionSurjectiveOfPos)
    (unit_index : OrderUnitIndexFormula)
    (siegel : SiegelLowerResidual treeL1) : OrderPicTreeResidualsPos where
  classNumber := classNumber
  weight := weight
  fundamental_classNumber := fundamental_classNumber
  fundamental_weight := fundamental_weight
  classNumber_eq_orderPicNumber := classNumber_eq_orderPicNumber
  weight_eq_orderUnitWeight := weight_eq_orderUnitWeight
  pic_restriction_surjective_pos := pic_restriction_surjective_pos
  relative_pic_index := relativePicIndexFormula_of_unitIndexFormula unit_index
  siegel := siegel

end OrderPicTreeResidualsPos

/-! ## 2. The Wave-73 L27 block -/

/-- **The Wave-73 L27 block.**  It is the Wave-58 block with the residual
bundle `OrderPicTreeResiduals` replaced by `OrderPicTreeResidualsPos`, in which
the uniform `f = 0`-including surjectivity field is replaced by the
positive-conductor one.  All other fields are unchanged. -/
structure Wave73L27Inputs (J : L27_1SupportInputs) where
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
  /-- The decomposed class-number residuals, with positive conductors only. -/
  residuals : OrderPicTreeResidualsPos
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

namespace Wave73L27Inputs

variable {J : L27_1SupportInputs}

/-- **Fill the Wave-54 block**: the positive-conductor residual bundle converts
to the Wave-47 bundle by deriving the conductor residual. -/
noncomputable def toWave54L27Inputs (W : Wave73L27Inputs J) :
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
theorem toWave54L27Inputs_residuals_classNumber (W : Wave73L27Inputs J) :
    W.toWave54L27Inputs.residuals.classNumber = W.residuals.classNumber := rfl

/-- **The literal `RatedLeaf` of the Wave-73 block.** -/
noncomputable def toRatedLeaf (W : Wave73L27Inputs J) : RatedLeaf :=
  W.toWave54L27Inputs.toRatedLeaf

/-- **The loss is unchanged**: it is literally the parent ECM deficit `J.loss`. -/
theorem toRatedLeaf_loss (W : Wave73L27Inputs J) (n : ℕ) :
    W.toRatedLeaf.loss n = J.loss n := rfl

/-- A genuine (nonzero) loss wherever the per-curve failure is nonzero. -/
theorem toRatedLeaf_loss_pos (W : Wave73L27Inputs J) {n : ℕ}
    (h : 0 < J.splitFail n) : 0 < W.toRatedLeaf.loss n :=
  W.toWave54L27Inputs.toRatedLeaf_loss_pos h

end Wave73L27Inputs

/-! ## 3. The Wave-73 ledger -/

/-- **The Wave-73 ledger.**  It is the Wave-58 ledger with the L27 slot supplied
by the corrected block `Wave73L27Inputs`. -/
noncomputable def wave73Slots (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_core : Wave73L27Inputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) : C5LossSlots :=
  fullyDischargedSlots (paperCertificate line) l19.toL19FullCertificate
    (wave14L20_2Leaf l20_2) l20_4.toSubexpLeaf
    (wave14L21_2Leaf l21.toL21_2LeafData)
    l27_core.toRatedLeaf l30.toSubexpLeaf (l34.ratedLeaf line)
    (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget)
    (wave14P1Leaf p1)

/-- **The Wave-73 ledger, term by term.**  The L27 slot is the literal ECM
deficit `J.loss`. -/
theorem wave73Slots_total_eq (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_core : Wave73L27Inputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) (n : ℕ) :
    (wave73Slots line l19 l20_2 l20_4 l21 l27_data l27_core l30 l34 p1).total n =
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
  simpa only [wave73Slots] using
    fullyDischargedSlots_total_eq (paperCertificate line)
      l19.toL19FullCertificate (wave14L20_2Leaf l20_2) l20_4.toSubexpLeaf
      (wave14L21_2Leaf l21.toL21_2LeafData) l27_core.toRatedLeaf
      l30.toSubexpLeaf (l34.ratedLeaf line)
      (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget)
      (wave14P1Leaf p1) n

/-- **The Wave-73 L27 slot is literally the parent ECM deficit `J.loss`.** -/
theorem wave73Slots_l27_loss_eq {J : L27_1SupportInputs}
    (l27_core : Wave73L27Inputs J) (n : ℕ) :
    l27_core.toRatedLeaf.loss n = J.loss n := rfl

/-! ## 4. The Wave-73 combined record -/

/-- **The Wave-73 combined residual record.**

It is the Wave-58 record with the L27 block `l27_core : Wave58L27Inputs`
replaced by `Wave73L27Inputs`, whose residual bundle uses the positive-conductor
surjectivity field instead of the uniformly quantified one.  All other honest
data are unchanged. -/
structure PaperResidualFor73 (line : DirichletLZerosOnLine)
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
  /-- **L27 with the conductor residual decomposed into positive-conductor
  order Picard data.** -/
  l27_core : Wave73L27Inputs l27_data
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
  /-- Adapter: the concrete C5 loss is dominated by the Wave-73 ledger. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave73Slots line l19 l20_2 l20_4 l21 l27_data l27_core
        l30 l34 p1).total n

namespace PaperResidualFor73

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **`PaperResidualFor73 → FullyDischargedInputs` directly.**  The L27 leaf is
the Wave-73 leaf (loss `J.loss`), the L30 leaf is the H.3 failure leaf, and the
L34 leaf is the Wave-57 leaf whose loss is the actual probe miss. -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor73 line K ι N χ E D) : FullyDischargedInputs E D where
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
    simpa only [wave73Slots] using I.loss_le n hN

/-- The direct transport keeps the Wave-73 L27 leaf. -/
theorem toFullyDischargedInputs_l27
    (I : PaperResidualFor73 line K ι N χ E D) :
    I.toFullyDischargedInputs.l27_1 = I.l27_core.toRatedLeaf := rfl

/-- The direct transport keeps the Wave-57 L34 leaf. -/
theorem toFullyDischargedInputs_l34
    (I : PaperResidualFor73 line K ι N χ E D) :
    I.toFullyDischargedInputs.l34 = I.l34.ratedLeaf line := rfl

/-- **The L27 loss of the record is exactly the parent ECM deficit.** -/
theorem l27_loss_eq (I : PaperResidualFor73 line K ι N χ E D) (n : ℕ) :
    I.l27_core.toRatedLeaf.loss n = I.l27_data.loss n := rfl

/-- **The L34 loss of the record is exactly the actual probe miss.** -/
theorem l34_loss_eq (I : PaperResidualFor73 line K ι N χ E D) (n : ℕ) :
    (I.l34.ratedLeaf line).loss n = I.l34.actualMiss n :=
  I.l34.ratedLeaf_loss_eq line n

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor73 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

/-- The derived `OrderTreeResiduals` of the record. -/
def l27_residuals (I : PaperResidualFor73 line K ι N χ E D) :
    OrderTreeResiduals :=
  I.l27_core.residuals.toOrderTreeResiduals

/-- **The conductor residual is derived from the positive-conductor order
Picard inputs.** -/
theorem l27_residuals_conductor
    (I : PaperResidualFor73 line K ι N χ E D) :
    ConductorProductResidual I.l27_core.residuals.classNumber
      I.l27_core.residuals.weight treeL1 :=
  I.l27_core.residuals.conductorResidual

/-- **The order class-number relation is derived.** -/
theorem l27_orderPicConductorRelation
    (I : PaperResidualFor73 line K ι N χ E D) :
    OrderPicConductorRelation :=
  I.l27_core.residuals.orderPicConductorRelation

/-- **The order-conductor Euler product is derived.** -/
theorem l27_eulerProduct (I : PaperResidualFor73 line K ι N χ E D) :
    OrderConductorEulerProduct I.l27_core.residuals.classNumber
      I.l27_core.residuals.weight treeL1 kroneckerRealChi :=
  I.l27_core.residuals.eulerProduct

/-- **The corrected order Picard input is positive-conductor only.** -/
theorem l27_pic_inputs (I : PaperResidualFor73 line K ι N χ E D) :
    OrderPicRestrictionSurjectiveOfPos ∧ OrderRelativePicIndexFormula :=
  ⟨I.l27_core.residuals.pic_restriction_surjective_pos,
    I.l27_core.residuals.relative_pic_index⟩

/-- Siegel's lower bound. -/
def l27_residuals_siegel (I : PaperResidualFor73 line K ι N χ E D) :
    SiegelLowerResidual treeL1 :=
  I.l27_core.residuals.siegel

/-- **The derived L34 `cheb` of the record.** -/
theorem l34_cheb (I : PaperResidualFor73 line K ι N χ E D) :
    ChebotarevResidualInput (wave57ErrorConstant line) I.l34.cZ
      (cutoff (chosenT I.l34.discLog)) I.l34.degree I.l34.count
      I.l34.liX I.l34.liBeta0 :=
  I.l34.cheb

/-- **The derived range data at the concrete constants.** -/
theorem l34_range_residual (I : PaperResidualFor73 line K ι N χ E D) :
    (∀ n, 0 < I.l34.degree n) ∧
      (∀ n, I.l34.degree n ≤ I.l34.discLog n) ∧
      (∀ n, Real.exp 1 ≤ I.l34.discLog n) :=
  I.l34.range_facts

end PaperResidualFor73

/-! ## 5. The Wave-73 endpoint -/

/-- **Wave-73 paper endpoint.**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`
and every balanced-schedule epoch family `E` carrying a `PaperResidualFor73`
record, the kernel driver outputs a permutation of `n.primeFactorsList` with
expected serialized bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

The L27 conductor residual is decomposed into the relative Picard index formula
and the *positive-conductor* restriction surjectivity, with the degenerate
`f = 0` instance dropped. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave73Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor73 line K ι N χ (E s) D) →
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

/-- **The field names of `OrderPicTreeResidualsPos`.**  There is no
`conductorProduct` field, and the surjectivity field carries the `_pos` suffix:
it is the positive-conductor statement. -/
def orderPicTreeResidualFieldNamesPos : List String :=
  ["classNumber", "weight", "fundamental_classNumber", "fundamental_weight",
   "classNumber_eq_orderPicNumber", "weight_eq_orderUnitWeight",
   "pic_restriction_surjective_pos", "relative_pic_index", "siegel"]

theorem orderPicTreeResidualFieldNamesPos_length :
    orderPicTreeResidualFieldNamesPos.length = 9 := rfl

/-- **The unqualified `f = 0`-including field is absent from the positive
bundle.** -/
theorem orderPicTreePos_no_uniform_surjective :
    orderPicTreeResidualFieldNamesPos.contains "pic_restriction_surjective" = false := by
  decide

/-- **The positive-conductor field is present.** -/
theorem orderPicTreePos_positive_surjective :
    orderPicTreeResidualFieldNamesPos.contains "pic_restriction_surjective_pos" = true := by
  decide

/-- **`conductorProduct` is not a field of the Wave-73 bundle.** -/
theorem orderPicTreePos_no_conductorProduct :
    orderPicTreeResidualFieldNamesPos.contains "conductorProduct" = false := by
  decide

/-- The class number and unit weight are still carried. -/
theorem orderPicTreePos_class_fields :
    orderPicTreeResidualFieldNamesPos.contains "classNumber" = true ∧
      orderPicTreeResidualFieldNamesPos.contains "weight" = true :=
  ⟨by decide, by decide⟩

/-- **The exact Wave-73 residual list.**  It is the Wave-58 list with
`orderPicSurjective` replaced by `orderPicSurjectivePos`, which quantifies only
over positive conductors.  `cheb` and the three L34 range facts are still absent
(they are derived for the concrete conductor-3 case). -/
def wave73RemainingFieldNames : List String :=
  ["zetaRH", "localCount",
   "orderPicSurjectivePos", "orderRelativePicIndex", "siegelLower", "θ", "θ_pos",
   "kappa_le", "central_trace", "p_prime", "waterhouse_model",
   "orderCount_dominates_raw",
   "hasseSupport",
   "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
   "budgetArithmetic",
   "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"]

theorem wave73RemainingFieldNames_exact :
    wave73RemainingFieldNames =
      ["zetaRH", "localCount",
       "orderPicSurjectivePos", "orderRelativePicIndex", "siegelLower", "θ", "θ_pos",
       "kappa_le", "central_trace", "p_prime", "waterhouse_model",
       "orderCount_dominates_raw",
       "hasseSupport",
       "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
       "budgetArithmetic",
       "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"] := rfl

theorem wave73RemainingFieldNames_length :
    wave73RemainingFieldNames.length = 29 := by
  rw [wave73RemainingFieldNames_exact]
  decide

/-- **The Wave-73 list is exactly the Wave-58 list with `orderPicSurjective`
replaced by the positive-conductor field.** -/
theorem wave73RemainingFieldNames_eq_wave58_replace :
    wave73RemainingFieldNames =
      wave58RemainingFieldNames.flatMap
        (fun s => if s = "orderPicSurjective" then
          ["orderPicSurjectivePos"] else [s]) := by
  rw [Cogentic.RandomizedPaperEndpointWave58.wave58RemainingFieldNames_exact]
  decide

/-- **The old `f = 0`-including residual name is gone.**  This is the
correction: no residual requires surjectivity at the degenerate conductor
`f = 0`. -/
theorem wave73_no_orderPicSurjective_zero :
    wave73RemainingFieldNames.contains "orderPicSurjective" = false := by
  rw [wave73RemainingFieldNames_exact]
  decide

/-- **The replacement residual is present.** -/
theorem wave73_orderPicSurjectivePos_present :
    wave73RemainingFieldNames.contains "orderPicSurjectivePos" = true := by
  rw [wave73RemainingFieldNames_exact]
  decide

/-- **The replacement is positive-conductor only.**  Unfolding
`OrderPicRestrictionSurjectiveOfPos` exhibits the exact quantification: every
surjectivity obligation is guarded by `0 < f`. -/
theorem wave73_orderPicSurjectivePos_is_positive_conductor :
    OrderPicRestrictionSurjectiveOfPos ↔
      ∀ (K : Type) [Field K] [NumberField K] (f : ℕ), 0 < f →
        Function.Surjective (CommRing.Pic.mapAlgebra (conductorOrder K f) (𝓞 K)) :=
  Iff.rfl

/-- The positive-conductor statement, applied at a positive conductor. -/
theorem orderPicRestrictionSurjectiveOfPos_apply
    (h : OrderPicRestrictionSurjectiveOfPos)
    {K : Type} [Field K] [NumberField K] {f : ℕ} (hf : 0 < f) :
    Function.Surjective (CommRing.Pic.mapAlgebra (conductorOrder K f) (𝓞 K)) :=
  h K f hf

/-- The old uniformly quantified input implies the corrected one (the converse
is exactly what is false for fields of nontrivial Picard group). -/
theorem orderPicRestrictionSurjectiveOfPos_of_universal
    (h : OrderPicRestrictionSurjective) : OrderPicRestrictionSurjectiveOfPos := by
  intro K _ _ f _
  exact h K f

/-- **The bundle's only surjectivity obligation is at positive conductors.** -/
theorem OrderPicTreeResidualsPos.surjective_obligation
    (R : OrderPicTreeResidualsPos) :
    ∀ (K : Type) [Field K] [NumberField K] (f : ℕ), 0 < f →
      Function.Surjective (CommRing.Pic.mapAlgebra (conductorOrder K f) (𝓞 K)) :=
  R.pic_restriction_surjective_pos

/-- **The degenerate `f = 0` instance is not part of the Wave-73 bundle.**  Any
`RepresentativeCoprimeTo K 0` would force a trivial field Picard group; this is
the reason the Wave-58 uniform field is unsatisfiable in general, and it is
precisely the instance that Wave 73 drops. -/
theorem wave73_zero_conductor_degenerate
    {K : Type} [Field K] [NumberField K]
    (h : Cogentic.RandomizedL27OrderPicSurj.RepresentativeCoprimeTo K 0) :
    Subsingleton (CommRing.Pic (𝓞 K)) :=
  Cogentic.RandomizedL27OrderPicSurjProof.pic_subsingleton_of_representativeCoprimeTo_zero
    K h

/-- **`conductorProduct` is gone from the Wave-73 residual list.** -/
theorem wave73_no_conductorProduct_residual :
    wave73RemainingFieldNames.contains "conductorProduct" = false := by
  rw [wave73RemainingFieldNames_exact]
  decide

/-- **`cheb` is still gone.** -/
theorem wave73_no_cheb_residual :
    wave73RemainingFieldNames.contains "cheb" = false := by
  rw [wave73RemainingFieldNames_exact]
  decide

/-- **The three range facts are still gone.** -/
theorem wave73_no_range_residual :
    wave73RemainingFieldNames.contains "degree_pos" = false ∧
      wave73RemainingFieldNames.contains "degree_le_discLog" = false ∧
      wave73RemainingFieldNames.contains "discLog_ge_exp_one" = false :=
  ⟨by rw [wave73RemainingFieldNames_exact]; decide,
    by rw [wave73RemainingFieldNames_exact]; decide,
    by rw [wave73RemainingFieldNames_exact]; decide⟩

/-- **Every Wave-58 residual other than `orderPicSurjective` survives.** -/
theorem wave73_contains_wave58_except_orderPicSurjective :
    (wave58RemainingFieldNames.filter
        (fun s => decide (s ≠ "orderPicSurjective"))).all
      (fun s => wave73RemainingFieldNames.contains s) = true := by
  rw [Cogentic.RandomizedPaperEndpointWave58.wave58RemainingFieldNames_exact]
  decide

/-- **The genuine residuals survive.** -/
theorem wave73_honest_residuals :
    wave73RemainingFieldNames.contains "zetaRH" = true ∧
      wave73RemainingFieldNames.contains "orderPicSurjectivePos" = true ∧
      wave73RemainingFieldNames.contains "orderRelativePicIndex" = true ∧
      wave73RemainingFieldNames.contains "siegelLower" = true ∧
      wave73RemainingFieldNames.contains "hasseSupport" = true ∧
      wave73RemainingFieldNames.contains "l19" = true ∧
      wave73RemainingFieldNames.contains "l20_2" = true ∧
      wave73RemainingFieldNames.contains "l20_4" = true ∧
      wave73RemainingFieldNames.contains "c1" = true ∧
      wave73RemainingFieldNames.contains "c2" = true ∧
      wave73RemainingFieldNames.contains "c3" = true ∧
      wave73RemainingFieldNames.contains "c4" = true ∧
      wave73RemainingFieldNames.contains "concrete" = true ∧
      wave73RemainingFieldNames.contains "p1" = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **The field names of `PaperResidualFor73` itself.** -/
def wave73FieldNames : List String :=
  ["l19", "l20_2", "l20_4", "l21", "l27_data", "l27_core",
   "l30", "l34", "p1", "c1", "c2", "c3", "c4", "concrete", "concrete_eq",
   "c5Data", "loss_le"]

theorem wave73FieldNames_length : wave73FieldNames.length = 17 := rfl

end Cogentic.RandomizedPaperEndpointWave73

/-! ## Axiom audit -/

#print axioms Cogentic.RandomizedPaperEndpointWave73.OrderPicTreeResidualsPos.orderPicConductorRelation
#print axioms Cogentic.RandomizedPaperEndpointWave73.OrderPicTreeResidualsPos.eulerProduct
#print axioms Cogentic.RandomizedPaperEndpointWave73.OrderPicTreeResidualsPos.classPositive
#print axioms Cogentic.RandomizedPaperEndpointWave73.OrderPicTreeResidualsPos.conductorResidual
#print axioms Cogentic.RandomizedPaperEndpointWave73.OrderPicTreeResidualsPos.toOrderTreeResiduals
#print axioms Cogentic.RandomizedPaperEndpointWave73.OrderPicTreeResidualsPos.ofUnitIndexFormula
#print axioms Cogentic.RandomizedPaperEndpointWave73.Wave73L27Inputs.toWave54L27Inputs
#print axioms Cogentic.RandomizedPaperEndpointWave73.PaperResidualFor73.toFullyDischargedInputs
#print axioms Cogentic.RandomizedPaperEndpointWave73.PaperResidualFor73.l27_residuals_conductor
#print axioms Cogentic.RandomizedPaperEndpointWave73.PaperResidualFor73.l27_orderPicConductorRelation
#print axioms Cogentic.RandomizedPaperEndpointWave73.serialized_assembled_balancedEnvelopeInfimum_from_wave73Inputs
#print axioms Cogentic.RandomizedPaperEndpointWave73.wave73RemainingFieldNames_exact
#print axioms Cogentic.RandomizedPaperEndpointWave73.wave73RemainingFieldNames_length
#print axioms Cogentic.RandomizedPaperEndpointWave73.wave73RemainingFieldNames_eq_wave58_replace
#print axioms Cogentic.RandomizedPaperEndpointWave73.wave73_no_orderPicSurjective_zero
#print axioms Cogentic.RandomizedPaperEndpointWave73.wave73_orderPicSurjectivePos_is_positive_conductor
#print axioms Cogentic.RandomizedPaperEndpointWave73.wave73_zero_conductor_degenerate
