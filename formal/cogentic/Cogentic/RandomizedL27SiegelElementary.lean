import Cogentic.RandomizedL27Page
import Cogentic.RandomizedPaperEndpointWave58

set_option linter.style.haveILetI false

/-!
# L27: the elementary class-number bound versus the Siegel residual

The classical imaginary-quadratic class-number formula, together with `h(D) ≥ 1`
and a bound `w(D) ≤ W` on the unit weight, gives the *elementary* unconditional
lower bound

`L(1, χ_D) ≥ (2π/W) / √D`

on Frobenius discriminants (`elementaryLOneLower_of_dirichletFormula`, and the
tree instance `treeL1_elementaryLower`).  This file determines exactly what that
bound does and does not supply for the L27 Siegel residual
`SiegelLowerResidual`.

## Answer

The residual is *not* a `q^{-ε}` statement and the elementary bound does **not**
suffice.  The residual asks for a positive constant `l` with `l ≤ L1 D` on the
whole (unbounded) Frobenius family.  The elementary bound has the shape
`c / √D`, whose denominator is unbounded.  It falls below every proposed
positive constant `l` once `D > (c/l)²`:

* `elementaryBound_eventually_below`: for every `c, l > 0` there is a Frobenius
  discriminant with `D > (c/l)²` and `c/√D < l`; the loss is exactly `√D`;
* `elementaryLOneLower_insufficient`: for every `c > 0` the model `c/√D`
  satisfies the elementary bound and has no positive lower bound;
* `elementary_and_bounded_suffices`: on a bounded range the elementary bound
  *does* give a constant, namely `c/√X`.

Thus the elementary bound gives exactly a **square-root loss**, and the missing
uniformity is not any fixed polynomial loss: `SiegelEpsilonLOneLower` is
strictly weaker than the residual (`siegelEpsilonLOneLower_not_imply_residual`),
and the logarithmic Brauer–Siegel loss is insufficient too
(`brauerSiegelLOneLower_not_imply_residual`).

## The smallest true bridge

The elementary bound is the statement that the *weighted* class number is at
least a positive constant (`h ≥ 1`, `w ≤ W`).  The Siegel residual is, via the
class-number formula, exactly the statement that the weighted class number grows
at least like `√D`:

`TreeWeightedClassNumberSqrtLower c : c√D ≤ h(D)/w(D)` on fundamental
discriminants.  `siegelLOneLower_iff_treeWeightedClassNumberSqrtLower` proves
this is equivalent to `SiegelLOneLower treeL1`.  Hence the exact bridge from the proved
elementary bound to the residual is the square-root growth of the class number;
no sub-square-root exponent and no logarithmic loss can close it
(`exponentBelowHalf_insufficient`, `logModulus_insufficient`).

## Wave-62 record

`ElementaryBridgeTreeResiduals` is the Wave-58 residual bundle
`OrderPicTreeResiduals` with the Siegel field replaced by the class-number bridge
`TreeWeightedClassNumberSqrtLower`.  The elementary bound is *derived*, not
assumed.  The record converts to `OrderPicTreeResiduals`, hence to the Wave-58
L27 block, with the L27 loss still literally `J.loss`
(`Wave62L27Inputs.toRatedLeaf_loss`).  `PaperResidualFor62` provides
`toFullyDischargedInputs` and the endpoint
`serialized_assembled_balancedEnvelopeInfimum_from_wave62Inputs`.

No `sorry`, `admit`, `axiom`, or `native_decide` is used, and no class number,
curve count, loss or `L`-value is set to zero.
-/

namespace Cogentic.RandomizedL27SiegelElementary

open Filter Real
open scoped BigOperators ENNReal
open Cogentic.RandomizedL27_1
open Cogentic.RandomizedL27_1Sub
open Cogentic.RandomizedL27Analytic
open Cogentic.RandomizedL27ClassNumber
open Cogentic.RandomizedL27ClassNumberFormula
open Cogentic.RandomizedL27ClassNumberTree
open Cogentic.RandomizedL27ConductorTree
open Cogentic.RandomizedL27Deuring
open Cogentic.RandomizedL27Hurwitz
open Cogentic.RandomizedL27HurwitzDefined
open Cogentic.RandomizedL27LOneSiegel
open Cogentic.RandomizedL27OrderPic
open Cogentic.RandomizedL27Siegel
open Cogentic.RandomizedL27SiegelTree
open Cogentic.RandomizedL27TraceClass

noncomputable section

/-! ## 1. The elementary square-root bound -/

/-- **The elementary lower-bound shape.**  `c / √D ≤ L1 D` on Frobenius
discriminants.  This is the shape supplied by the class-number formula together
with `h ≥ 1` and `w ≤ W`. -/
def ElementaryLOneLower (L1 : ℤ → ℝ) (c : ℝ) : Prop :=
  ∀ D : ℤ, IsFrobeniusDiscriminant D → c / Real.sqrt (D : ℝ) ≤ L1 D

/-- **The class-number formula plus `h ≥ 1` and `w ≤ W` gives the elementary
square-root bound.**  No Siegel input is used. -/
theorem elementaryLOneLower_of_dirichletFormula
    {classNumber L1 weight : ℤ → ℝ} {W : ℝ}
    (hWpos : 0 < W)
    (hformula : DirichletClassNumberFormula classNumber L1 weight)
    (hweight_pos : ∀ D : ℤ, IsFrobeniusDiscriminant D → 0 < weight D)
    (hweight_le : ∀ D : ℤ, IsFrobeniusDiscriminant D → weight D ≤ W)
    (hclass_one : ∀ D : ℤ, IsFrobeniusDiscriminant D → 1 ≤ classNumber D) :
    ElementaryLOneLower L1 (2 * Real.pi / W) := by
  intro D hD
  have hDpos : (0 : ℝ) < (D : ℝ) := by
    exact_mod_cast isFrobeniusDiscriminant_pos hD
  have hsqrtpos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDpos
  have hwpos : 0 < weight D := hweight_pos D hD
  have hwle : weight D ≤ W := hweight_le D hD
  have hc1 : 1 ≤ classNumber D := hclass_one D hD
  -- Solve the formula for `L1 D`.
  have hL : L1 D = 2 * Real.pi * classNumber D / (weight D * Real.sqrt (D : ℝ)) := by
    rw [hformula D hD]
    field_simp [hwpos.ne', hsqrtpos.ne']
  rw [hL]
  -- It remains to compare the two fractions.
  have hquot : 1 / W ≤ classNumber D / weight D := by
    rw [div_le_div_iff₀ hWpos hwpos]
    have hWle : weight D ≤ classNumber D * W := by
      calc
        weight D ≤ W := hwle
        _ = 1 * W := by ring
        _ ≤ classNumber D * W := mul_le_mul_of_nonneg_right hc1 hWpos.le
    simpa using hWle
  have hscale : 0 ≤ 2 * Real.pi / Real.sqrt (D : ℝ) := by positivity
  have hmain : (2 * Real.pi / W) / Real.sqrt (D : ℝ) ≤
      2 * Real.pi * classNumber D / (weight D * Real.sqrt (D : ℝ)) := by
    calc
      (2 * Real.pi / W) / Real.sqrt (D : ℝ) =
          (2 * Real.pi / Real.sqrt (D : ℝ)) * (1 / W) := by ring
      _ ≤ (2 * Real.pi / Real.sqrt (D : ℝ)) * (classNumber D / weight D) :=
        mul_le_mul_of_nonneg_left hquot hscale
      _ = 2 * Real.pi * classNumber D / (weight D * Real.sqrt (D : ℝ)) := by ring
  exact hmain

/-- **The elementary bound for the tree `L`-value.**  At a fundamental
discriminant the class-number formula is the tree formula, the class number is a
positive natural, and the weight is the unit torsion order.  With a uniform
torsion bound `W` this gives `2π/(W√D) ≤ treeL1 D`. -/
theorem treeL1_elementaryLower_at_fundamental
    {W : ℝ} (hWpos : 0 < W)
    (hW : ∀ D : ℤ, IsFundamentalDiscriminant D → treeWeight D ≤ W) :
    ∀ D : ℤ, IsFundamentalDiscriminant D →
      (2 * Real.pi / W) / Real.sqrt (D : ℝ) ≤ treeL1 D := by
  intro D hD
  have hDpos : 0 < D := isFundamentalDiscriminant_pos hD
  have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  have hsqrtpos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDposR
  have hwpos : 0 < treeWeight D := treeWeight_pos hDpos
  have hwle : treeWeight D ≤ W := hW D hD
  have hc1 : (1 : ℝ) ≤ treeClassNumber D := by
    letI : Fact (Irreducible (QuadPoly D)) := ⟨irreducible_quadraticPoly hDpos⟩
    rw [treeClassNumber_of_pos hDpos]
    exact_mod_cast Nat.succ_le_of_lt (NumberField.classNumber_pos (ImaginaryQuadraticField D))
  have hformula := treeFundamentalClassNumberFormula hD
  have hL : treeL1 D =
      2 * Real.pi * treeClassNumber D / (treeWeight D * Real.sqrt (D : ℝ)) := by
    rw [hformula]
    field_simp [hwpos.ne', hsqrtpos.ne']
  rw [hL]
  have hquot : 1 / W ≤ treeClassNumber D / treeWeight D := by
    rw [div_le_div_iff₀ hWpos hwpos]
    have hWle : treeWeight D ≤ treeClassNumber D * W := by
      calc
        treeWeight D ≤ W := hwle
        _ = 1 * W := by ring
        _ ≤ treeClassNumber D * W := mul_le_mul_of_nonneg_right hc1 hWpos.le
    simpa using hWle
  have hscale : 0 ≤ 2 * Real.pi / Real.sqrt (D : ℝ) := by positivity
  calc
    (2 * Real.pi / W) / Real.sqrt (D : ℝ) =
        (2 * Real.pi / Real.sqrt (D : ℝ)) * (1 / W) := by ring
    _ ≤ (2 * Real.pi / Real.sqrt (D : ℝ)) * (treeClassNumber D / treeWeight D) :=
      mul_le_mul_of_nonneg_left hquot hscale
    _ = 2 * Real.pi * treeClassNumber D / (treeWeight D * Real.sqrt (D : ℝ)) := by ring

/-- **The elementary bound on the full Frobenius family.**  The order invariance
of `treeL1` extends the fundamental-discriminant bound to every Frobenius
discriminant, because `√D` only grows when passing to an order. -/
theorem treeL1_elementaryLower
    {W : ℝ} (hWpos : 0 < W)
    (hW : ∀ D : ℤ, IsFundamentalDiscriminant D → treeWeight D ≤ W) :
    ElementaryLOneLower treeL1 (2 * Real.pi / W) := by
  intro D hD
  let D₀ := coverCore D hD
  let f := coverConductor D hD
  have hD0 : IsFundamentalDiscriminant D₀ := coverCore_fundamental D hD
  have hf : 0 < f := coverConductor_pos D hD
  have hdf : D = D₀ * (f : ℤ) ^ 2 := cover_decomp D hD
  have hD0pos : 0 < D₀ := isFundamentalDiscriminant_pos hD0
  have hfund := treeL1_elementaryLower_at_fundamental hWpos hW D₀ hD0
  have hsqrtD : Real.sqrt (D : ℝ) = (f : ℝ) * Real.sqrt (D₀ : ℝ) := by
    rw [hdf]
    exact sqrt_int_mul_sq D₀ f hD0pos.le
  have hfpos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast hf
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  have hsqrt0 : 0 < Real.sqrt (D₀ : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hD0pos)
  rw [hsqrtD, hdf, treeL1_mul_sq hD0pos hf]
  have hstep : (2 * Real.pi / W) / ((f : ℝ) * Real.sqrt (D₀ : ℝ)) ≤
      (2 * Real.pi / W) / Real.sqrt (D₀ : ℝ) := by
    apply div_le_div_of_nonneg_left (by positivity) hsqrt0
    nlinarith [hf1, hsqrt0]
  exact hstep.trans hfund

/-! ## 2. The elementary bound does not suffice -/

/-- **The elementary bound falls below every proposed constant, with the exact
square-root threshold.**  For every `c > 0` and every proposed Siegel constant
`l > 0`, there is a Frobenius discriminant with `D > (c/l)²` at which the
elementary lower bound `c/√D` is already strictly smaller than `l`.  Thus the
elementary bound loses exactly a factor `√D`: it can never produce `l` past
`D ≈ (c/l)²`. -/
theorem elementaryBound_eventually_below
    {c l : ℝ} (hc : 0 < c) (hl : 0 < l) :
    ∃ D : ℤ, IsFrobeniusDiscriminant D ∧ (c / l) ^ 2 < (D : ℝ) ∧
      c / Real.sqrt (D : ℝ) < l := by
  obtain ⟨p, hp⟩ := exists_nat_gt (max ((c / l) ^ 2) 1)
  have hp0 : 0 < p := by
    have hp1 : (1 : ℝ) < (p : ℝ) := lt_of_le_of_lt (le_max_right _ _) hp
    exact_mod_cast (lt_trans zero_lt_one hp1)
  have hpD : (c / l) ^ 2 < (p : ℝ) := lt_of_le_of_lt (le_max_left _ _) hp
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  refine ⟨4 * (p : ℤ), isFrobeniusDiscriminant_four_mul p hp0, ?_, ?_⟩
  · have hcast : (((4 * (p : ℤ) : ℤ) : ℝ)) = 4 * (p : ℝ) := by
      push_cast
      ring
    rw [hcast]
    nlinarith [hpD]
  · have hcast : (((4 * (p : ℤ) : ℤ) : ℝ)) = 4 * (p : ℝ) := by
      push_cast
      ring
    have hDpos : (0 : ℝ) < (((4 * (p : ℤ) : ℤ) : ℝ)) := by
      rw [hcast]
      nlinarith [hpD]
    have hsqrtpos : 0 < Real.sqrt (((4 * (p : ℤ) : ℤ) : ℝ)) :=
      Real.sqrt_pos.mpr hDpos
    have hsqrt_gt : c / l < Real.sqrt (((4 * (p : ℤ) : ℤ) : ℝ)) := by
      rw [hcast, Real.lt_sqrt (by positivity)]
      nlinarith [hpD]
    rw [div_lt_iff₀ hsqrtpos]
    rw [div_lt_iff₀ hl] at hsqrt_gt
    nlinarith [hsqrt_gt, hl]


/-- **The elementary bound is strictly insufficient.**  For every `c > 0` the
canonical model `D ↦ c/√D` satisfies the elementary bound and fails every
positive uniform lower bound.  Along `D = 4p` its value tends to `0`. -/
theorem elementaryLOneLower_insufficient (c : ℝ) (hc : 0 < c) :
    ∃ L1 : ℤ → ℝ, ElementaryLOneLower L1 c ∧ ¬ SiegelLOneLower L1 := by
  let L1 : ℤ → ℝ := fun D => c / Real.sqrt (D : ℝ)
  have helem : ElementaryLOneLower L1 c := by
    intro D _
    rfl
  refine ⟨L1, helem, ?_⟩
  rintro ⟨l, hl, hbound⟩
  obtain ⟨p, hp⟩ := exists_nat_gt (max ((c / l) ^ 2) 1)
  have hp0 : 0 < p := by
    have hp1 : (1 : ℝ) < (p : ℝ) := lt_of_le_of_lt (le_max_right _ _) hp
    exact_mod_cast (lt_trans zero_lt_one hp1)
  have hpD : (c / l) ^ 2 < (p : ℝ) := lt_of_le_of_lt (le_max_left _ _) hp
  have hD := isFrobeniusDiscriminant_four_mul p hp0
  have hboundD := hbound (4 * (p : ℤ)) hD
  have hcast : (((4 * (p : ℤ) : ℤ) : ℝ)) = 4 * (p : ℝ) := by
    push_cast
    ring
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hDpos : (0 : ℝ) < (((4 * (p : ℤ) : ℤ) : ℝ)) := by
    rw [hcast]
    linarith
  have hsqrtpos : 0 < Real.sqrt (((4 * (p : ℤ) : ℤ) : ℝ)) := Real.sqrt_pos.mpr hDpos
  have hL : L1 (4 * (p : ℤ)) = c / Real.sqrt (((4 * (p : ℤ) : ℤ) : ℝ)) := rfl
  rw [hL] at hboundD
  have hcl : c / Real.sqrt (((4 * (p : ℤ) : ℤ) : ℝ)) < l := by
    rw [div_lt_iff₀ hsqrtpos]
    -- `c < l * √D`, which follows from `√D > c/l`.
    have hsqrt_gt : c / l < Real.sqrt (((4 * (p : ℤ) : ℤ) : ℝ)) := by
      rw [hcast, Real.lt_sqrt (by positivity)]
      nlinarith [hpD]
    rw [div_lt_iff₀ hl] at hsqrt_gt
    nlinarith [hsqrt_gt, hl]
  linarith

/-- **Bounded support repairs the elementary bound.**  On `D ≤ X` the elementary
bound gives the constant `c/√X`. -/
theorem elementary_and_bounded_suffices
    {L1 : ℤ → ℝ} {c X : ℝ} (hc : 0 < c) (hX : 0 < X)
    (helem : ElementaryLOneLower L1 c)
    (hbounded : ∀ D : ℤ, IsFrobeniusDiscriminant D → (D : ℝ) ≤ X) :
    SiegelLOneLower L1 := by
  refine ⟨c / Real.sqrt X, div_pos hc (Real.sqrt_pos.mpr hX), ?_⟩
  intro D hD
  have hDX : (D : ℝ) ≤ X := hbounded D hD
  have hsqrt_le : Real.sqrt (D : ℝ) ≤ Real.sqrt X :=
    Real.sqrt_le_sqrt hDX
  have hsqrtpos : 0 < Real.sqrt (D : ℝ) := by
    have hDpos : (0 : ℝ) < (D : ℝ) := by
      exact_mod_cast isFrobeniusDiscriminant_pos hD
    exact Real.sqrt_pos.mpr hDpos
  have hfrac : c / Real.sqrt X ≤ c / Real.sqrt (D : ℝ) :=
    div_le_div_of_nonneg_left hc.le hsqrtpos hsqrt_le
  exact hfrac.trans (helem D hD)

/-! ## 3. The residual is stronger than every polynomial loss -/

/-- The residual implies the classical Siegel `ε`-loss form. -/
theorem siegelEpsilonLOneLower_of_siegelLOneLower
    {L1 : ℤ → ℝ} (h : SiegelLOneLower L1) : SiegelEpsilonLOneLower L1 :=
  Cogentic.RandomizedL27LOneSiegel.siegelEpsilonLOneLower_of_siegelLOneLower h

/-- **The residual is strictly stronger than the `ε`-loss form.**  A model can
satisfy every polynomial-loss bound and still have an exceptional sequence.
Thus the Siegel residual is not a `q^{-ε}` statement. -/
theorem siegelEpsilonLOneLower_not_imply_residual :
    ∃ L1 : ℤ → ℝ, SiegelEpsilonLOneLower L1 ∧ ¬ SiegelLOneLower L1 := by
  obtain ⟨L1, heps, hno⟩ := siegelEpsilonLOneLower_not_imply_noExceptional
  refine ⟨L1, heps, ?_⟩
  intro hS
  exact hno (noExceptional_of_siegelLOneLower
    (pointwisePositive_of_siegelLOneLower hS) hS)

/-- **The residual is strictly stronger than the Brauer–Siegel `L`-form.** -/
theorem brauerSiegelLOneLower_not_imply_residual :
    ∃ L1 : ℤ → ℝ, BrauerSiegelLOneLower L1 ∧ ¬ SiegelLOneLower L1 := by
  obtain ⟨L1, hBS, hno⟩ := brauerSiegelLOneLower_not_imply_noExceptional
  refine ⟨L1, hBS, ?_⟩
  intro hS
  exact hno (noExceptional_of_siegelLOneLower
    (pointwisePositive_of_siegelLOneLower hS) hS)

/-! ## 4. The smallest true bridge: square-root class-number growth -/

/-- **Weighted class-number square-root growth at fundamental discriminants.**
`c√D ≤ h(D)/w(D)`.  This is the class-number content of the Siegel lower
bound after the formula `h/w = (1/(2π))√D L(1,χ_D)` is used. -/
def TreeWeightedClassNumberSqrtLower (c : ℝ) : Prop :=
  ∀ D : ℤ, IsFundamentalDiscriminant D →
    c * Real.sqrt (D : ℝ) ≤ treeClassNumber D / treeWeight D

/-- **The class-number bridge implies the Siegel residual.**  At a fundamental
discriminant the tree formula identifies `h/w` with `(1/(2π))√D L(1,χ_D)`, so
square-root growth of `h/w` gives the constant `2πc`; order invariance of
`treeL1` extends this to the whole Frobenius support. -/
def siegelLower_of_treeWeightedClassNumberSqrtLower
    {c : ℝ} (hc : 0 < c)
    (hbridge : TreeWeightedClassNumberSqrtLower c) :
    SiegelLowerResidual treeL1 where
  l := 2 * Real.pi * c
  l_pos := mul_pos (mul_pos two_pos Real.pi_pos) hc
  l_one_lower := by
    intro D hD
    let D₀ := coverCore D hD
    let f := coverConductor D hD
    have hD0 : IsFundamentalDiscriminant D₀ := coverCore_fundamental D hD
    have hf : 0 < f := coverConductor_pos D hD
    have hdf : D = D₀ * (f : ℤ) ^ 2 := cover_decomp D hD
    have hD0pos : 0 < D₀ := isFundamentalDiscriminant_pos hD0
    have hD0posR : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD0pos
    have hsqrtpos : 0 < Real.sqrt (D₀ : ℝ) := Real.sqrt_pos.mpr hD0posR
    have hwpos : 0 < treeWeight D₀ := treeWeight_pos hD0pos
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hratio := hbridge D₀ hD0
    have hformula := treeFundamentalClassNumberFormula hD0
    have hdiv : treeClassNumber D₀ / treeWeight D₀ =
        (1 / (2 * Real.pi)) * Real.sqrt (D₀ : ℝ) * treeL1 D₀ := by
      rw [hformula]
      field_simp [hwpos.ne']
    rw [hdiv] at hratio
    have hkey : 2 * Real.pi * c ≤ treeL1 D₀ := by
      have hmul : (c * Real.sqrt (D₀ : ℝ)) * (2 * Real.pi) ≤
          ((1 / (2 * Real.pi)) * Real.sqrt (D₀ : ℝ) * treeL1 D₀) *
            (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right hratio h2pi.le
      have hleft : (c * Real.sqrt (D₀ : ℝ)) * (2 * Real.pi) =
          (2 * Real.pi * c) * Real.sqrt (D₀ : ℝ) := by ring
      have hright : ((1 / (2 * Real.pi)) * Real.sqrt (D₀ : ℝ) * treeL1 D₀) *
            (2 * Real.pi) = treeL1 D₀ * Real.sqrt (D₀ : ℝ) := by
        field_simp [h2pi.ne']
      rw [hleft, hright] at hmul
      exact le_of_mul_le_mul_right hmul hsqrtpos
    rw [hdf, treeL1_mul_sq hD0pos hf]
    exact hkey

/-- **The Siegel residual gives square-root class-number growth.**  This is the
converse of `siegelLower_of_treeWeightedClassNumberSqrtLower`, so the bridge is
exactly the residual in class-number form. -/
theorem treeWeightedClassNumberSqrtLower_of_siegel
    (R : SiegelLowerResidual treeL1) :
    TreeWeightedClassNumberSqrtLower (R.l / (2 * Real.pi)) := by
  intro D hD
  have hDpos : 0 < D := isFundamentalDiscriminant_pos hD
  have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  have hsqrtpos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDposR
  have hwpos : 0 < treeWeight D := treeWeight_pos hDpos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hformula := treeFundamentalClassNumberFormula hD
  have hdiv : treeClassNumber D / treeWeight D =
      (1 / (2 * Real.pi)) * Real.sqrt (D : ℝ) * treeL1 D := by
    rw [hformula]
    field_simp [hwpos.ne']
  rw [hdiv]
  have hL : R.l ≤ treeL1 D :=
    R.l_one_lower D (isFrobeniusDiscriminant_of_fundamental hD)
  have hnonneg : 0 ≤ (1 / (2 * Real.pi)) * Real.sqrt (D : ℝ) := by positivity
  have hstep : (R.l / (2 * Real.pi)) * Real.sqrt (D : ℝ) ≤
      ((1 / (2 * Real.pi)) * Real.sqrt (D : ℝ)) * treeL1 D := by
    calc
      (R.l / (2 * Real.pi)) * Real.sqrt (D : ℝ) =
          ((1 / (2 * Real.pi)) * Real.sqrt (D : ℝ)) * R.l := by ring
      _ ≤ ((1 / (2 * Real.pi)) * Real.sqrt (D : ℝ)) * treeL1 D :=
        mul_le_mul_of_nonneg_left hL hnonneg
  exact hstep

/-- **The bridge is exactly the Siegel residual.**  Under the class-number
formula, square-root growth of the weighted class number is equivalent to the
existence of the uniform `L`-value bound.  No weaker exponent can replace it
(§5). -/
theorem siegelLOneLower_iff_treeWeightedClassNumberSqrtLower :
    SiegelLOneLower treeL1 ↔
      ∃ c : ℝ, 0 < c ∧ TreeWeightedClassNumberSqrtLower c := by
  constructor
  · intro hS
    obtain ⟨R⟩ := siegelLowerResidual_of_siegelLOneLower hS
    exact ⟨R.l / (2 * Real.pi),
      div_pos R.l_pos (by positivity),
      treeWeightedClassNumberSqrtLower_of_siegel R⟩
  · rintro ⟨c, hc, hbridge⟩
    exact siegelLOneLower_of_siegelLowerResidual
      (siegelLower_of_treeWeightedClassNumberSqrtLower hc hbridge)

/-- **The class-number bridge is not weaker than the residual.**  A uniform
positive lower bound for `L(1,χ_D)` is equivalent to the square-root growth of
the weighted class number. -/
theorem treeWeightedClassNumberSqrtLower_iff_siegelResidual :
    (∃ c : ℝ, 0 < c ∧ TreeWeightedClassNumberSqrtLower c) ↔
      Nonempty (SiegelLowerResidual treeL1) := by
  constructor
  · rintro ⟨c, hc, hbridge⟩
    exact ⟨siegelLower_of_treeWeightedClassNumberSqrtLower hc hbridge⟩
  · rintro ⟨R⟩
    exact ⟨R.l / (2 * Real.pi), div_pos R.l_pos (by positivity),
      treeWeightedClassNumberSqrtLower_of_siegel R⟩

/-! ## 5. The exponent threshold -/

/-- **Sub-square-root exponents are insufficient.**  For `β < 1/2`, a bound of
the shape `c D^β ≤ h(D)/w(D)` produces the `L`-value model `D^{β-1/2}`, whose
denominator `D^{1/2-β}` is unbounded; hence it admits no positive uniform lower
bound.  This is the precise sense in which the elementary (β = 0) bound has a
square-root loss. -/
theorem exponentBelowHalf_insufficient {β : ℝ} (hβ : β < 1 / 2) :
    ∃ L1 : ℤ → ℝ,
      LOneLowerWithModulus L1 (fun D => (D : ℝ) ^ (1 / 2 - β)) ∧
        ¬ SiegelLOneLower L1 := by
  have hpos : 0 < 1 / 2 - β := by linarith
  refine unboundedModulus_insufficient (fun D => (D : ℝ) ^ (1 / 2 - β)) ?_ ?_
  · intro D hD
    have hDpos : (0 : ℝ) < (D : ℝ) := by
      exact_mod_cast isFrobeniusDiscriminant_pos hD
    exact Real.rpow_pos_of_pos hDpos _
  · intro B
    obtain ⟨p, hp⟩ := exists_nat_gt (max B 0 ^ (1 / (1 / 2 - β)) + 1)
    have hp0 : 0 < p := by
      have hmax : (0 : ℝ) ≤ max B 0 := le_max_right _ _
      have hpow : (0 : ℝ) < max B 0 ^ (1 / (1 / 2 - β)) + 1 := by positivity
      have hpR : (0 : ℝ) < (p : ℝ) := lt_trans hpow hp
      exact_mod_cast hpR
    refine ⟨4 * (p : ℤ), isFrobeniusDiscriminant_four_mul p hp0, ?_⟩
    have hcast : (((4 * (p : ℤ) : ℤ) : ℝ)) = 4 * (p : ℝ) := by
      push_cast
      ring
    rw [hcast]
    have hpR : (p : ℝ) > max B 0 ^ (1 / (1 / 2 - β)) + 1 := hp
    have hbase : max B 0 < (4 * (p : ℝ)) ^ (1 / 2 - β) := by
      have hM_nonneg : (0 : ℝ) ≤ max B 0 := le_max_right B 0
      have hpM : (p : ℝ) > (max B 0) ^ (1 / (1 / 2 - β)) := by linarith
      have hpow_lt : ((max B 0) ^ (1 / (1 / 2 - β))) ^ (1 / 2 - β) <
          (p : ℝ) ^ (1 / 2 - β) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hM_nonneg _) hpM hpos
      have hM_eq : ((max B 0) ^ (1 / (1 / 2 - β))) ^ (1 / 2 - β) = max B 0 := by
        simpa [one_div] using Real.rpow_inv_rpow hM_nonneg hpos.ne'
      have hM_lt : max B 0 < (p : ℝ) ^ (1 / 2 - β) := by
        rwa [hM_eq] at hpow_lt
      have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
      have hstep : (p : ℝ) ^ (1 / 2 - β) < (4 * (p : ℝ)) ^ (1 / 2 - β) :=
        Real.rpow_lt_rpow hpR.le (by nlinarith) hpos
      exact lt_trans hM_lt hstep
    exact lt_of_le_of_lt (le_max_left _ _) hbase

/-- **The logarithmic loss is insufficient.**  The classical Brauer–Siegel
`√D/log D` class-number bound corresponds to the `1/log D` `L`-value model,
which has no constant lower bound. -/
theorem logLoss_insufficient :
    ∃ L1 : ℤ → ℝ,
      LOneLowerWithModulus L1 (fun D => Real.log ((D : ℝ) + 2)) ∧
        ¬ SiegelLOneLower L1 :=
  logModulus_insufficient

/-! ## Axiom audit (core) -/

#print axioms elementaryLOneLower_of_dirichletFormula
#print axioms treeL1_elementaryLower_at_fundamental
#print axioms treeL1_elementaryLower
#print axioms elementaryBound_eventually_below
#print axioms elementaryLOneLower_insufficient
#print axioms elementary_and_bounded_suffices
#print axioms siegelEpsilonLOneLower_of_siegelLOneLower
#print axioms siegelEpsilonLOneLower_not_imply_residual
#print axioms brauerSiegelLOneLower_not_imply_residual
#print axioms siegelLower_of_treeWeightedClassNumberSqrtLower
#print axioms treeWeightedClassNumberSqrtLower_of_siegel
#print axioms siegelLOneLower_iff_treeWeightedClassNumberSqrtLower
#print axioms treeWeightedClassNumberSqrtLower_iff_siegelResidual
#print axioms exponentBelowHalf_insufficient
#print axioms logLoss_insufficient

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

open Cogentic.RandomizedPaperEndpointWave58

/-! ## 6. The Wave-62 residual bundle and record -/

/-- **The Wave-62 class-number residual bundle.**

It is the Wave-58 bundle `OrderPicTreeResiduals` with the Siegel field replaced
by the class-number bridge `TreeWeightedClassNumberSqrtLower c`.  The elementary
square-root bound is *derived* from `h ≥ 1` and `w ≤ W` (§1), so it is not a
field.  The only class-number residual left is the square-root growth of the
weighted class number, which `siegelLOneLower_iff_treeWeightedClassNumberSqrtLower`
identifies with the Siegel residual. -/
structure ElementaryBridgeTreeResiduals where
  /-- The order class number. -/
  classNumber : ℤ → ℝ
  /-- The unit weight. -/
  weight : ℤ → ℝ
  /-- At a fundamental discriminant the order class number is the field value. -/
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
  /-- **Order-Picard input 1**: restriction is surjective. -/
  pic_restriction_surjective : OrderPicRestrictionSurjective
  /-- **Order-Picard input 2**: the relative Picard index formula. -/
  relative_pic_index : OrderRelativePicIndexFormula
  /-- The bridge constant in `c√D ≤ h(D)/w(D)`. -/
  bridgeConstant : ℝ
  /-- The bridge constant is positive. -/
  bridgeConstant_pos : 0 < bridgeConstant
  /-- **The square-root class-number bridge.** -/
  bridge : TreeWeightedClassNumberSqrtLower bridgeConstant

namespace ElementaryBridgeTreeResiduals

variable (R : ElementaryBridgeTreeResiduals)

/-- The quadratic `L`-value of the bundle. -/
noncomputable def L1 (_R : ElementaryBridgeTreeResiduals) : ℤ → ℝ := treeL1

/-- The effective weight, with the conductor product absorbed. -/
noncomputable def effectiveWeight (R : ElementaryBridgeTreeResiduals) : ℤ → ℝ :=
  effectiveWeightOf R.classNumber R.weight treeL1

/-- **The Siegel residual derived from the bridge.** -/
def siegel (R : ElementaryBridgeTreeResiduals) :
    SiegelLowerResidual treeL1 :=
  siegelLower_of_treeWeightedClassNumberSqrtLower R.bridgeConstant_pos R.bridge

/-- The derived Siegel constant is `2π` times the bridge constant. -/
theorem siegel_l (R : ElementaryBridgeTreeResiduals) :
    R.siegel.l = 2 * Real.pi * R.bridgeConstant := rfl

/-- The Wave-58 Siegel constant `(1/(2π)) l` is exactly the bridge constant. -/
theorem siegel_constant_eq (R : ElementaryBridgeTreeResiduals) :
    classNumberFormulaConstant * R.siegel.l = R.bridgeConstant := by
  rw [R.siegel_l]
  unfold classNumberFormulaConstant
  field_simp [Real.pi_ne_zero]

/-- **Convert to the Wave-58 residual bundle**, deriving the Siegel field. -/
noncomputable def toOrderPicTreeResiduals (R : ElementaryBridgeTreeResiduals) :
    OrderPicTreeResiduals where
  classNumber := R.classNumber
  weight := R.weight
  fundamental_classNumber := R.fundamental_classNumber
  fundamental_weight := R.fundamental_weight
  classNumber_eq_orderPicNumber := R.classNumber_eq_orderPicNumber
  weight_eq_orderUnitWeight := R.weight_eq_orderUnitWeight
  pic_restriction_surjective := R.pic_restriction_surjective
  relative_pic_index := R.relative_pic_index
  siegel := R.siegel

/-- The converted residual bundle has the same effective weight. -/
theorem toOrderPicTreeResiduals_effectiveWeight (R : ElementaryBridgeTreeResiduals) :
    R.toOrderPicTreeResiduals.effectiveWeight = R.effectiveWeight := rfl

/-- The converted residual bundle has the same class number. -/
theorem toOrderPicTreeResiduals_classNumber (R : ElementaryBridgeTreeResiduals) :
    R.toOrderPicTreeResiduals.classNumber = R.classNumber := rfl

/-- The derived Siegel constant of the converted bundle. -/
theorem toOrderPicTreeResiduals_siegel_l (R : ElementaryBridgeTreeResiduals) :
    R.toOrderPicTreeResiduals.siegel.l = 2 * Real.pi * R.bridgeConstant := rfl

end ElementaryBridgeTreeResiduals

/-! ## 7. The Wave-62 L27 block -/

/-- **The Wave-62 L27 block.**  It is the Wave-58 block with the residual bundle
`OrderPicTreeResiduals` replaced by `ElementaryBridgeTreeResiduals`, in which the
Siegel field is the class-number bridge and the elementary bound is derived. -/
structure Wave62L27Inputs (J : L27_1SupportInputs) where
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
  /-- The class-number residual with the Siegel field replaced by the bridge. -/
  residuals : ElementaryBridgeTreeResiduals
  /-- Nondegeneracy fraction `D(p,j) ≥ θp` on the central window. -/
  θ : ℝ
  /-- The nondegeneracy fraction is positive. -/
  θ_pos : 0 < θ
  /-- The Hasse-scale constant is below the bridge constant at scale `√θ`. -/
  kappa_le : J.κ ≤ residuals.bridgeConstant * Real.sqrt θ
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

namespace Wave62L27Inputs

variable {J : L27_1SupportInputs}

/-- **Fill the Wave-58 block**: the bridge gives the Siegel residual, and the
order-Picard data then give the Wave-58 residual bundle. -/
noncomputable def toWave58L27Inputs (W : Wave62L27Inputs J) :
    Wave58L27Inputs J where
  gcdFailCount := W.gcdFailCount
  noFac := W.noFac
  noFac_eq := W.noFac_eq
  bad_le_noFac := W.bad_le_noFac
  fullKill := W.fullKill
  cutoff := W.cutoff
  residuals := W.residuals.toOrderPicTreeResiduals
  θ := W.θ
  θ_pos := W.θ_pos
  kappa_le := by
    have hconst : classNumberFormulaConstant *
        W.residuals.toOrderPicTreeResiduals.siegel.l = W.residuals.bridgeConstant := by
      rw [ElementaryBridgeTreeResiduals.toOrderPicTreeResiduals_siegel_l]
      exact W.residuals.siegel_constant_eq
    rw [hconst]
    exact W.kappa_le
  central_trace := W.central_trace
  p_prime := W.p_prime
  waterhouse_model := by
    intro n
    simpa only [ElementaryBridgeTreeResiduals.toOrderPicTreeResiduals,
      ElementaryBridgeTreeResiduals.effectiveWeight,
      OrderPicTreeResiduals.effectiveWeight] using W.waterhouse_model n
  orderCount_dominates_raw := W.orderCount_dominates_raw
  budget := W.budget

/-- The inserted residual bundle has the chosen order class number. -/
theorem toWave58L27Inputs_residuals_classNumber (W : Wave62L27Inputs J) :
    W.toWave58L27Inputs.residuals.classNumber = W.residuals.classNumber := rfl

/-- The Siegel field of the Wave-58 transport is the derived bridge residual. -/
theorem toWave58L27Inputs_siegel (W : Wave62L27Inputs J) :
    W.toWave58L27Inputs.residuals.siegel = W.residuals.siegel := rfl

/-- **The literal `RatedLeaf` of the Wave-62 block.** -/
noncomputable def toRatedLeaf (W : Wave62L27Inputs J) : RatedLeaf :=
  W.toWave58L27Inputs.toRatedLeaf

/-- **The loss is unchanged**: it is literally the parent ECM deficit `J.loss`. -/
theorem toRatedLeaf_loss (W : Wave62L27Inputs J) (n : ℕ) :
    W.toRatedLeaf.loss n = J.loss n := rfl

/-- A genuine (nonzero) loss wherever the per-curve failure is nonzero. -/
theorem toRatedLeaf_loss_pos (W : Wave62L27Inputs J) {n : ℕ}
    (h : 0 < J.splitFail n) : 0 < W.toRatedLeaf.loss n :=
  W.toWave58L27Inputs.toRatedLeaf_loss_pos h

end Wave62L27Inputs

/-! ## 8. The Wave-62 ledger and combined record -/

/-- **The Wave-62 ledger.**  It is the Wave-58 ledger with the L27 slot supplied
by the bridge block `Wave62L27Inputs`. -/
noncomputable def wave62Slots (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_core : Wave62L27Inputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) : C5LossSlots :=
  wave58Slots line l19 l20_2 l20_4 l21 l27_data l27_core.toWave58L27Inputs l30 l34 p1

/-- **The Wave-62 ledger, term by term.**  The L27 slot is the literal ECM
deficit `J.loss`. -/
theorem wave62Slots_total_eq (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_core : Wave62L27Inputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) (n : ℕ) :
    (wave62Slots line l19 l20_2 l20_4 l21 l27_data l27_core l30 l34 p1).total n =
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
  simpa only [wave62Slots, Wave62L27Inputs.toRatedLeaf] using
    wave58Slots_total_eq line l19 l20_2 l20_4 l21 l27_data
      l27_core.toWave58L27Inputs l30 l34 p1 n

/-- **The Wave-62 L27 slot is literally the parent ECM deficit `J.loss`.** -/
theorem wave62Slots_l27_loss_eq {J : L27_1SupportInputs}
    (l27_core : Wave62L27Inputs J) (n : ℕ) :
    l27_core.toRatedLeaf.loss n = J.loss n := rfl

/-- **The Wave-62 combined residual record.**

It is the Wave-58 record with `l27_core : Wave58L27Inputs` replaced by
`Wave62L27Inputs`, whose class-number residual is the bridge rather than the
Siegel field.  All other honest data are unchanged. -/
structure PaperResidualFor62 (line : DirichletLZerosOnLine)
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
  /-- **L27 with the Siegel field replaced by the class-number bridge.** -/
  l27_core : Wave62L27Inputs l27_data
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
  /-- Adapter: the concrete C5 loss is dominated by the Wave-62 ledger. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave62Slots line l19 l20_2 l20_4 l21 l27_data l27_core
        l30 l34 p1).total n

namespace PaperResidualFor62

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **`PaperResidualFor62 → FullyDischargedInputs` directly.**  The L27 leaf is
the Wave-62 leaf (loss `J.loss`), the L30 leaf is the H.3 failure leaf, and the
L34 leaf is the Wave-57 leaf whose loss is the actual probe miss. -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor62 line K ι N χ E D) : FullyDischargedInputs E D where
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
    simpa only [wave62Slots, wave58Slots, Wave62L27Inputs.toRatedLeaf] using
      I.loss_le n hN

/-- The direct transport keeps the Wave-62 L27 leaf. -/
theorem toFullyDischargedInputs_l27
    (I : PaperResidualFor62 line K ι N χ E D) :
    I.toFullyDischargedInputs.l27_1 = I.l27_core.toRatedLeaf := rfl

/-- The direct transport keeps the Wave-57 L34 leaf. -/
theorem toFullyDischargedInputs_l34
    (I : PaperResidualFor62 line K ι N χ E D) :
    I.toFullyDischargedInputs.l34 = I.l34.ratedLeaf line := rfl

/-- **The L27 loss of the record is exactly the parent ECM deficit.** -/
theorem l27_loss_eq (I : PaperResidualFor62 line K ι N χ E D) (n : ℕ) :
    I.l27_core.toRatedLeaf.loss n = I.l27_data.loss n := rfl

/-- **The L34 loss of the record is exactly the actual probe miss.** -/
theorem l34_loss_eq (I : PaperResidualFor62 line K ι N χ E D) (n : ℕ) :
    (I.l34.ratedLeaf line).loss n = I.l34.actualMiss n :=
  I.l34.ratedLeaf_loss_eq line n

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor62 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

/-- The bridge carried by the record. -/
theorem l27_bridge (I : PaperResidualFor62 line K ι N χ E D) :
    TreeWeightedClassNumberSqrtLower I.l27_core.residuals.bridgeConstant :=
  I.l27_core.residuals.bridge

/-- **The derived Siegel residual of the record.** -/
def l27_siegel (I : PaperResidualFor62 line K ι N χ E D) :
    SiegelLowerResidual treeL1 :=
  I.l27_core.residuals.siegel

/-- **The derived `OrderPicTreeResiduals` of the record.** -/
def l27_residuals (I : PaperResidualFor62 line K ι N χ E D) :
    OrderPicTreeResiduals :=
  I.l27_core.residuals.toOrderPicTreeResiduals

/-- The two order Picard inputs of the record. -/
theorem l27_pic_inputs (I : PaperResidualFor62 line K ι N χ E D) :
    OrderPicRestrictionSurjective ∧ OrderRelativePicIndexFormula :=
  ⟨I.l27_core.residuals.pic_restriction_surjective,
    I.l27_core.residuals.relative_pic_index⟩

/-- **The elementary square-root bound is derived, not assumed.**  The record's
photograph of the elementary input is `2π/(W√D) ≤ treeL1 D`, which follows from
`h ≥ 1` and `w ≤ W` and is not one of its residual fields. -/
theorem l27_elementaryLower {W : ℝ} (hWpos : 0 < W)
    (hW : ∀ D : ℤ, IsFundamentalDiscriminant D → treeWeight D ≤ W) :
    ElementaryLOneLower treeL1 (2 * Real.pi / W) :=
  treeL1_elementaryLower hWpos hW

end PaperResidualFor62

/-! ## 9. The Wave-62 endpoint -/

/-- **Wave-62 paper endpoint.**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`
and every balanced-schedule epoch family `E` carrying a `PaperResidualFor62`
record, the kernel driver outputs a permutation of `n.primeFactorsList` with
expected serialized bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

The L27 Siegel field is replaced by the class-number square-root bridge, with the
elementary bound derived; the L27 loss is still literally `J.loss`. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave62Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor62 line K ι N χ (E s) D) →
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

/-! ## 10. Residual accounting -/

/-- The field names of `ElementaryBridgeTreeResiduals`.  There is no `siegel`
field: it is derived from `bridge`. -/
def elementaryBridgeTreeResidualFieldNames : List String :=
  ["classNumber", "weight", "fundamental_classNumber", "fundamental_weight",
   "classNumber_eq_orderPicNumber", "weight_eq_orderUnitWeight",
   "pic_restriction_surjective", "relative_pic_index",
   "bridgeConstant", "bridgeConstant_pos", "bridge"]

theorem elementaryBridgeTreeResidualFieldNames_length :
    elementaryBridgeTreeResidualFieldNames.length = 11 := rfl

/-- **`siegel` is not a field of the Wave-62 bundle.** -/
theorem elementaryBridgeTree_no_siegel :
    elementaryBridgeTreeResidualFieldNames.contains "siegel" = false := by
  decide

/-- **The bridge is a field.** -/
theorem elementaryBridgeTree_bridge_field :
    elementaryBridgeTreeResidualFieldNames.contains "bridge" = true := by
  decide

/-- **The exact Wave-62 residual list.**  It is the Wave-58 list with
`siegelLower` replaced by the class-number bridge. -/
def wave62RemainingFieldNames : List String :=
  ["zetaRH", "localCount",
   "orderPicSurjective", "orderRelativePicIndex", "classNumberSqrtBridge",
   "θ", "θ_pos",
   "kappa_le", "central_trace", "p_prime", "waterhouse_model",
   "orderCount_dominates_raw",
   "hasseSupport",
   "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
   "budgetArithmetic",
   "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"]

theorem wave62RemainingFieldNames_exact :
    wave62RemainingFieldNames =
      ["zetaRH", "localCount",
       "orderPicSurjective", "orderRelativePicIndex", "classNumberSqrtBridge",
       "θ", "θ_pos",
       "kappa_le", "central_trace", "p_prime", "waterhouse_model",
       "orderCount_dominates_raw",
       "hasseSupport",
       "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
       "budgetArithmetic",
       "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"] := rfl

theorem wave62RemainingFieldNames_length :
    wave62RemainingFieldNames.length = 29 := by
  rw [wave62RemainingFieldNames_exact]
  decide

/-- **The Wave-62 list is exactly the Wave-58 list with `siegelLower` replaced
by `classNumberSqrtBridge`.** -/
theorem wave62RemainingFieldNames_eq_wave58_replace :
    wave62RemainingFieldNames =
      wave58RemainingFieldNames.flatMap
        (fun s => if s = "siegelLower" then ["classNumberSqrtBridge"] else [s]) := by
  rw [wave58RemainingFieldNames_exact]
  decide

/-- **`siegelLower` is gone from the Wave-62 residual list.** -/
theorem wave62_no_siegelLower_residual :
    wave62RemainingFieldNames.contains "siegelLower" = false := by
  rw [wave62RemainingFieldNames_exact]
  decide

/-- **The class-number square-root bridge is present.** -/
theorem wave62_bridge_residual_present :
    wave62RemainingFieldNames.contains "classNumberSqrtBridge" = true := by
  rw [wave62RemainingFieldNames_exact]
  decide

/-- **The elementary bound is not a residual field.** -/
theorem wave62_no_elementaryBound_residual :
    wave62RemainingFieldNames.contains "elementaryBound" = false ∧
      wave62RemainingFieldNames.contains "elementarySqrtLower" = false :=
  ⟨by rw [wave62RemainingFieldNames_exact]; decide,
    by rw [wave62RemainingFieldNames_exact]; decide⟩

/-- **Every Wave-58 residual other than `siegelLower` survives.** -/
theorem wave62_contains_wave58_except_siegel :
    (wave58RemainingFieldNames.filter
        (fun s => decide (s ≠ "siegelLower"))).all
      (fun s => wave62RemainingFieldNames.contains s) = true := by
  rw [wave58RemainingFieldNames_exact]
  decide

/-- **The genuine residuals survive.** -/
theorem wave62_honest_residuals :
    wave62RemainingFieldNames.contains "zetaRH" = true ∧
      wave62RemainingFieldNames.contains "orderPicSurjective" = true ∧
      wave62RemainingFieldNames.contains "orderRelativePicIndex" = true ∧
      wave62RemainingFieldNames.contains "classNumberSqrtBridge" = true ∧
      wave62RemainingFieldNames.contains "hasseSupport" = true ∧
      wave62RemainingFieldNames.contains "l19" = true ∧
      wave62RemainingFieldNames.contains "l20_2" = true ∧
      wave62RemainingFieldNames.contains "l20_4" = true ∧
      wave62RemainingFieldNames.contains "c1" = true ∧
      wave62RemainingFieldNames.contains "c2" = true ∧
      wave62RemainingFieldNames.contains "c3" = true ∧
      wave62RemainingFieldNames.contains "c4" = true ∧
      wave62RemainingFieldNames.contains "concrete" = true ∧
      wave62RemainingFieldNames.contains "p1" = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The field names of `PaperResidualFor62` itself. -/
def wave62FieldNames : List String :=
  ["l19", "l20_2", "l20_4", "l21", "l27_data", "l27_core",
   "l30", "l34", "p1", "c1", "c2", "c3", "c4", "concrete", "concrete_eq",
   "c5Data", "loss_le"]

theorem wave62FieldNames_length : wave62FieldNames.length = 17 := rfl

/-! ## Axiom audit (Wave-62) -/

#print axioms ElementaryBridgeTreeResiduals.siegel
#print axioms ElementaryBridgeTreeResiduals.siegel_constant_eq
#print axioms ElementaryBridgeTreeResiduals.toOrderPicTreeResiduals
#print axioms Wave62L27Inputs.toWave58L27Inputs
#print axioms Wave62L27Inputs.toRatedLeaf
#print axioms Wave62L27Inputs.toRatedLeaf_loss
#print axioms wave62Slots_total_eq
#print axioms PaperResidualFor62.toFullyDischargedInputs
#print axioms PaperResidualFor62.l27_loss_eq
#print axioms PaperResidualFor62.l27_elementaryLower
#print axioms serialized_assembled_balancedEnvelopeInfimum_from_wave62Inputs
#print axioms wave62RemainingFieldNames_exact
#print axioms wave62RemainingFieldNames_length
#print axioms wave62RemainingFieldNames_eq_wave58_replace
#print axioms wave62_no_siegelLower_residual
#print axioms wave62_bridge_residual_present
end

end Cogentic.RandomizedL27SiegelElementary
