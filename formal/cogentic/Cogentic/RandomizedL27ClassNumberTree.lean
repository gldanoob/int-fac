import Cogentic.RandomizedL27HurwitzDefined
import Cogentic.RandomizedL27QuadraticField
import GroundTheory.GlobalFields.AnalyticClassNumber.Quadratic
import GroundTheory.GlobalFields.AnalyticClassNumber.QuadraticConductor

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

/-!
# L27: discharging the maximal-order realization with the `tree` class-number theory

`Cogentic.RandomizedL27ClassNumberFormula` isolated the maximal-order input

`FundamentalOrderRealization classNumber weight L1`

and `Cogentic.RandomizedL27HurwitzDefined` reduced the whole L27 class-number side
to it together with the conductor-product bound and Siegel's lower bound.

The pinned `tree` package proves the analytic class-number formula for imaginary
quadratic fields:

* `GroundTheory.Global.Quadratic.dedekindZeta_eq_mul`:
  `ζ_K(s) = ζ(s) L(s, χ_K)` for `Re s > 1`;
* `GroundTheory.Global.Quadratic.LFunction_kronecker_one`:
  `L(1, χ_K) = res_{s=1} ζ_K`;
* `GroundTheory.Global.Quadratic.classNumber_eq_of_discr_neg`:
  `h(K) = w(K) √|disc| L(1, χ_K) / (2π)` for `disc K < 0`;
* `GroundTheory.Global.Quadratic.places_of_discr_neg`:
  `r₁ = 0`, `r₂ = 1` for negative discriminant.

This file uses those theorems to prove, for the concrete field
`K_D = AdjoinRoot (X² + D) = ℚ(√-D)`,

* `Algebra.IsQuadraticExtension ℚ K_D` for `D > 0`;
* `DedekindZetaResidueIsQuadraticL treeL1`, with
  `treeL1 D = (L (kronecker K_D) 1).re`;
* `FundamentalOrderFieldRealization treeClassNumber treeWeight`;
* hence `FundamentalOrderRealization treeClassNumber treeWeight treeL1`.

The only point where the tree API needs an extra argument is the comparison of
the Kronecker characters of two quadratic fields with the same discriminant.
The tree proves `kroneckerChar K p = legendreSym p (disc K)` at every odd prime
`p`; Dirichlet's theorem in arithmetic progressions
(`Nat.forall_exists_prime_gt_and_eq_mod`) upgrades this to equality of the full
Dirichlet characters.  No class-number formula and no unproved input is used.

Finally the residual bundle `TreeResiduals` keeps exactly the two remaining
class-number residuals (conductor product and Siegel) and is converted to
`HurwitzDefinedResiduals` by filling the maximal-order field with the theorem
above.  The corresponding Wave-46 record therefore has one residual fewer than
Wave-45.

No `sorry`, `admit`, `axiom`, or `native_decide` is used.
-/

namespace Cogentic.RandomizedL27ClassNumberTree

open NumberField
open scoped Real
open Cogentic.RandomizedL27ClassNumberFormula
open Cogentic.RandomizedL27HurwitzDefined

noncomputable section

/-! ## 1. The quadratic-extension instance for `ℚ(√-D)` -/

/-- `AdjoinRoot (X² + D)` is a quadratic extension of `ℚ` for `D > 0`. -/
instance imaginaryQuadraticField_isQuadraticExtension (D : ℤ)
    [Fact (Irreducible (QuadPoly D))] :
    Algebra.IsQuadraticExtension ℚ (ImaginaryQuadraticField D) :=
  ⟨Cogentic.RandomizedL27ClassNumberFormula.finrank_eq_two (D := D)⟩

/-! ## 2. The canonical functions on `ℤ` -/

/-- The class number of the concrete field `ℚ(√-D)`, extended by `0` at `D ≤ 0`. -/
noncomputable def treeClassNumber (D : ℤ) : ℝ :=
  if h : 0 < D then
    letI : Fact (Irreducible (QuadPoly D)) := ⟨irreducible_quadraticPoly h⟩
    (NumberField.classNumber (ImaginaryQuadraticField D) : ℝ)
  else 0

/-- The unit torsion order of the concrete field `ℚ(√-D)`, extended by `0` at
`D ≤ 0`. -/
noncomputable def treeWeight (D : ℤ) : ℝ :=
  if h : 0 < D then
    letI : Fact (Irreducible (QuadPoly D)) := ⟨irreducible_quadraticPoly h⟩
    (NumberField.Units.torsionOrder (ImaginaryQuadraticField D) : ℝ)
  else 0

/-- The quadratic `L`-value `L(1, χ_D)`, read off from the concrete field
`ℚ(√-D)`.  This is the `L1` of the maximal-order realization. -/
noncomputable def treeL1 (D : ℤ) : ℝ :=
  if h : 0 < D then
    letI : Fact (Irreducible (QuadPoly D)) := ⟨irreducible_quadraticPoly h⟩
    (DirichletCharacter.LFunction
      (GroundTheory.Global.Quadratic.kronecker (ImaginaryQuadraticField D)) 1).re
  else 0

@[simp]
theorem treeClassNumber_of_pos {D : ℤ} (hD : 0 < D) :
    treeClassNumber D =
      letI : Fact (Irreducible (QuadPoly D)) := ⟨irreducible_quadraticPoly hD⟩
      (NumberField.classNumber (ImaginaryQuadraticField D) : ℝ) := by
  unfold treeClassNumber
  rw [dif_pos hD]

@[simp]
theorem treeWeight_of_pos {D : ℤ} (hD : 0 < D) :
    treeWeight D =
      letI : Fact (Irreducible (QuadPoly D)) := ⟨irreducible_quadraticPoly hD⟩
      (NumberField.Units.torsionOrder (ImaginaryQuadraticField D) : ℝ) := by
  unfold treeWeight
  rw [dif_pos hD]

@[simp]
theorem treeL1_of_pos {D : ℤ} (hD : 0 < D) :
    treeL1 D =
      letI : Fact (Irreducible (QuadPoly D)) := ⟨irreducible_quadraticPoly hD⟩
      (DirichletCharacter.LFunction
        (GroundTheory.Global.Quadratic.kronecker (ImaginaryQuadraticField D)) 1).re := by
  unfold treeL1
  rw [dif_pos hD]

/-- The tree zeta factorization specialized to the concrete field `ℚ(√-D)`:
`ζ_{ℚ(√-D)}(s) = ζ(s) L(s, χ_D)` for `Re s > 1`. -/
theorem treeDedekindZeta_eq_mul {D : ℤ} (hD : 0 < D) {s : ℂ} (hs : 1 < s.re) :
    letI : Fact (Irreducible (QuadPoly D)) := ⟨irreducible_quadraticPoly hD⟩
    NumberField.dedekindZeta (ImaginaryQuadraticField D) s =
      riemannZeta s *
        DirichletCharacter.LFunction
          (GroundTheory.Global.Quadratic.kronecker
            (ImaginaryQuadraticField D)) s := by
  letI : Fact (Irreducible (QuadPoly D)) := ⟨irreducible_quadraticPoly hD⟩
  exact GroundTheory.Global.Quadratic.dedekindZeta_eq_mul
    (ImaginaryQuadraticField D) hs

/-! ## 3. The Kronecker character depends only on the discriminant -/

/-- **The Kronecker characters of two quadratic fields with the same
discriminant agree**, after transporting the level.  The proof evaluates both
characters at an odd prime in the residue class of an arbitrary unit, using
Dirichlet's theorem on primes in arithmetic progressions. -/
theorem kroneckerChar_changeLevel_eq_of_discr_eq
    {K L : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field L] [NumberField L] [Algebra.IsQuadraticExtension ℚ L]
    (hdisc : NumberField.discr K = NumberField.discr L)
    (hlev : (NumberField.discr K).natAbs = (NumberField.discr L).natAbs) :
    DirichletCharacter.changeLevel (dvd_of_eq hlev)
        (GroundTheory.Global.Quadratic.kroneckerChar K) =
      GroundTheory.Global.Quadratic.kroneckerChar L := by
  classical
  have hN : (NumberField.discr L).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero L)
  haveI : NeZero (NumberField.discr L).natAbs := ⟨hN⟩
  apply MulChar.ext
  intro a
  -- Approximate the unit `a` by an odd prime.
  obtain ⟨p, hpgt, hpp, hpa⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := (NumberField.discr L).natAbs)
      a.isUnit (2 * (NumberField.discr L).natAbs)
  have hp2 : p ≠ 2 := by
    have hNpos : 0 < (NumberField.discr L).natAbs := Nat.pos_of_ne_zero hN
    omega
  haveI : Fact p.Prime := ⟨hpp⟩
  -- The evaluation of the extended character at `a`.
  have hchange :
      (DirichletCharacter.changeLevel (dvd_of_eq hlev)
        (GroundTheory.Global.Quadratic.kroneckerChar K)) a =
        GroundTheory.Global.Quadratic.kroneckerChar K
          (ZMod.cast (a : ZMod (NumberField.discr L).natAbs)) :=
    DirichletCharacter.changeLevel_eq_cast_of_dvd
      (χ := GroundTheory.Global.Quadratic.kroneckerChar K) (dvd_of_eq hlev) a
  rw [hchange]
  have hcast : ZMod.cast (a : ZMod (NumberField.discr L).natAbs) =
      (p : ZMod (NumberField.discr K).natAbs) := by
    rw [← hpa]
    exact ZMod.cast_natCast (dvd_of_eq hlev) p
  rw [hcast]
  rw [GroundTheory.Global.Quadratic.kroneckerChar_apply_prime K p hp2]
  rw [← hpa]
  rw [GroundTheory.Global.Quadratic.kroneckerChar_apply_prime L p hp2]
  rw [hdisc]

/-- **The Kronecker `L`-functions of two quadratic fields with the same
discriminant agree.** -/
theorem LFunction_kronecker_eq_of_discr_eq
    {K L : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field L] [NumberField L] [Algebra.IsQuadraticExtension ℚ L]
    (hdisc : NumberField.discr K = NumberField.discr L) (s : ℂ) :
    DirichletCharacter.LFunction
        (GroundTheory.Global.Quadratic.kronecker K) s =
      DirichletCharacter.LFunction
        (GroundTheory.Global.Quadratic.kronecker L) s := by
  have hlev : (NumberField.discr K).natAbs = (NumberField.discr L).natAbs := by
    rw [hdisc]
  have hchar := kroneckerChar_changeLevel_eq_of_discr_eq hdisc hlev
  calc
    DirichletCharacter.LFunction
        (GroundTheory.Global.Quadratic.kronecker K) s
        = DirichletCharacter.LFunction
            (GroundTheory.Global.Quadratic.kroneckerChar K) s :=
          (GroundTheory.Global.Quadratic.LFunction_kroneckerChar K s).symm
    _ = DirichletCharacter.LFunction
          (DirichletCharacter.changeLevel (dvd_of_eq hlev)
            (GroundTheory.Global.Quadratic.kroneckerChar K)) s :=
          (GroundTheory.Global.Quadratic.LFunction_changeLevel_of_eq
            hlev (GroundTheory.Global.Quadratic.kroneckerChar K) s).symm
    _ = DirichletCharacter.LFunction
          (GroundTheory.Global.Quadratic.kroneckerChar L) s := by rw [hchar]
    _ = DirichletCharacter.LFunction
          (GroundTheory.Global.Quadratic.kronecker L) s :=
          GroundTheory.Global.Quadratic.LFunction_kroneckerChar L s

/-! ## 4. The residue is the quadratic `L`-value -/

/-- **Discharge of `DedekindZetaResidueIsQuadraticL`.**  For every imaginary
quadratic field with the standard invariants, the Dedekind-zeta residue at `1`
is the real part of `L(1, χ_D)` computed in the concrete model field `ℚ(√-D)`.

The proof is exactly the tree identity `res = L(1, χ_K)` together with the
discriminant comparison of the Kronecker characters above. -/
theorem dedekindZetaResidueIsQuadraticL_tree :
    DedekindZetaResidueIsQuadraticL treeL1 := by
  intro D K hK hN hD hdisc hreal hcomplex hreg
  letI := hK
  letI := hN
  have hDpos : 0 < D := isFundamentalDiscriminant_pos hD
  -- A number field with `r₁ = 0` and `r₂ = 1` has degree two.
  have hfin : Module.finrank ℚ K = 2 := by
    have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    rw [hreal, hcomplex] at h
    norm_num at h
    exact h.symm
  letI : Algebra.IsQuadraticExtension ℚ K := ⟨hfin⟩
  letI : Fact (Irreducible (QuadPoly D)) := ⟨irreducible_quadraticPoly hDpos⟩
  have hdisc₀ : NumberField.discr (ImaginaryQuadraticField D) = -D :=
    discr_of_fundamental hD
  have hdisc_eq : NumberField.discr K =
      NumberField.discr (ImaginaryQuadraticField D) := by
    rw [hdisc, hdisc₀]
  have hLF := LFunction_kronecker_eq_of_discr_eq hdisc_eq (1 : ℂ)
  have htree : treeL1 D =
      NumberField.dedekindZeta_residue (ImaginaryQuadraticField D) := by
    unfold treeL1
    rw [dif_pos hDpos]
    rw [GroundTheory.Global.Quadratic.LFunction_kronecker_one]
    simp
  have hresC : (NumberField.dedekindZeta_residue K : ℂ) = (treeL1 D : ℂ) := by
    rw [htree]
    calc
      (NumberField.dedekindZeta_residue K : ℂ)
          = DirichletCharacter.LFunction
              (GroundTheory.Global.Quadratic.kronecker K) 1 :=
            (GroundTheory.Global.Quadratic.LFunction_kronecker_one K).symm
      _ = DirichletCharacter.LFunction
            (GroundTheory.Global.Quadratic.kronecker
              (ImaginaryQuadraticField D)) 1 := hLF
      _ = (NumberField.dedekindZeta_residue
            (ImaginaryQuadraticField D) : ℂ) :=
            GroundTheory.Global.Quadratic.LFunction_kronecker_one
              (ImaginaryQuadraticField D)
  exact Complex.ofReal_injective hresC

/-! ## 5. The maximal-order field realization -/

/-- **Discharge of `FundamentalOrderFieldRealization`.**  The concrete field
`ℚ(√-D)` has discriminant `-D`, the chosen class number and weight, the
imaginary-quadratic signature, and regulator `1`. -/
theorem fundamentalOrderFieldRealization_tree :
    FundamentalOrderFieldRealization treeClassNumber treeWeight := by
  intro D hD
  have hDpos : 0 < D := isFundamentalDiscriminant_pos hD
  letI : Fact (Irreducible (QuadPoly D)) := ⟨irreducible_quadraticPoly hDpos⟩
  have hdisc : NumberField.discr (ImaginaryQuadraticField D) = -D :=
    discr_of_fundamental hD
  have hneg : NumberField.discr (ImaginaryQuadraticField D) < 0 := by
    rw [hdisc]
    omega
  obtain ⟨hreal, hcomplex⟩ :=
    GroundTheory.Global.Quadratic.places_of_discr_neg
      (ImaginaryQuadraticField D) hneg
  have hreg : NumberField.Units.regulator (ImaginaryQuadraticField D) = 1 :=
    GroundTheory.Global.Quadratic.regulator_eq_one_of_card_eq_one
      (by rw [hreal, hcomplex])
  refine ⟨ImaginaryQuadraticField D, inferInstance, inferInstance,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hdisc
  · rw [treeClassNumber_of_pos hDpos]
  · rw [treeWeight_of_pos hDpos]
  · exact hreal
  · exact hcomplex
  · exact hreg

/-- **Discharge of the maximal-order realization**, combining the geometric
field realization with the residue identification. -/
theorem fundamentalOrderRealization_tree :
    FundamentalOrderRealization treeClassNumber treeWeight treeL1 :=
  ⟨fundamentalOrderFieldRealization_tree, dedekindZetaResidueIsQuadraticL_tree⟩

/-! ## 6. Cross-checks with the tree class-number formula -/

/-- The tree formula for the class number of the concrete field `ℚ(√-D)`, in
the exact shape of `classNumber_eq_of_discr_neg`.  This records that the chosen
`treeClassNumber`/`treeWeight`/`treeL1` are the three factors of that theorem. -/
theorem treeClassNumber_eq_of_discr_neg {D : ℤ} (hD : IsFundamentalDiscriminant D) :
    letI : Fact (Irreducible (QuadPoly D)) :=
      ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
    (NumberField.classNumber (ImaginaryQuadraticField D) : ℂ) =
      (NumberField.Units.torsionOrder (ImaginaryQuadraticField D) : ℂ) *
        Real.sqrt |(NumberField.discr (ImaginaryQuadraticField D) : ℝ)| *
        DirichletCharacter.LFunction
          (GroundTheory.Global.Quadratic.kronecker
            (ImaginaryQuadraticField D)) 1 / (2 * π) := by
  letI : Fact (Irreducible (QuadPoly D)) :=
    ⟨irreducible_quadraticPoly (isFundamentalDiscriminant_pos hD)⟩
  have hdisc : NumberField.discr (ImaginaryQuadraticField D) = -D :=
    discr_of_fundamental hD
  have hneg : NumberField.discr (ImaginaryQuadraticField D) < 0 := by
    rw [hdisc]
    linarith [isFundamentalDiscriminant_pos hD]
  exact GroundTheory.Global.Quadratic.classNumber_eq_of_discr_neg
    (ImaginaryQuadraticField D) hneg

/-- The Dirichlet formula at a fundamental discriminant, obtained *without*
assuming it: it is a consequence of the discharged realization. -/
theorem treeFundamentalClassNumberFormula {D : ℤ}
    (hD : IsFundamentalDiscriminant D) :
    treeClassNumber D =
      (treeWeight D / (2 * Real.pi)) * Real.sqrt (D : ℝ) * treeL1 D :=
  fundamentalDirichletClassNumberFormula fundamentalOrderRealization_tree D hD

/-! ## 7. The reduced residual bundle and the Wave-46 record -/

/-- **The class-number residuals after the tree discharge.**  Only the
conductor-product bound and the Siegel lower bound remain; the maximal-order
realization is proved above. -/
structure TreeResiduals where
  /-- The conductor-product bound and the positivity of the orders. -/
  conductor : ConductorProductResidual treeClassNumber treeWeight treeL1
  /-- The uniform Siegel lower bound. -/
  siegel : SiegelLowerResidual treeL1

namespace TreeResiduals

/-- The class number carried by the tree residuals. -/
def classNumber (_R : TreeResiduals) : ℤ → ℝ := treeClassNumber

/-- The unit weight carried by the tree residuals. -/
def weight (_R : TreeResiduals) : ℤ → ℝ := treeWeight

/-- The quadratic `L`-value carried by the tree residuals. -/
def L1 (_R : TreeResiduals) : ℤ → ℝ := treeL1

/-- The effective weight, with the conductor product absorbed. -/
noncomputable def effectiveWeight (R : TreeResiduals) : ℤ → ℝ :=
  effectiveWeightOf treeClassNumber treeWeight treeL1

/-- **Feed the proved maximal-order realization into `HurwitzDefinedResiduals`.** -/
noncomputable def toHurwitzDefinedResiduals (R : TreeResiduals) :
    HurwitzDefinedResiduals where
  classNumber := treeClassNumber
  weight := treeWeight
  L1 := treeL1
  fundamentalOrderRealization := fundamentalOrderRealization_tree
  conductor := R.conductor
  siegel := R.siegel

@[simp]
theorem toHurwitzDefinedResiduals_classNumber (R : TreeResiduals) :
    R.toHurwitzDefinedResiduals.classNumber = treeClassNumber := rfl

@[simp]
theorem toHurwitzDefinedResiduals_fundamentalOrderRealization (R : TreeResiduals) :
    R.toHurwitzDefinedResiduals.fundamentalOrderRealization =
      fundamentalOrderRealization_tree := rfl

end TreeResiduals

section Wave46

open Cogentic.RandomizedL27ClassNumber
open Cogentic.RandomizedL27GcdModel
open Cogentic.RandomizedL27Hurwitz
open Cogentic.RandomizedL27KillData
open Cogentic.RandomizedL27Scale
open Cogentic.RandomizedL27Siegel
open Cogentic.RandomizedL27StageOne
open Cogentic.RandomizedL27Stratification
open Cogentic.RandomizedL27Waterhouse
open Cogentic.RandomizedL27Weighted
open Cogentic.RandomizedL27_1
open Cogentic.RandomizedPaperEndpointWave41
open Cogentic.RandomizedPaperEndpointWave44
open Cogentic.RandomizedPaperEndpointWave45

/-- **The Wave-46 L27 block.**  It is the Wave-45 defined block with the
maximal-order residual `fundamentalOrderRealization` replaced by the residual
bundle `TreeResiduals`, which no longer contains it. -/
structure Wave46L27DefinedInputs (J : L27_1SupportInputs) where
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
  /-- The two remaining class-number residuals. -/
  residuals : TreeResiduals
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
    (hurwitzDefined residuals.toHurwitzDefinedResiduals.classNumber
      residuals.toHurwitzDefinedResiduals.effectiveWeight)
  /-- The abstract order count dominates the raw finite curve count. -/
  orderCount_dominates_raw : ∀ n j,
    rawCurveOrderCount J.p p_prime n j ≤ J.orderCount n j
  /-- The `j`-line fibre count. -/
  fiber : JLineFiberInput J.p J.orderCount J.orderTop
  /-- The target prime exceeds the two removed small primes. -/
  p_ge_four : ∀ n, 4 ≤ J.p n
  /-- The explicit curve-count and cofactor budget parameters. -/
  budget : L27BudgetSupportInputs J

namespace Wave46L27DefinedInputs

variable {J : L27_1SupportInputs}

/-- **Fill the Wave-45 defined block.**  The only new step is
`TreeResiduals.toHurwitzDefinedResiduals`, which inserts the proved maximal-order
realization. -/
noncomputable def toWave45L27DefinedInputs (W : Wave46L27DefinedInputs J) :
    Wave45L27DefinedInputs J where
  gcdFailCount := W.gcdFailCount
  noFac := W.noFac
  noFac_eq := W.noFac_eq
  bad_le_noFac := W.bad_le_noFac
  fullKill := W.fullKill
  cutoff := W.cutoff
  residuals := W.residuals.toHurwitzDefinedResiduals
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

/-- The inserted residual bundle has the tree functions. -/
theorem toWave45L27DefinedInputs_residuals_classNumber
    (W : Wave46L27DefinedInputs J) :
    W.toWave45L27DefinedInputs.residuals.classNumber = treeClassNumber := rfl

/-- The filled Wave-45 block has the definitional Hurwitz class number. -/
theorem toWave45L27DefinedInputs_hurwitz (W : Wave46L27DefinedInputs J) :
    W.toWave45L27DefinedInputs.toWave44L27Inputs.hurwitz =
      hurwitzDefined W.residuals.toHurwitzDefinedResiduals.classNumber
        W.residuals.toHurwitzDefinedResiduals.effectiveWeight := rfl

/-- The Hurwitz lower bound carried by the Wave-46 block. -/
theorem hurwitzFormulaLower (W : Wave46L27DefinedInputs J) :
    HurwitzClassNumberFormulaLower
      W.toWave45L27DefinedInputs.toWave44L27Inputs.hurwitz
      W.toWave45L27DefinedInputs.toWave44L27Inputs.L1
      classNumberFormulaConstant :=
  W.toWave45L27DefinedInputs.hurwitzFormulaLower

end Wave46L27DefinedInputs

/-- **The exact residual list of the Wave-46 defined variant.**  It is the
Wave-45 defined list with `fundamentalOrderRealization` removed. -/
def wave46RemainingFieldNames : List String :=
  wave45DefinedRemainingFieldNames.filter
    (fun s => decide (s ≠ "fundamentalOrderRealization"))

theorem wave46RemainingFieldNames_exact :
    wave46RemainingFieldNames =
      ["zetaRH", "localCount", "hbuchstab", "hparity",
       "conductorProduct", "siegelLower", "θ", "θ_pos",
       "kappa_le", "central_trace", "p_prime", "waterhouse_model",
       "orderCount_dominates_raw", "fiber", "p_ge_four",
       "hasseSupport",
       "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
       "budgetArithmetic",
       "factorization", "cheb", "rangeArithmetic",
       "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"] := by
  decide

theorem wave46RemainingFieldNames_length : wave46RemainingFieldNames.length = 35 := by
  decide

/-- **The maximal-order residual is gone.** -/
theorem wave46_no_fundamentalOrderRealization :
    wave46RemainingFieldNames.contains "fundamentalOrderRealization" = false := by
  decide

/-- The only class-number residual entries left are the conductor product and
Siegel's lower bound. -/
theorem wave46_classNumber_residuals :
    wave46RemainingFieldNames.contains "conductorProduct" = true ∧
      wave46RemainingFieldNames.contains "siegelLower" = true :=
  ⟨by decide, by decide⟩

/-- **The exact class-number residual list after the tree discharge.** -/
def wave46ClassNumberResidualNames : List String :=
  ["conductorProduct", "siegelLower"]

theorem wave46ClassNumberResidualNames_exact :
    wave46ClassNumberResidualNames = ["conductorProduct", "siegelLower"] := rfl

end Wave46

/-! ## Axiom audit -/

#print axioms imaginaryQuadraticField_isQuadraticExtension
#print axioms treeDedekindZeta_eq_mul
#print axioms kroneckerChar_changeLevel_eq_of_discr_eq
#print axioms LFunction_kronecker_eq_of_discr_eq
#print axioms dedekindZetaResidueIsQuadraticL_tree
#print axioms fundamentalOrderFieldRealization_tree
#print axioms fundamentalOrderRealization_tree
#print axioms treeClassNumber_eq_of_discr_neg
#print axioms treeFundamentalClassNumberFormula
#print axioms TreeResiduals.toHurwitzDefinedResiduals
#print axioms Wave46L27DefinedInputs.toWave45L27DefinedInputs
#print axioms Wave46L27DefinedInputs.hurwitzFormulaLower
#print axioms wave46RemainingFieldNames_exact

end

end Cogentic.RandomizedL27ClassNumberTree
