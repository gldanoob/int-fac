import Mathlib
import Development.AutomorphicArithmetic.DedekindLFunctions.LandauTheorems.ZeroFreeOfRpowWindow
import Cogentic.RandomizedL34ChebError
import Cogentic.RandomizedL34ClassicalRegion

/-!
# L34: the tree's Landau/rpow-window criterion is conditional and fixed-width

The pinned `tree` package's Landau criterion has two forms.

* `Deduction.LandauZeroFreeCriterion j`
  (`Development/AutomorphicArithmetic/DedekindLFunctions/LandauZeroFreeCriterion.lean`)
  is a `def` (a `Prop`), not a theorem.  It says that if the explicit-formula
  ramp sum `GmLevel j` satisfies the eventual bound `GmLevel j y ≤ y^θ`, then
  there is no zero of `ζ` or of an even character modulo `2^(j+2)` with real
  part above `θ`.

* `Deduction.zeroFree_of_rpow_window`
  (`LandauTheorems/ZeroFreeOfRpowWindow.lean`) is the same implication for a
  `CharFamily F`: an `rpow`-window growth hypothesis on `Gm F` (restated below
  as `RpowWindowHyp`) implies `Deduction.ZeroFree F θ`.

Neither statement proves its growth hypothesis.  The growth hypothesis is a
quantitative bound on the prime/ramp sum; deriving it is at least as hard as a
zero-free region.  The only route in the tree to a bound on `Gm` is
`UpperTheory.Comparison₂.core_gm`, which itself consumes the paper's
`CoreAtH`/`EAtH` Artin inputs; there is no unconditional producer.  The related
`HasWindows` predicate is alternatively supplied by the hypotheses `FormB`,
`ChebyshevInequalityAtWindowScale`, etc. of
`Formalism/SharpRestriction/.../TotientGaloisClasses/Window.lean`.

The other tree analytic input relevant to L34,
`GroundTheory.Global.HeckeCharacter.isBoundedUnder_norm_primeSum`
(`GroundTheory/GlobalFields/TateThesis/PrimeSumBounded.lean`), is only a
qualitative `IsBoundedUnder` statement for the prime sum as `s → 1⁺`.  It gives
neither a zero-free region nor a cumulative count; `Cogentic.RandomizedL34ChebError`
already proves that it cannot imply `LeadingErrorBound`.

Even if the growth hypothesis were granted, the conclusion is a **fixed-width**
half-plane `ZeroFree F θ` for one fixed `θ`, for a **fixed finite family**
(`CharFamily` has `[Fintype ι]`).  It is not the height-dependent classical
region

`Re s > 1 - c / log (|Im s| + 2)`, `c > 0`,

that a Perron argument is usually stated for.  Section 3 proves the exact
logical relation: a fixed half-plane at `θ` implies the classical region with
constant `c` exactly when `θ ≤ 1 - c / log 2`.  For every fixed `θ < 1` and
every larger positive `c`, it does not (Theorem
`fixedHalfPlane_implies_classicalRegion_iff` and `fixedWidth_not_uniform`).
Thus the fixed-width conclusion cannot be substituted for a classical-region
input with a prescribed larger constant; in particular, the constant produced
from one `θ` is at most `(1 - θ) log 2`
(Theorem `familyClassicalRegion_of_rpowWindow_maxConstant`).

Section 4 records the finite-family issue concretely: the empty family satisfies
the `rpow` hypothesis and the criterion for every `θ`, so the implication is
family-relative and can be vacuous.

Section 5 connects this to L34.  `LeadingErrorBound (1/2) ...` is exactly
`EffectiveCharacterSumBound` for the residual sequence
`count - mainOf liX liBeta0` (Theorem `leadingErrorBound_iff_residualSum`).
The smallest missing zero-free input is isolated as
`UniformExplicitZeroFreeRegion`: one positive classical constant working for all
levels of the L34 family.  Even that region is not by itself the cumulative
bound; the Perron/partial-summation output is a separate analytic input, which
is the `cumulative` field of `L34AnalyticInput`.  Theorem
`not_any_prop_implies_characterSumBound` proves that no proposition whatsoever
(hence no zero-free statement) can imply the cumulative bound for an arbitrary
sequence `S`; the bound must be produced for the actual character count.

No `sorry`, `admit`, `axiom`, or `native_decide` is used.  Nothing here asserts
a zero-free region, the L34 error term, or GRH.
-/

namespace Cogentic.RandomizedL34ZeroFreeError

open Filter Real
open Cogentic.RandomizedL34Analytic
open Cogentic.RandomizedL34ChebotarevTree
open Cogentic.RandomizedL34ChebotarevSides
open Cogentic.RandomizedL34ChebError
open Cogentic.RandomizedL34ClassicalRegion
open Cogentic.RandomizedL34ZeroFree

noncomputable section

/-! ## 1. The criterion, quoted exactly -/

/-- The unproved `rpow`-window growth hypothesis consumed by
`Deduction.zeroFree_of_rpow_window`.  It is a pointwise upper bound on the
finite-family ramp sum `Gm` on multiplicative windows, not a zero-free
statement. -/
def RpowWindowHyp (F : Deduction.CharFamily) (θ δ C : ℝ) : Prop :=
  ∀ Y₀ : ℝ, ∃ Y : ℝ, Y₀ ≤ Y ∧
    ∀ y ∈ Set.Icc Y (Y ^ (1 + δ)), Deduction.Gm F y ≤ C * y ^ θ

/-- Exact restatement of `Deduction.zeroFree_of_rpow_window`: the zero-free
conclusion is conditional on `RpowWindowHyp`. -/
theorem zeroFree_of_rpowWindow (F : Deduction.CharFamily) {θ δ C : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hδ : 0 < δ)
    (h : RpowWindowHyp F θ δ C) :
    Deduction.ZeroFree F θ :=
  Deduction.zeroFree_of_rpow_window F hθ0 hθ1 hδ h

/-- The conclusion is a fixed-width half-plane: one fixed `θ`, with no
dependence on `|Im s|`. -/
def FixedWidthZeroFree (F : Deduction.CharFamily) (θ : ℝ) : Prop :=
  Deduction.ZeroFree F θ

/-- `FixedWidthZeroFree` is definitionally the tree's `ZeroFree`. -/
theorem fixedWidthZeroFree_iff (F : Deduction.CharFamily) (θ : ℝ) :
    FixedWidthZeroFree F θ ↔ Deduction.ZeroFree F θ :=
  Iff.rfl

/-! ## 2. The level criterion is a definition, not a theorem -/

/-- The premise of the level criterion is an eventual power bound on
`GmLevel`, which is not proved anywhere in the tree. -/
def GmLevelWindowHyp (j : ℕ) (θ : ℝ) : Prop :=
  ∃ y0 : ℝ, ∀ y ≥ y0, Deduction.GmLevel j y ≤ y ^ θ

/-- The level criterion unfolds exactly to its growth hypothesis. -/
theorem landauZeroFreeCriterion_iff (j : ℕ) :
    Deduction.LandauZeroFreeCriterion j ↔
      ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ y0 : ℝ,
        (∀ y ≥ y0, Deduction.GmLevel j y ≤ y ^ θ) →
          Deduction.ZeroFreeAbove j θ :=
  Iff.rfl

/-- Applying the level criterion consumes `GmLevelWindowHyp`; nothing in the
tree supplies that premise. -/
theorem landauZeroFreeCriterion_of_window (j : ℕ)
    (h : Deduction.LandauZeroFreeCriterion j) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hW : GmLevelWindowHyp j θ) :
    Deduction.ZeroFreeAbove j θ := by
  obtain ⟨y0, hy0⟩ := hW
  exact h θ hθ0 hθ1 y0 hy0

/-! ## 3. Fixed width versus the classical height-dependent region -/

/-- A strict fixed-width half-plane for an arbitrary complex function. -/
def FixedHalfPlane (f : ℂ → ℂ) (θ : ℝ) : Prop :=
  ∀ s : ℂ, θ < s.re → f s ≠ 0

/-- **The fixed-width conclusion does not imply the classical region for large
constants.**  If `1 - c / log 2 < θ`, the function `z ↦ z - (θ - ε)` has no
zero above `θ`, but it has a zero at real part `θ - ε` and height `0`, which
the classical region with constant `c` excludes. -/
theorem exists_fixedHalfPlane_not_classicalRegion {θ c : ℝ}
    (hcl : 1 - c / Real.log 2 < θ) :
    ∃ f : ℂ → ℂ, FixedHalfPlane f θ ∧ ¬ ClassicalZeroFreeRegion f c := by
  have hpos : 0 < θ - (1 - c / Real.log 2) := by linarith
  let ε : ℝ := (θ - (1 - c / Real.log 2)) / 2
  have hεpos : 0 < ε := by dsimp [ε]; linarith
  have hεlt : ε < θ - (1 - c / Real.log 2) := by dsimp [ε]; linarith
  let z : ℂ := ⟨θ - ε, 0⟩
  refine ⟨fun w => w - z, ?_, ?_⟩
  · intro s hs hzero
    have hsz : s = z := sub_eq_zero.mp hzero
    have hzre : z.re = θ - ε := rfl
    rw [hsz] at hs
    rw [hzre] at hs
    linarith
  · intro hreg
    have hzre : z.re = θ - ε := rfl
    have hzim : z.im = 0 := rfl
    have hlt : 1 - c / Real.log (|z.im| + 2) < z.re := by
      rw [hzim, hzre]
      norm_num
      linarith
    exact (hreg z hlt) (sub_self z)

/-- **Exact dichotomy.**  For `c ≥ 0`, a fixed-width half-plane at `θ` implies
the classical region with constant `c` if and only if `θ ≤ 1 - c / log 2`.
The forward direction is the counterexample above; the reverse direction is
the monotonicity `log (|Im s| + 2) ≥ log 2`. -/
theorem fixedHalfPlane_implies_classicalRegion_iff {θ c : ℝ} (hc : 0 ≤ c) :
    (∀ f : ℂ → ℂ, FixedHalfPlane f θ → ClassicalZeroFreeRegion f c) ↔
      θ ≤ 1 - c / Real.log 2 := by
  constructor
  · intro h
    by_contra hnot
    have hlt : 1 - c / Real.log 2 < θ := not_le.mp hnot
    obtain ⟨f, hf, hnc⟩ :=
      exists_fixedHalfPlane_not_classicalRegion (θ := θ) (c := c) hlt
    exact hnc (h f hf)
  · intro hsmall f hf s hs
    apply hf
    have hlog : 0 < Real.log (|s.im| + 2) := by
      apply Real.log_pos
      have := abs_nonneg s.im
      linarith
    have hlog2 : Real.log 2 ≤ Real.log (|s.im| + 2) := by
      apply Real.log_le_log (by norm_num)
      have := abs_nonneg s.im
      linarith
    have hquot : c / Real.log (|s.im| + 2) ≤ c / Real.log 2 :=
      div_le_div_of_nonneg_left hc (Real.log_pos (by norm_num)) hlog2
    linarith

/-- **No fixed width works for all positive constants.**  For every `θ < 1`
there is a positive `c` for which the fixed-width half-plane at `θ` fails to
imply the classical region with constant `c`.  Consequently a single
fixed-width output cannot be the vertical-uniform zero-free region needed by a
Perron argument. -/
theorem fixedWidth_not_uniform (θ : ℝ) (hθ : θ < 1) :
    ∃ c : ℝ, 0 < c ∧
      ¬ (∀ f : ℂ → ℂ, FixedHalfPlane f θ → ClassicalZeroFreeRegion f c) := by
  have hgap : 0 < 1 - θ := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprod : 0 < (1 - θ) * Real.log 2 := mul_pos hgap hlog2
  refine ⟨(1 - θ) * Real.log 2 + 1, by linarith, ?_⟩
  rw [fixedHalfPlane_implies_classicalRegion_iff (by linarith)]
  -- Need `1 - c / log 2 < θ`.
  have hc : 1 - ((1 - θ) * Real.log 2 + 1) / Real.log 2 < θ := by
    field_simp [hlog2.ne']
    linarith
  exact not_le.mpr hc

/-! ## 4. The finite-family issue is real: an empty family satisfies the
criterion vacuously -/

/-- The `CharFamily` with no characters.  Its ramp sum is identically zero, so
the `rpow` window hypothesis is immediate. -/
@[reducible] def emptyFamily : Deduction.CharFamily where
  ι := Fin 0
  N := fun i => nomatch i
  χ := fun i => nomatch i
  a := fun i => nomatch i
  a_pos := fun i => nomatch i
  adm := fun i => nomatch i
  nz := fun i => nomatch i

/-- The empty family's ramp sum vanishes. -/
theorem gm_emptyFamily (y : ℝ) : Deduction.Gm emptyFamily y = 0 := by
  rw [Deduction.Gm]
  simp [emptyFamily]

/-- The empty family satisfies the growth hypothesis for every `θ`, `δ`. -/
theorem rpowWindowHyp_emptyFamily (θ δ : ℝ) :
    RpowWindowHyp emptyFamily θ δ 1 := by
  intro Y₀
  refine ⟨max Y₀ 1, le_max_left _ _, ?_⟩
  intro y hy
  rw [gm_emptyFamily]
  have hy1 : 1 ≤ y := le_trans (le_max_right _ _) hy.1
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  simpa using Real.rpow_nonneg hy0.le θ

/-- The criterion then produces `ZeroFree emptyFamily θ` for every `θ ∈ (0,1)`
with no arithmetic input at all.  This is a concrete witness that the theorem
is family-relative: it cannot be a uniform zero-free statement about the
characters used by L34. -/
theorem zeroFree_emptyFamily_of_rpowWindow (θ δ : ℝ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hδ : 0 < δ) :
    Deduction.ZeroFree emptyFamily θ :=
  zeroFree_of_rpowWindow emptyFamily hθ0 hθ1 hδ
    (rpowWindowHyp_emptyFamily θ δ)

/-! ## 5. The L34 residual and the smallest missing input -/

/-- The classical height-dependent region for a finite family, pointwise in
the characters.  This is the smallest zero-free input that a Perron argument
can consume uniformly in height. -/
def FamilyClassicalRegion (F : Deduction.CharFamily) (c : ℝ) : Prop :=
  ∀ i s, 1 - c / Real.log (|s.im| + 2) < s.re →
    DirichletCharacter.LFunction (F.χ i) s ≠ 0

/-- `FamilyClassicalRegion` is the pointwise `ClassicalZeroFreeRegion`. -/
theorem familyClassicalRegion_iff (F : Deduction.CharFamily) (c : ℝ) :
    FamilyClassicalRegion F c ↔
      ∀ i, ClassicalZeroFreeRegion
        (fun s => DirichletCharacter.LFunction (F.χ i) s) c :=
  Iff.rfl

/-- **The exact positive range of the tree criterion.**  If the `rpow` window
hypothesis holds at `θ` and the target constant satisfies
`θ ≤ 1 - c / log 2`, then the tree criterion does give the classical region
with constant `c`.  Since `θ < 1`, this only covers constants up to
`(1 - θ) log 2`; it is not a uniform region with a prescribed positive
constant. -/
theorem familyClassicalRegion_of_rpowWindow_of_smallConstant
    (F : Deduction.CharFamily) {θ δ C c : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hδ : 0 < δ)
    (h : RpowWindowHyp F θ δ C) (hc : 0 ≤ c)
    (hsmall : θ ≤ 1 - c / Real.log 2) :
    FamilyClassicalRegion F c := by
  intro i s hs
  exact (fixedHalfPlane_implies_classicalRegion_iff (θ := θ) (c := c) hc).mpr
    hsmall (fun w => DirichletCharacter.LFunction (F.χ i) w)
    (fun w hw => zeroFree_of_rpowWindow F hθ0 hθ1 hδ h i w hw) s hs

/-- **The largest classical constant obtainable from one fixed-width θ.**  If
the `rpow` window hypothesis holds at `θ < 1`, the tree criterion gives the
classical region with constant `(1 - θ) log 2`.  By
`fixedWidth_not_uniform`, no larger constant follows from the fixed-width
statement alone.  Since the tree proves no `RpowWindowHyp` for any `θ < 1`,
this is still conditional. -/
theorem familyClassicalRegion_of_rpowWindow_maxConstant
    (F : Deduction.CharFamily) {θ δ C : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hδ : 0 < δ)
    (h : RpowWindowHyp F θ δ C) :
    FamilyClassicalRegion F ((1 - θ) * Real.log 2) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hc : 0 ≤ (1 - θ) * Real.log 2 :=
    mul_nonneg (by linarith) (Real.log_pos (by norm_num)).le
  refine familyClassicalRegion_of_rpowWindow_of_smallConstant F hθ0 hθ1 hδ h hc ?_
  have hdiv : (1 - θ) * Real.log 2 / Real.log 2 = 1 - θ := by
    field_simp [hlog2]
  rw [hdiv]
  linarith

/-- **The smallest missing zero-free input for L34.**  One positive classical
constant must work for every level/family in the sequence, uniformly in the
conductor.  The tree's criterion is per-family and only fixed-width. -/
def UniformExplicitZeroFreeRegion (F : ℕ → Deduction.CharFamily) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n, FamilyClassicalRegion (F n) c

/-- The residual sequence whose cumulative bound is equivalent to the L34
error. -/
def residualSum (count liX liBeta0 : ℕ → ℝ) : ℕ → ℝ :=
  fun n => count n - mainOf liX liBeta0 n

/-- **`LeadingErrorBound` is exactly a cumulative bound on the residual
sequence.**  This is the `ChebError` equivalence, written in the notation of
this file. -/
theorem leadingErrorBound_iff_residualSum
    {C cZ : ℝ} {x degree count liX liBeta0 : ℕ → ℝ} :
    LeadingErrorBound (1 / 2) C cZ x degree count liX liBeta0 ↔
      EffectiveCharacterSumBound C cZ x degree
        (residualSum count liX liBeta0) := by
  change LeadingErrorBound (1 / 2) C cZ x degree count liX liBeta0 ↔
    EffectiveCharacterSumBound C cZ x degree
      (fun n => count n - mainOf liX liBeta0 n)
  exact Cogentic.RandomizedL34ChebError.leadingErrorBound_iff_characterSumBound

/-- The cumulative bound gives `LeadingErrorBound` at the same constants. -/
theorem leadingErrorBound_of_residualSum
    {C cZ : ℝ} {x degree count liX liBeta0 : ℕ → ℝ}
    (h : EffectiveCharacterSumBound C cZ x degree
      (residualSum count liX liBeta0)) :
    LeadingErrorBound (1 / 2) C cZ x degree count liX liBeta0 :=
  (leadingErrorBound_iff_residualSum).mpr h

/-- **The packaged L34 analytic input.**  It contains the uniform classical
region and the Perron/partial-summation output as separate fields, because the
second is not a formal consequence of the first in the tree (or in this
repository).  The `cumulative` field is the exact `EffectiveCharacterSumBound`
needed by `LeadingErrorBound`. -/
structure L34AnalyticInput (F : ℕ → Deduction.CharFamily) (C cZ : ℝ)
    (x degree count liX liBeta0 : ℕ → ℝ) : Prop where
  /-- The missing height-uniform zero-free region. -/
  zeroFree : UniformExplicitZeroFreeRegion F
  /-- The error constant is positive. -/
  C_pos : 0 < C
  /-- The error exponent is positive. -/
  cZ_pos : 0 < cZ
  /-- The Perron/Tauberian cumulative character-sum bound. -/
  cumulative : EffectiveCharacterSumBound C cZ x degree
    (residualSum count liX liBeta0)

/-- **The packaged input implies the L34 residual.**  This shows that the two
fields of `L34AnalyticInput` are sufficient; the tree supplies neither. -/
theorem L34AnalyticInput.toResidual
    {F : ℕ → Deduction.CharFamily} {C cZ : ℝ}
    {x degree count liX liBeta0 : ℕ → ℝ}
    (h : L34AnalyticInput F C cZ x degree count liX liBeta0) :
    ChebotarevResidualInput C cZ x degree count liX liBeta0 := by
  have hc := h.cumulative
  change EffectiveCharacterSumBound C cZ x degree
    (fun n => count n - mainOf liX liBeta0 n) at hc
  exact (Cogentic.RandomizedL34ChebError.residual_iff_characterSumBound).mpr
    ⟨h.C_pos, h.cZ_pos, hc⟩

/-- **No proposition can imply the cumulative bound for an arbitrary `S`.**
In particular, no zero-free statement—however strong—can by itself replace the
Perron/partial-summation step.  The count `S = 2`, `x = 1`, `degree = 1` beats
the envelope `1` at every index. -/
theorem exists_failing_effectiveCharacterSumBound :
    ∃ (C cZ : ℝ) (x degree S : ℕ → ℝ),
      0 < C ∧ 0 < cZ ∧ ¬ EffectiveCharacterSumBound C cZ x degree S := by
  refine ⟨1, 1, (fun _ => 1), (fun _ => 1), (fun _ => 2),
    one_pos, one_pos, ?_⟩
  intro h
  have h0 := h 0
  norm_num [EffectiveCharacterSumBound, lagariasOdlyzkoError] at h0

/-- **The missing bridge is genuinely additional.**  For every proposition `D`
(hence for the tree's conditional zero-free conclusion), there are data for
which `D` holds but the cumulative bound fails.  Thus zero-freeness alone does
not produce `EffectiveCharacterSumBound`; the latter must be proved for the
actual character count by Perron/partial summation. -/
theorem not_any_prop_implies_characterSumBound (D : Prop) (hD : D) :
    ¬ (∀ (C cZ : ℝ) (x degree S : ℕ → ℝ),
        D → EffectiveCharacterSumBound C cZ x degree S) := by
  intro h
  obtain ⟨C, cZ, x, degree, S, hC, hcZ, hfail⟩ :=
    exists_failing_effectiveCharacterSumBound
  exact hfail (h C cZ x degree S hD)

/-! ## Axiom audit -/

#check RpowWindowHyp
#check zeroFree_of_rpowWindow
#check landauZeroFreeCriterion_of_window
#check exists_fixedHalfPlane_not_classicalRegion
#check fixedHalfPlane_implies_classicalRegion_iff
#check fixedWidth_not_uniform
#check zeroFree_emptyFamily_of_rpowWindow
#check familyClassicalRegion_of_rpowWindow_of_smallConstant
#check familyClassicalRegion_of_rpowWindow_maxConstant
#check leadingErrorBound_iff_residualSum
#check L34AnalyticInput.toResidual
#check not_any_prop_implies_characterSumBound

#print axioms zeroFree_of_rpowWindow
#print axioms landauZeroFreeCriterion_of_window
#print axioms exists_fixedHalfPlane_not_classicalRegion
#print axioms fixedHalfPlane_implies_classicalRegion_iff
#print axioms fixedWidth_not_uniform
#print axioms zeroFree_emptyFamily_of_rpowWindow
#print axioms exists_failing_effectiveCharacterSumBound
#print axioms familyClassicalRegion_of_rpowWindow_of_smallConstant
#print axioms familyClassicalRegion_of_rpowWindow_maxConstant
#print axioms leadingErrorBound_iff_residualSum
#print axioms L34AnalyticInput.toResidual
#print axioms not_any_prop_implies_characterSumBound

end
end Cogentic.RandomizedL34ZeroFreeError
