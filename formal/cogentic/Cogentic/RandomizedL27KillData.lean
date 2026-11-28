import Cogentic.RandomizedL27KillBudgetFinish
import Cogentic.RandomizedL27Fiber
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.ZMod.Basic

/-!
# L27 kill data: what the Wave-40 residual fields really are

`Cogentic.RandomizedL27KillBudgetFinish` reduces the L27.1 kill law to eight
`Wave40L27Inputs` fields, six of which are kill-law data:

* `gcdFail_eq` — the singular-curve probability is exactly `1 / p`;
* `noFactorData` — the no-factor curve count at the `p²` scale;
* `scalarM` — the stage-one scalar;
* `success_ge_killed` — the killed-point mass lies in the success mass;
* `scalarCover` — every stage-one-smooth order divides the stage-one scalar;
* `cutoff` — the stage-one cutoff satisfies `e ≤ y`.

This file determines which of those fields are already implied by the concrete
curve and group-law data in the tree, and isolates the rest.

The concrete S0–S9 epoch records (`RandomizedConcreteEpoch`,
`RandomizedConcreteC1`) specify the public solver, transcripts and stage costs;
they contain no field relating to `p`, the singular fraction, the curve orders,
or the stage-one scalar.  They therefore cannot discharge any of the fields
below.  The concrete content used here is instead the curve model
(`singularCurveCount`, `singularCurveTotal`, `PaperNoFactorCurveCount`), the
group law (`curveOrder`, `Affine.Point`), and the finite abelian group structure
(`ZMod j`, `IsAddCyclic`, `AddMonoid.exponent`).

## 1. The singular-curve count

The tree's concrete singular-fibre model is `singularCurveTotal p n = p n ^ 2`
(all pairs `(a, b)` of the short Weierstrass model) and
`singularCurveCount p n = p n` (the discriminant locus `4a³ + 27b² = 0`), with
`singularCurveCount_fraction` proving that the exact fraction is `1 / p`.

We show that `gcdFail_eq` is *exactly* the statement that the gcd-exit
probability is this concrete fraction (`gcdFail_eq_iff_singularFraction`).  It is
**not** a consequence of the stored `GCDExitBound` field of `L27_1Inputs`, which
only records the upper bound `gcdFail ≤ 1 / p` and containment; the
half-fraction witnesses the strictness (`gcdExitBound_not_forces_eq`).  Hence the
geometric count identity remains the exact input.

## 2. The no-factor curve count

`noFactorData` is the structure `PaperNoFactorCurveCount`, with four fields.  We
prove that the `noFac_le_total` field is *derived* from nonnegativity of
`success`, so the exact remaining input is only the count `noFac`, the
probability identity `1 - success = noFac / p²`, and the containment
`p ≤ noFac` of all singular curves (`noFactorCurveCountOfCounts`,
`noFactorData_iff_counts`).  From those the success cap
`success ≤ 1 - 1/p` is rederived (`success_le_one_sub_inv_of_noFactorData`).

## 3. The killed mass and `success_ge_killed`

Under the scalar cover the killed point mass is *literally* the smooth point
mass (`killedPointMass_scalarCovers`).  Therefore `success_ge_killed` is exactly
the log-free full-kill statement

`FullKillMass I : ∀ n, smoothPointMass I n ≤ success n * CT n`

(`success_ge_killed_iff_fullKill`).  It implies the stored stage-one bound
`SF / log y ≤ success` as soon as `e ≤ y` (`stageOneSuccess_of_fullKill`), but the
converse fails: `stageOneBound_not_imp_fullKill` exhibits numbers for which the
stored bound holds and full kill does not.  So `success_ge_killed` is the genuine
log-free mass-containment input.

## 4. The scalar cover from the group law

The stage-one scalar need not be assumed at all: with
`stageOneScalar I n = (⌊w n⌋)!`, every smooth order (which satisfies
`j ≤ w n` by `L27_1Inputs.smooth_bound`) divides the scalar
(`smooth_order_dvd_stageOneScalar`).  This removes both `scalarM` and
`scalarCover` from the residual list.

We also record the precise group-theoretic meaning.  For a finite cyclic
additive group `G`, a scalar kills every element iff the group order divides it
(`dvd_card_of_forall_nsmul_eq_zero`).  Applying this to `ZMod j`, which is
cyclic of order `j`, gives the exact characterization

`scalarCover ↔ ∀ j, M kills every point of ZMod j`

(`scalarCover_iff_forall_kills_zmod`).  Merely knowing that the *exponent*
divides the scalar is not enough: the Klein four group `(Z/2)²` is killed by the
scalar `2` (so its exponent divides `2`) while its order `4` does not divide `2`
(`exponent_divisibility_insufficient`).  Thus the cyclic/order-divisibility
hypothesis is exactly what the group law contributes.

## 5. The cutoff

Given the budget equality `y = exp (scale)`, the cutoff `e ≤ y` is exactly
`1 ≤ scale` (`cutoff_iff_scale_ge_one`).  It is strictly stronger than the
interface field `1 < y` (`cutoff_not_of_y_gt_one`), so it remains an explicit
arithmetic residual.

## 6. The reduced bundle

`Wave40KillData I` collects exactly

* `gcdFailCount` — the singular-fibre fraction identity;
* `noFac`, `noFac_eq`, `bad_le_noFac` — the no-factor count data;
* `fullKill` — the log-free killed/success containment;
* `cutoff`.

`Wave40KillData.toWave40` fills the remaining Wave-40 fields: `scalarM` is the
explicit factorial, `scalarCover` and `success_ge_killed` are derived, and the
Waterhouse and budget bundles are passed through.  All downstream Wave-40
conclusions (`killLaw`, `kill_mass`, `stageOneSuccess`, `reduction`,
`toStageOneFinish`) therefore apply unchanged.  Conversely, `ofWave40` recovers
the reduced data from any Wave-40 block, so the two presentations carry the same
kill-law content.  The residual field names are recorded in
`wave40KillDataFieldNames` (six entries; in particular neither `scalarM` nor
`scalarCover` occurs).

No `sorry`, `admit`, `axiom`, or `native_decide` is used; no count, probability,
class number or error is set to zero.
-/

set_option linter.unusedVariables false
set_option linter.style.haveILetI false

noncomputable section

namespace Cogentic.RandomizedL27KillData

open Filter Real
open scoped BigOperators
open Cogentic.RandomizedL27_1
open Cogentic.RandomizedL27_1Sub
open Cogentic.RandomizedL27Analytic
open Cogentic.RandomizedL27BudgetArithmetic
open Cogentic.RandomizedL27Deuring
open Cogentic.RandomizedL27Fiber
open Cogentic.RandomizedL27GcdModel
open Cogentic.RandomizedL27KillBudgetFinish
open Cogentic.RandomizedL27KillLaw
open Cogentic.RandomizedL27StageOne
open Cogentic.RandomizedL27StageOneFinish
open Cogentic.RandomizedL27Waterhouse
open Cogentic.RandomizedOneThirdAsymptotic
open Cogentic.RandomizedPaperLeafStatements

/-! ## 1. The singular-curve count and `gcdFail_eq` -/

/-- The concrete singular-curve fraction `#singular / #total = p / p²`. -/
def singularCurveFraction (p : ℕ → ℕ) (n : ℕ) : ℝ :=
  (singularCurveCount p n : ℝ) / (singularCurveTotal p n : ℝ)

/-- The concrete singular-fibre fraction is exactly `1 / p`. -/
theorem singularCurveFraction_eq_inv (p : ℕ → ℕ) (hp : ∀ n, 0 < p n) (n : ℕ) :
    singularCurveFraction p n = 1 / (p n : ℝ) := by
  simpa [singularCurveFraction] using singularCurveCount_fraction p hp n

/-- **`gcdFail_eq` from the concrete singular-fibre count.**  If the bad
gcd-exit probability is the fraction of singular short-Weierstrass curves among
all `p²` coefficient pairs, then it is exactly `1 / p`. -/
theorem gcdFail_eq_of_singularFraction {I : L27_1Inputs}
    (h : ∀ n, I.gcdFail n = singularCurveFraction I.p n) :
    ∀ n, I.gcdFail n = 1 / (I.p n : ℝ) :=
  fun n => (h n).trans (singularCurveFraction_eq_inv I.p I.p_pos n)

/-- Conversely, `gcdFail = 1/p` says exactly that the gcd-exit probability is the
singular-curve fraction. -/
theorem singularFraction_of_gcdFail_eq {I : L27_1Inputs}
    (h : ∀ n, I.gcdFail n = 1 / (I.p n : ℝ)) :
    ∀ n, I.gcdFail n = singularCurveFraction I.p n :=
  fun n => (h n).trans (singularCurveFraction_eq_inv I.p I.p_pos n).symm

/-- **The exact content of `gcdFail_eq`**: the gcd-exit probability is the
concrete singular-curve fraction. -/
theorem gcdFail_eq_iff_singularFraction {I : L27_1Inputs} :
    (∀ n, I.gcdFail n = 1 / (I.p n : ℝ)) ↔
      ∀ n, I.gcdFail n = singularCurveFraction I.p n :=
  ⟨singularFraction_of_gcdFail_eq, gcdFail_eq_of_singularFraction⟩

/-- **The equality is strictly stronger than the stored gcd-exit bundle.**  The
`GCDExitBound` field of `L27_1Inputs` only gives `0 ≤ gcdFail`,
`gcdFail ≤ 1 / p` and containment in the no-factor event.  The half-fraction
`g = 1/(2p)` satisfies all three with the constant no-factor probability `1`, yet
fails the equality.  Hence the singular-fibre count is a genuine residual, not a
formal consequence of the abstract gcd-exit bundle. -/
theorem gcdExitBound_not_forces_eq (p : ℕ → ℕ) (hp : ∀ n, 1 < p n) :
    ∃ g noFactor : ℕ → ℝ,
      GCDExitBound p g noFactor ∧ ¬ ∀ n, g n = 1 / (p n : ℝ) := by
  refine ⟨fun n => 1 / (2 * (p n : ℝ)), fun _ => 1, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro n
      positivity
    · intro n
      have hp0 : (0 : ℝ) < (p n : ℝ) := by
        exact_mod_cast (lt_trans Nat.zero_lt_one (hp n))
      have hle : (p n : ℝ) ≤ 2 * (p n : ℝ) := by linarith
      exact one_div_le_one_div_of_le hp0 hle
    · intro n
      have hp2 : (2 : ℝ) ≤ (p n : ℝ) := by
        have hn1 := hp n
        have hn : 2 ≤ p n := by omega
        exact_mod_cast hn
      have h2 : (1 : ℝ) ≤ 2 * (p n : ℝ) := by linarith
      calc
        1 / (2 * (p n : ℝ)) ≤ 1 / (1 : ℝ) :=
          one_div_le_one_div_of_le (by norm_num) h2
        _ = 1 := by norm_num
  · intro h
    have hp0 : (0 : ℝ) < (p 0 : ℝ) := by
      exact_mod_cast (lt_trans Nat.zero_lt_one (hp 0))
    have h0 := h 0
    field_simp [hp0.ne'] at h0
    linarith

/-- The concrete gcd-exit model of `L27GCDModel` from the singular fraction and
the no-factor count data. -/
def gcdExitModelOfCounts {I : L27_1Inputs}
    (hgf : ∀ n, I.gcdFail n = singularCurveFraction I.p n)
    (D : PaperNoFactorCurveCount I.p (fun n => 1 - I.success n)) :
    GCDExitCurveModel I.p I.gcdFail (fun n => 1 - I.success n) :=
  paperGCDModelOfL27 I (gcdFail_eq_of_singularFraction hgf) D

/-- The bundled gcd-exit bound from the singular fraction and the count data. -/
theorem gcdExitBound_of_counts {I : L27_1Inputs}
    (hgf : ∀ n, I.gcdFail n = singularCurveFraction I.p n)
    (D : PaperNoFactorCurveCount I.p (fun n => 1 - I.success n)) :
    GCDExitBound I.p I.gcdFail (fun n => 1 - I.success n) :=
  (gcdExitModelOfCounts hgf D).bound I.p_pos

/-! ## 2. The no-factor curve count -/

/-- **The no-factor curve data from the smaller count input.**  The field
`noFac_le_total` is not an independent assumption: it follows from
`success ≥ 0`, which is itself a consequence of the stored stage-one bound. -/
def noFactorCurveCountOfCounts {I : L27_1Inputs}
    (noFac : ℕ → ℕ)
    (hnoFac : ∀ n, 1 - I.success n =
      (noFac n : ℝ) / (singularCurveTotal I.p n : ℝ))
    (hbad : ∀ n, singularCurveCount I.p n ≤ noFac n) :
    PaperNoFactorCurveCount I.p (fun n => 1 - I.success n) where
  noFac := noFac
  noFac_eq := hnoFac
  bad_le_noFac := hbad
  noFac_le_total := by
    intro n
    have hT : (0 : ℝ) < (singularCurveTotal I.p n : ℝ) :=
      PaperNoFactorCurveCount.total_pos I.p_pos n
    have hs : 0 ≤ I.success n := success_nonneg I n
    have hle : 1 - I.success n ≤ 1 := by linarith
    rw [hnoFac n, div_le_one hT] at hle
    exact_mod_cast hle

/-- **The exact reduced form of `noFactorData`.**  A `PaperNoFactorCurveCount`
is the same data as a count `noFac`, the probability identity with `1 - success`
and the containment of the `p` singular curves. -/
theorem noFactorData_iff_counts (I : L27_1Inputs) :
    (∃ noFac : ℕ → ℕ,
        (∀ n, 1 - I.success n =
          (noFac n : ℝ) / (singularCurveTotal I.p n : ℝ)) ∧
          (∀ n, singularCurveCount I.p n ≤ noFac n)) ↔
      Nonempty (PaperNoFactorCurveCount I.p (fun n => 1 - I.success n)) := by
  constructor
  · rintro ⟨noFac, hfac, hbad⟩
    exact ⟨noFactorCurveCountOfCounts noFac hfac hbad⟩
  · rintro ⟨D⟩
    exact ⟨D.noFac, D.noFac_eq, D.bad_le_noFac⟩

/-- **The success cap from the no-factor count alone.**  The no-factor event
contains the singular fraction `1/p`, so `success ≤ 1 - 1/p`.  This is the
`L27KillLawInputs.success_le_one_sub_inv` statement with the kill-law bundle
replaced by its no-factor count component. -/
theorem success_le_one_sub_inv_of_noFactorData {I : L27_1Inputs}
    (D : PaperNoFactorCurveCount I.p (fun n => 1 - I.success n)) (n : ℕ) :
    I.success n ≤ 1 - 1 / (I.p n : ℝ) := by
  have h : 1 / (I.p n : ℝ) ≤ 1 - I.success n :=
    PaperNoFactorCurveCount.inv_le D I.p_pos n
  linarith

/-! ## 3. The killed-point mass and `success_ge_killed` -/

/-- The log-free full-kill statement: the whole smooth-curve point mass lies in
the success mass.  This is the content of `success_ge_killed` after the scalar
cover has replaced the killed mass by the smooth mass. -/
def FullKillMass (I : L27_1Inputs) : Prop :=
  ∀ n, smoothPointMass I n ≤ I.success n * I.CT n

/-- **`success_ge_killed` is exactly the log-free full-kill statement** once the
stage-one scalar covers every smooth order. -/
theorem success_ge_killed_iff_fullKill {I : L27_1Inputs} (M : ℕ → ℕ)
    (hcover : ∀ n j, I.smooth n j = true → j ∣ M n) :
    (∀ n,
        killedPointMass I (fun n j => scalarKillCount (M n) j) n ≤
          I.success n * I.CT n) ↔
      FullKillMass I := by
  constructor
  · intro h n
    rw [← killedPointMass_scalarCovers I M hcover n]
    exact h n
  · intro h n
    rw [killedPointMass_scalarCovers I M hcover n]
    exact h n

/-- `success_ge_killed` from the log-free full-kill statement. -/
theorem success_ge_killed_of_fullKill {I : L27_1Inputs} (M : ℕ → ℕ)
    (hcover : ∀ n j, I.smooth n j = true → j ∣ M n)
    (h : FullKillMass I) :
    ∀ n,
      killedPointMass I (fun n j => scalarKillCount (M n) j) n ≤
        I.success n * I.CT n :=
  (success_ge_killed_iff_fullKill M hcover).mpr h

/-- The log-free full-kill statement from `success_ge_killed`. -/
theorem fullKill_of_success_ge_killed {I : L27_1Inputs} (M : ℕ → ℕ)
    (hcover : ∀ n j, I.smooth n j = true → j ∣ M n)
    (h : ∀ n,
      killedPointMass I (fun n j => scalarKillCount (M n) j) n ≤
        I.success n * I.CT n) :
    FullKillMass I :=
  (success_ge_killed_iff_fullKill M hcover).mp h

/-- **The full-kill mass implies the stored stage-one bound.**  It gives
`SC ≤ success · CT`, and the cutoff `e ≤ y` multiplies the right-hand side by
`log y ≥ 1`.  This is the route by which `success_ge_killed` produces
`StageOneSuccess`. -/
theorem stageOneSuccess_of_fullKill {I : L27_1Inputs}
    (horder : ∀ n j, I.smooth n j = true → 0 < j)
    (h : FullKillMass I) (hcutoff : StageOneCutoffExpOne I.y) :
    StageOneSuccess (smoothFraction I.smooth I.orderCount I.orderTop) I.y I.success := by
  have hkills : StageOneSmoothKillsAll I.SC I.CT I.success :=
    stageOneSmoothKillsAll_of_pointMass I horder h
  have hmult : StageOneSmoothMultiplicative I.SC I.CT I.y I.success :=
    stageOneSmoothMultiplicative_of_killsAll hkills
      (stageOneCutoffLogGeOne_of_expOne hcutoff)
  exact stageOneSuccess_of_multiplicative hmult

/-- **Full kill is strictly stronger than the stored stage-one estimate.**  The
numbers `SC = 1`, `CT = 1`, smooth point mass `2`, `success = 1/2`,
`log y = 2` satisfy the stored bound `SC / CT / log y ≤ success` but violate the
full-kill inequality.  Hence `success_ge_killed` cannot be derived from
`I.stage_one`. -/
theorem stageOneBound_not_imp_fullKill :
    ∃ (SC CT SP success logy : ℝ),
      0 < CT ∧ 1 < logy ∧ 0 ≤ success ∧ SC ≤ SP ∧
        SC / CT / logy ≤ success ∧ ¬ SP ≤ success * CT := by
  refine ⟨1, 1, 2, 1 / 2, 2, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-! ## 4. The scalar cover: an explicit scalar and the group law -/

/-- **The explicit stage-one scalar**: the factorial of the integer part of the
stage-one power bound `w`.  This is a concrete multiple of every integer below
the power bound, in the spirit of the paper's `lcm (1, …, y)`. -/
def stageOneScalar (I : L27_1Inputs) (n : ℕ) : ℕ :=
  Nat.factorial (Nat.floor (I.w n))

/-- **Every smooth order divides the explicit scalar.**  A smooth order is a
positive integer at most `w n` (`L27_1Inputs.smooth_bound`), hence at most
`⌊w n⌋`, hence divides `⌊w n⌋!`. -/
theorem smooth_order_dvd_stageOneScalar {I : L27_1Inputs}
    (hpos : ∀ n j, I.smooth n j = true → 0 < j) :
    ∀ n j, I.smooth n j = true → j ∣ stageOneScalar I n := by
  intro n j hs
  have hj : j ≤ Nat.floor (I.w n) := Nat.le_floor (I.smooth_bound n j hs)
  simpa [stageOneScalar] using Nat.dvd_factorial (hpos n j hs) hj

/-- **The scalar cover from a multiple of the explicit scalar.**  Any scalar
divisible by `⌊w n⌋!` covers every smooth order. -/
theorem smooth_order_dvd_of_dvd_stageOneScalar {I : L27_1Inputs}
    (hpos : ∀ n j, I.smooth n j = true → 0 < j) {M : ℕ → ℕ}
    (hmul : ∀ n, stageOneScalar I n ∣ M n) :
    ∀ n j, I.smooth n j = true → j ∣ M n :=
  fun n j hs => (smooth_order_dvd_stageOneScalar hpos n j hs).trans (hmul n)

/-- **A scalar killing a finite cyclic group is a multiple of the group
order.**  In an additive cyclic group, killing every element means the exponent
divides the scalar; for a cyclic group the exponent is the order. -/
theorem dvd_card_of_forall_nsmul_eq_zero
    {G : Type*} [AddCommGroup G] [IsAddCyclic G] [Finite G]
    {M : ℕ} (h : ∀ x : G, M • x = 0) : Nat.card G ∣ M := by
  rw [← IsAddCyclic.exponent_eq_card]
  exact (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero).mpr h

/-- **The group-theoretic form of the scalar cover on a cyclic order.**  On
`ZMod j`, a scalar kills every point iff `j` divides it. -/
theorem zmod_dvd_iff_forall_nsmul_eq_zero (j M : ℕ) :
    j ∣ M ↔ ∀ x : ZMod j, M • x = 0 := by
  constructor
  · intro h x
    have h' : AddMonoid.exponent (ZMod j) ∣ M := by
      simpa [ZMod.exponent j] using h
    exact (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero).mp h' x
  · intro h
    have h' : AddMonoid.exponent (ZMod j) ∣ M :=
      (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero).mpr h
    simpa [ZMod.exponent j] using h'

/-- A scalar that kills all of `ZMod j` is a multiple of `j`. -/
theorem zmod_dvd_of_forall_nsmul_eq_zero {j M : ℕ}
    (h : ∀ x : ZMod j, M • x = 0) : j ∣ M :=
  (zmod_dvd_iff_forall_nsmul_eq_zero j M).mpr h

/-- **`scalarCover` is exactly a statement about the cyclic group of each smooth
order**: the stage-one scalar kills every point of `ZMod j`. -/
theorem scalarCover_iff_forall_kills_zmod (I : L27_1Inputs) (M : ℕ → ℕ) :
    (∀ n j, I.smooth n j = true → j ∣ M n) ↔
      ∀ n j, I.smooth n j = true → ∀ x : ZMod j, M n • x = 0 := by
  refine forall_congr' (fun n => forall_congr' (fun j => ?_))
  rw [zmod_dvd_iff_forall_nsmul_eq_zero]

/-- **`scalarCover` is exactly "the killed count is the whole order"** for the
paper's gcd killed count. -/
theorem scalarCover_iff_killedCount_eq_self (I : L27_1Inputs) (M : ℕ → ℕ) :
    (∀ n j, I.smooth n j = true → j ∣ M n) ↔
      ∀ n j, I.smooth n j = true → scalarKillCount (M n) j = j := by
  refine forall_congr' (fun n => forall_congr' (fun j => ?_))
  constructor
  · intro h hs
    exact scalarKillCount_eq_self_of_dvd (h hs)
  · intro h hs
    have hcnt := h hs
    change Nat.gcd j (M n) = j at hcnt
    exact hcnt ▸ Nat.gcd_dvd_right j (M n)

/-- **The scalar cover from a cyclic point-group model.**  If each smooth order
`j` carries a finite cyclic group of order `j` on which the stage-one scalar
kills every point, then `j` divides the scalar. -/
theorem scalarCover_of_cyclicGroupModel (I : L27_1Inputs) (M : ℕ → ℕ)
    (hpos : ∀ n j, I.smooth n j = true → 0 < j)
    (G : ∀ n j, Type*) [∀ n j, AddCommGroup (G n j)]
    [∀ n j, IsAddCyclic (G n j)]
    (hcard : ∀ n j, I.smooth n j = true → Nat.card (G n j) = j)
    (hkill : ∀ n j, I.smooth n j = true → ∀ x : G n j, M n • x = 0) :
    ∀ n j, I.smooth n j = true → j ∣ M n := by
  intro n j hs
  letI : Finite (G n j) :=
    Nat.finite_of_card_ne_zero (by rw [hcard n j hs]; exact (hpos n j hs).ne')
  rw [← hcard n j hs]
  exact dvd_card_of_forall_nsmul_eq_zero (hkill n j hs)

/-- **The concrete point-group form.**  If the point group `E(F_p)` of an
elliptic curve over `F_p` is cyclic and the stage-one scalar kills every point,
then the curve order `#E(F_p)` divides the scalar.  This is the group-law
statement in the actual curve model `CurveOver`/`curveOrder` of
`RandomizedL27Fiber`. -/
theorem curveOrder_dvd_of_forall_nsmul_eq_zero {p : ℕ} [Fact p.Prime]
    (E : CurveOver p) [IsAddCyclic (WeierstrassCurve.Affine.Point E.1)] (M : ℕ)
    (h : ∀ P : WeierstrassCurve.Affine.Point E.1, M • P = 0) :
    curveOrder E ∣ M := by
  have h' : Nat.card (WeierstrassCurve.Affine.Point E.1) ∣ M :=
    dvd_card_of_forall_nsmul_eq_zero (G := WeierstrassCurve.Affine.Point E.1) h
  simpa [curveOrder] using h'

/-- The Klein four group `(Z/2)²`, the standard non-cyclic abelian group of
order four. -/
abbrev KleinFour : Type := ZMod 2 × ZMod 2

instance : AddCommGroup KleinFour := inferInstance
instance : Fintype KleinFour := inferInstance
instance : DecidableEq KleinFour := inferInstance

/-- The scalar `2` kills every element of the Klein four group. -/
theorem kleinFour_two_nsmul (x : KleinFour) : 2 • x = 0 := by
  ext
  · exact ZModModule.char_nsmul_eq_zero 2 x.1
  · exact ZModModule.char_nsmul_eq_zero 2 x.2

/-- The Klein four group has order four. -/
theorem kleinFour_card : Nat.card KleinFour = 4 := by
  norm_num [KleinFour, Nat.card_prod, Nat.card_zmod]

/-- The exponent of the Klein four group divides `2`. -/
theorem kleinFour_exponent_dvd_two : AddMonoid.exponent KleinFour ∣ 2 :=
  (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero).mpr kleinFour_two_nsmul

/-- **Group-law divisibility alone is insufficient.**  The exponent of the Klein
four group divides `2` (the scalar `2` kills every point), yet the group order
`4` does not divide `2`.  Hence the scalar cover genuinely needs the cyclic
(or order-divisibility) hypothesis; it is not a consequence of "the exponent
divides the scalar". -/
theorem exponent_divisibility_insufficient :
    (∀ x : KleinFour, 2 • x = 0) ∧ ¬ Nat.card KleinFour ∣ 2 := by
  refine ⟨kleinFour_two_nsmul, ?_⟩
  rw [kleinFour_card]
  norm_num

/-! ## 5. The cutoff -/

/-- **The cutoff `e ≤ y` is exactly `1 ≤ scale`** when the budget sets
`y = exp (scale)`. -/
theorem cutoff_iff_scale_ge_one {I : L27_1Inputs}
    (hy : ∀ n, I.y n = paperY n) :
    StageOneCutoffExpOne I.y ↔ ∀ n, 1 ≤ scale n := by
  constructor
  · intro h n
    have hn := h n
    rw [hy n, paperY] at hn
    exact (Real.exp_le_exp).mp hn
  · intro h n
    rw [hy n, paperY]
    exact (Real.exp_le_exp).mpr (h n)

/-- **The cutoff is strictly stronger than `1 < y`.**  The constant cutoff `2`
satisfies the interface field `1 < y` but not `e ≤ y`. -/
theorem cutoff_not_of_y_gt_one :
    ∃ y : ℕ → ℝ, (∀ n, 1 < y n) ∧ ¬ StageOneCutoffExpOne y := by
  refine ⟨fun _ => 2, fun _ => by norm_num, ?_⟩
  intro h
  have h0 : Real.exp 1 ≤ 2 := h 0
  exact (not_le.mpr Real.exp_one_gt_two) h0

/-! ## 6. The reduced residual bundle and the Wave-40 constructor -/

/-- **The exact residual kill data of the Wave-40 L27 block.**  Compared with
`Wave40L27Inputs`, the stage-one scalar and its cover are not present (they are
the explicit factorial of the power bound and its proved cover), and
`success_ge_killed` is replaced by the equivalent log-free full-kill statement.
The singular probability is re-expressed through the concrete singular-curve
fraction, and the no-factor count drops its derived total bound. -/
structure Wave40KillData (I : L27_1Inputs) where
  /-- The gcd-exit probability is the concrete singular-curve fraction `p / p²`. -/
  gcdFailCount : ∀ n, I.gcdFail n = singularCurveFraction I.p n
  /-- Number of curves in the no-factor event. -/
  noFac : ℕ → ℕ
  /-- The no-factor probability is the no-factor curve fraction. -/
  noFac_eq : ∀ n, 1 - I.success n =
    (noFac n : ℝ) / (singularCurveTotal I.p n : ℝ)
  /-- Every singular curve produces no factor. -/
  bad_le_noFac : ∀ n, singularCurveCount I.p n ≤ noFac n
  /-- The log-free full-kill point mass is contained in the success mass. -/
  fullKill : FullKillMass I
  /-- The stage-one cutoff satisfies `e ≤ y`. -/
  cutoff : StageOneCutoffExpOne I.y

namespace Wave40KillData

variable {I : L27_1Inputs}

/-- The derived singular-curve probability `1/p`. -/
theorem gcdFail_eq (K : Wave40KillData I) :
    ∀ n, I.gcdFail n = 1 / (I.p n : ℝ) :=
  gcdFail_eq_of_singularFraction K.gcdFailCount

/-- The derived no-factor count data. -/
def noFactorData (K : Wave40KillData I) :
    PaperNoFactorCurveCount I.p (fun n => 1 - I.success n) :=
  noFactorCurveCountOfCounts K.noFac K.noFac_eq K.bad_le_noFac

/-- The derived success cap `success ≤ 1 - 1/p`. -/
theorem success_le_one_sub_inv (K : Wave40KillData I) (n : ℕ) :
    I.success n ≤ 1 - 1 / (I.p n : ℝ) :=
  success_le_one_sub_inv_of_noFactorData K.noFactorData n

/-- Smooth orders are positive, from the concrete Waterhouse prime bound and
Hasse's theorem. -/
theorem smoothOrderPos_of_waterhouse (W : L27WaterhouseInputs I) :
    ∀ n j, I.smooth n j = true → 0 < j :=
  fun n j hs =>
    smooth_order_pos_of_two_le I
      (fun n => by have h := W.p_ge_four n; omega) hs

/-- The scalar cover of the block, with the explicit factorial scalar. -/
theorem scalarCover (K : Wave40KillData I) (W : L27WaterhouseInputs I) :
    ∀ n j, I.smooth n j = true → j ∣ stageOneScalar I n :=
  smooth_order_dvd_stageOneScalar (smoothOrderPos_of_waterhouse (I := I) W)

/-- The derived `success_ge_killed` field at the explicit scalar. -/
theorem success_ge_killed (K : Wave40KillData I) (W : L27WaterhouseInputs I) :
    ∀ n,
      killedPointMass I (fun n j => scalarKillCount (stageOneScalar I n) j) n ≤
        I.success n * I.CT n :=
  success_ge_killed_of_fullKill (stageOneScalar I)
    (K.scalarCover W) K.fullKill

/-- The stage-one success law of the block, derived without any extra input. -/
theorem stageOneSuccess (K : Wave40KillData I) (W : L27WaterhouseInputs I) :
    StageOneSuccess (smoothFraction I.smooth I.orderCount I.orderTop) I.y
      I.success :=
  stageOneSuccess_of_fullKill (smoothOrderPos_of_waterhouse (I := I) W) K.fullKill
    K.cutoff

/-- **The Wave-40 block from the reduced kill data.**  The Waterhouse and budget
bundles are passed through; every other field is either derived above or is one
of the reduced inputs. -/
def toWave40 (K : Wave40KillData I) (W : L27WaterhouseInputs I)
    (B : L27BudgetArithmeticInputs I) : Wave40L27Inputs I where
  gcdFail_eq := K.gcdFail_eq
  noFactorData := K.noFactorData
  scalarM := stageOneScalar I
  success_ge_killed := K.success_ge_killed W
  scalarCover := K.scalarCover W
  cutoff := K.cutoff
  waterhouse := W
  budget := B

/-- **Conversely, every Wave-40 block yields the reduced kill data.**  The
gcd-exit equality is re-expressed through the concrete singular fraction, the
no-factor structure is unpacked, and `success_ge_killed` becomes the log-free
full-kill statement using the block's own scalar cover. -/
def ofWave40 (W : Wave40L27Inputs I) : Wave40KillData I where
  gcdFailCount := singularFraction_of_gcdFail_eq W.gcdFail_eq
  noFac := W.noFactorData.noFac
  noFac_eq := W.noFactorData.noFac_eq
  bad_le_noFac := W.noFactorData.bad_le_noFac
  fullKill := fullKill_of_success_ge_killed W.scalarM W.scalarCover W.success_ge_killed
  cutoff := W.cutoff

/-- The constructor uses exactly the explicit factorial scalar. -/
theorem toWave40_scalarM (K : Wave40KillData I) (W : L27WaterhouseInputs I)
    (B : L27BudgetArithmeticInputs I) :
    (K.toWave40 W B).scalarM = stageOneScalar I :=
  rfl

/-- The constructed block's kill law uses exactly the explicit scalar gcd
count. -/
theorem toWave40_killLaw_pointKill (K : Wave40KillData I)
    (W : L27WaterhouseInputs I) (B : L27BudgetArithmeticInputs I) :
    (K.toWave40 W B).killLaw.pointKill =
      (fun n j => scalarKillCount (stageOneScalar I n) j) :=
  (K.toWave40 W B).killLaw_pointKill

/-- The constructed block derives the kill mass, not assumes it. -/
theorem toWave40_kill_mass (K : Wave40KillData I) (W : L27WaterhouseInputs I)
    (B : L27BudgetArithmeticInputs I) :
    KillMassLaw I (fun n j => scalarKillCount (stageOneScalar I n) j) :=
  (K.toWave40 W B).kill_mass

/-- The constructed block's stage-one conditional bound. -/
theorem toWave40_stageOneConditional (K : Wave40KillData I)
    (W : L27WaterhouseInputs I) (B : L27BudgetArithmeticInputs I) :
    StageOneConditionalLower (fun n => I.SC n / I.CT n) I.success
      (conditionalSuccess I (fun n j => scalarKillCount (stageOneScalar I n) j))
      I.y :=
  (K.toWave40 W B).stageOneConditional

/-- The constructed block's stage-one success bound. -/
theorem toWave40_stageOneSuccess (K : Wave40KillData I)
    (W : L27WaterhouseInputs I) (B : L27BudgetArithmeticInputs I) :
    StageOneSuccess (smoothFraction I.smooth I.orderCount I.orderTop) I.y
      I.success :=
  (K.toWave40 W B).stageOneSuccess

/-- The constructed block's finish bundle. -/
def toWave40_toStageOneFinish (K : Wave40KillData I)
    (W : L27WaterhouseInputs I) (B : L27BudgetArithmeticInputs I) :
    L27StageOneFinishInputs I :=
  (K.toWave40 W B).toStageOneFinish

/-- The constructed block's two L27.1 loss caps. -/
theorem toWave40_reduction (K : Wave40KillData I)
    (W : L27WaterhouseInputs I) (B : L27BudgetArithmeticInputs I) :
    DeuringLenstraCounts I ∧ EllipticCurveGroupLaw I ∧
      (∀ᶠ n : ℕ in atTop, I.loss n ≤ Real.exp (-(2 : ℝ) * scale n)) ∧
      (∀ᶠ n : ℕ in atTop,
        I.loss n ≤ Real.exp (-((I.cRate / 2) * I.rate n))) :=
  (K.toWave40 W B).reduction

end Wave40KillData

/-- The field names of the reduced `Wave40KillData`: the singular fraction, the
three no-factor count entries, full kill, and the cutoff. -/
def wave40KillDataFieldNames : List String :=
  ["gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff"]

theorem wave40KillDataFieldNames_length : wave40KillDataFieldNames.length = 6 := rfl

/-- The derived fields `scalarM` and `scalarCover` are no longer residual
entries. -/
theorem wave40KillData_no_scalar_residual :
    wave40KillDataFieldNames.all
        (fun s => decide (s ≠ "scalarM" ∧ s ≠ "scalarCover")) = true := by
  decide

/-- The derived `gcdFail_eq` is replaced by its concrete singular-count form. -/
theorem wave40KillData_gcdFailCount_entry :
    wave40KillDataFieldNames.contains "gcdFailCount" = true := by
  decide

/-- `success_ge_killed` is replaced by the equivalent log-free full-kill
statement. -/
theorem wave40KillData_fullKill_entry :
    wave40KillDataFieldNames.contains "fullKill" = true := by
  decide

/-! ## Axiom audit -/

#print axioms singularCurveFraction_eq_inv
#print axioms gcdFail_eq_of_singularFraction
#print axioms singularFraction_of_gcdFail_eq
#print axioms gcdFail_eq_iff_singularFraction
#print axioms gcdExitBound_not_forces_eq
#print axioms gcdExitModelOfCounts
#print axioms gcdExitBound_of_counts
#print axioms noFactorCurveCountOfCounts
#print axioms noFactorData_iff_counts
#print axioms success_le_one_sub_inv_of_noFactorData
#print axioms success_ge_killed_iff_fullKill
#print axioms success_ge_killed_of_fullKill
#print axioms fullKill_of_success_ge_killed
#print axioms stageOneSuccess_of_fullKill
#print axioms stageOneBound_not_imp_fullKill
#print axioms smooth_order_dvd_stageOneScalar
#print axioms smooth_order_dvd_of_dvd_stageOneScalar
#print axioms dvd_card_of_forall_nsmul_eq_zero
#print axioms zmod_dvd_iff_forall_nsmul_eq_zero
#print axioms zmod_dvd_of_forall_nsmul_eq_zero
#print axioms scalarCover_iff_forall_kills_zmod
#print axioms scalarCover_iff_killedCount_eq_self
#print axioms scalarCover_of_cyclicGroupModel
#print axioms curveOrder_dvd_of_forall_nsmul_eq_zero
#print axioms kleinFour_two_nsmul
#print axioms kleinFour_card
#print axioms kleinFour_exponent_dvd_two
#print axioms exponent_divisibility_insufficient
#print axioms cutoff_iff_scale_ge_one
#print axioms cutoff_not_of_y_gt_one
#print axioms Wave40KillData.gcdFail_eq
#print axioms Wave40KillData.noFactorData
#print axioms Wave40KillData.success_le_one_sub_inv
#print axioms Wave40KillData.smoothOrderPos_of_waterhouse
#print axioms Wave40KillData.scalarCover
#print axioms Wave40KillData.success_ge_killed
#print axioms Wave40KillData.stageOneSuccess
#print axioms Wave40KillData.toWave40
#print axioms Wave40KillData.ofWave40
#print axioms Wave40KillData.toWave40_scalarM
#print axioms Wave40KillData.toWave40_killLaw_pointKill
#print axioms Wave40KillData.toWave40_kill_mass
#print axioms Wave40KillData.toWave40_stageOneConditional
#print axioms Wave40KillData.toWave40_stageOneSuccess
#print axioms Wave40KillData.toWave40_toStageOneFinish
#print axioms Wave40KillData.toWave40_reduction
#print axioms wave40KillDataFieldNames_length
#print axioms wave40KillData_no_scalar_residual
#print axioms wave40KillData_gcdFailCount_entry
#print axioms wave40KillData_fullKill_entry

end Cogentic.RandomizedL27KillData
