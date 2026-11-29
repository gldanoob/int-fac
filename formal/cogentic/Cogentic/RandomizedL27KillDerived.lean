import Cogentic.RandomizedPaperEndpointWave58

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# Wave 61: the L27 kill data, splitting the computable counts from the laws

`Cogentic.RandomizedPaperEndpointWave58.Wave58L27Inputs` carries seven
kill-law entries:

* `gcdFailCount` — the singular-curve fraction identity `gcdFail = p / p²`;
* `noFac` — the number of curves in the no-factor event;
* `noFac_eq` — the identity `1 - success = noFac / p²`;
* `bad_le_noFac` — the count containment `p ≤ noFac`;
* `fullKill` — the log-free smooth-point-mass containment;
* `cutoff` — the all-`n` cutoff `e ≤ y`;
* `budgetArithmetic` — the explicit curve-count/cofactor parameter bundle.

This file determines which of them are *computable arithmetic facts about the
defined construction* and proves them, and which depend on a genuine
probabilistic/analytic law.

## What is proved

* `singularCurveFraction_eq_inv` (imported) is the closed identity
  `p / p² = 1/p`; consequently `gcdFailCount` is *exactly* the model identity
  `gcdFail = 1/p` (`gcdFailCount_iff_inv`).  The arithmetic part is proved; the
  identification of the abstract `J.gcdFail` with the singular fraction is not
  derivable from the stored bound (`gcdFailCount_not_forced`).
* `noFac` is not an assumption at all: it is a count.  We replace it by the
  single existence statement `NoFacCurveCount J`, i.e.
  `∃ noFac, 1 - success = noFac / p²`, and define `noFac` by choice.
* `bad_le_noFac` is *proved* from `gcdFailCount`, `noFac_eq` and the stored
  `J.gcd_exit`: the identity `gcdFail = 1/p` and the containment
  `gcdFail ≤ 1 - success` force `p ≤ noFac`.  This is pure count arithmetic
  (`bad_le_noFac_of_counts`); it is not a separate probabilistic input.
* `budgetArithmetic` is a parameter bundle, not an arithmetic proposition.
  Its two downstream arithmetic consequences, `CurveBudget` and
  `LogFactorSubexp`, are already theorems (`budgetArithmetic_curveBudget`,
  `budgetArithmetic_logFactorSubexp`); the bundle itself is retained.
* `cutoff` is equivalent, given the budget identity `y = exp (scale)`, to the
  explicit arithmetic inequality `∀ n, 1 ≤ scale n`
  (`cutoff_iff_scale_ge_one`).  The all-`n` cutoff is strictly stronger than
  the interface field `1 < y` (`cutoff_not_forced`), so it remains a residual.

## What remains

* `gcdFailCount` — the singular-curve model identity `gcdFail = 1/p`;
* `noFacCount` — the rational count identity
  `∃ noFac, 1 - success = noFac / p²`;
* `fullKill` — the log-free group-law mass containment
  `smoothPointMass ≤ success · CT`;
* `cutoff` — the all-`n` cutoff `e ≤ y`;
* `budgetArithmetic` — the explicit budget parameter bundle.

Thus the original seven entries become two proved/derived entries (`noFac`,
`bad_le_noFac`) and five remaining entries, with `noFac_eq` sharpened to
`noFacCount`.

## The L4 slot

The L4/L25/L36 factoring precondition (`RandomizedL4`, `RandomizedL4Sub`,
`RandomizedL4Bands`, `RandomizedL4Faithful`, `RandomizedL4Cox`,
`RandomizedL4SquaringSelection`, `RandomizedL4BitBudget`) is the algebraic
bridge for the private quadratic-form supply.  In the ledger it is the concrete
`wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget`, whose loss is proved
zero (`wave15L4Leaf_loss`).  It is independent of the L27 curve-count data, so
it is copied verbatim into the Wave-61 ledger and does not affect the
proved/remaining split of the seven kill entries.

`Wave61L27Inputs` is the Wave-58 block with these reductions.  It transports to
`Wave58L27Inputs`, so the ledger is literally unchanged and the Wave-58
endpoint applies.  We prove `PaperResidualFor61 → FullyDischargedInputs` and
derive `serialized_assembled_balancedEnvelopeInfimum_from_wave61Inputs`.

No `sorry`, `admit`, `axiom`, or `native_decide` is used, and no count,
probability or loss is set to zero.
-/

noncomputable section

namespace Cogentic.RandomizedL27KillDerived

open Filter Real
open scoped BigOperators ENNReal Classical

open Cogentic.Randomized
open Cogentic.RandomizedConcreteEpoch
open Cogentic.RandomizedCostedFactorLaw
open Cogentic.RandomizedEpochAnalyticInputs
open Cogentic.RandomizedEpochAssembly
open Cogentic.RandomizedFactorSerialization
open Cogentic.RandomizedHiddenOutputLaw
open Cogentic.RandomizedInputDriver
open Cogentic.RandomizedC5Full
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
open Cogentic.RandomizedOneThirdAsymptotic
open Cogentic.RandomizedP1Prepass
open Cogentic.RandomizedPaperLeafStatements
open Cogentic.RandomizedPreprocessing
open Cogentic.RandomizedSerializedDriver
open Cogentic.RandomizedUniversalSchedule

open Cogentic.RandomizedL27_1
open Cogentic.RandomizedL27_1Sub
open Cogentic.RandomizedL27Analytic
open Cogentic.RandomizedL27BudgetArithmetic
open Cogentic.RandomizedL27ClassNumber
open Cogentic.RandomizedL27ClassNumberFormula
open Cogentic.RandomizedL27GcdModel
open Cogentic.RandomizedL27Hurwitz
open Cogentic.RandomizedL27HurwitzArithmetic
open Cogentic.RandomizedL27HurwitzAssembly
open Cogentic.RandomizedL27HurwitzDead
open Cogentic.RandomizedL27HurwitzDefined
open Cogentic.RandomizedL27KillData
open Cogentic.RandomizedL27KillLaw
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

open Cogentic.RandomizedPaperEndpoint
open Cogentic.RandomizedPaperEndpointDischarged
open Cogentic.RandomizedPaperEndpointFullyDischarged
open Cogentic.RandomizedPaperEndpointWave13
open Cogentic.RandomizedPaperEndpointWave14
open Cogentic.RandomizedPaperEndpointWave15
open Cogentic.RandomizedPaperEndpointWave24
open Cogentic.RandomizedPaperEndpointWave27
open Cogentic.RandomizedL30DeadFields
open Cogentic.RandomizedPaperEndpointWave41
open Cogentic.RandomizedPaperEndpointWave44
open Cogentic.RandomizedPaperEndpointWave55
open Cogentic.RandomizedPaperEndpointWave57
open Cogentic.RandomizedPaperEndpointWave58

universe u v

/-! ## 1. The arithmetic core: the singular fraction forces `p ≤ noFac` -/

/-- **The singular-curve fraction is exactly `1/p`.**  This is the closed
arithmetic content of `gcdFailCount`. -/
theorem singularFraction_eq_inv (p : ℕ → ℕ) (hp : ∀ n, 0 < p n) (n : ℕ) :
    singularCurveFraction p n = 1 / (p n : ℝ) :=
  singularCurveFraction_eq_inv p hp n

/-- **`gcdFailCount` is exactly the identity `gcdFail = 1/p`.**  The concrete
fraction `p / p²` has already been reduced to `1/p`; what remains is the
modelling identity for the abstract `J.gcdFail`. -/
theorem gcdFailCount_iff_inv {J : L27_1SupportInputs} {g : ℕ → ℝ} :
    (∀ n, g n = singularCurveFraction J.p n) ↔
      ∀ n, g n = 1 / (J.p n : ℝ) := by
  constructor
  · intro h n
    exact (h n).trans (singularCurveFraction_eq_inv J.p J.p_pos n)
  · intro h n
    exact (h n).trans (singularCurveFraction_eq_inv J.p J.p_pos n).symm

/-- **The count containment is arithmetic.**  If the gcd-exit probability is
the exact singular fraction `1/p` and the no-factor probability is the curve
fraction `noFac / p²`, then the stored containment
`gcdFail ≤ 1 - success` forces `p ≤ noFac`.  No probabilistic law is used
beyond the stored `J.gcd_exit`. -/
theorem bad_le_noFac_of_counts {J : L27_1SupportInputs}
    (hgf : ∀ n, J.gcdFail n = singularCurveFraction J.p n)
    (noFac : ℕ → ℕ)
    (hnoFac : ∀ n, 1 - J.success n =
      (noFac n : ℝ) / (singularCurveTotal J.p n : ℝ)) :
    ∀ n, singularCurveCount J.p n ≤ noFac n := by
  intro n
  have hpR : (0 : ℝ) < (J.p n : ℝ) := by exact_mod_cast J.p_pos n
  have hT : (0 : ℝ) < (singularCurveTotal J.p n : ℝ) := by
    unfold singularCurveTotal
    exact_mod_cast pow_pos (J.p_pos n) 2
  -- The gcd-exit probability is exactly `1/p`.
  have hg : J.gcdFail n = 1 / (J.p n : ℝ) :=
    (hgf n).trans (singularCurveFraction_eq_inv J.p J.p_pos n)
  -- The stored containment says `gcdFail ≤ 1 - success`.
  have hfrac : 1 / (J.p n : ℝ) ≤
      (noFac n : ℝ) / (singularCurveTotal J.p n : ℝ) := by
    rw [← hg, ← hnoFac n]
    exact J.gcd_exit.2.2 n
  -- Multiply by the positive total `p²`; the left side becomes `p`.
  have hlhs : (1 / (J.p n : ℝ)) * (singularCurveTotal J.p n : ℝ) =
      (J.p n : ℝ) := by
    unfold singularCurveTotal
    rw [pow_two, Nat.cast_mul]
    field_simp [hpR.ne']
  have hmul : (J.p n : ℝ) ≤ (noFac n : ℝ) := by
    calc
      (J.p n : ℝ) = (1 / (J.p n : ℝ)) *
          (singularCurveTotal J.p n : ℝ) := hlhs.symm
      _ ≤ ((noFac n : ℝ) / (singularCurveTotal J.p n : ℝ)) *
            (singularCurveTotal J.p n : ℝ) :=
        mul_le_mul_of_nonneg_right hfrac hT.le
      _ = (noFac n : ℝ) := by field_simp [hT.ne']
  unfold singularCurveCount
  exact_mod_cast hmul

/-! ## 2. The no-factor count as a single existence statement -/

/-- **The no-factor count residual.**  This is the Wave-58 pair
`(noFac, noFac_eq)` with the function `noFac` existentially quantified: the
no-factor probability is a curve fraction at the `p²` scale.  The containment
`bad_le_noFac` is *not* part of this statement; it is derived in
`Wave61L27Inputs.bad_le_noFac`. -/
def NoFacCurveCount (J : L27_1SupportInputs) : Prop :=
  ∃ noFac : ℕ → ℕ,
    ∀ n, 1 - J.success n =
      (noFac n : ℝ) / (singularCurveTotal J.p n : ℝ)

/-- The defining equivalence, for audit. -/
theorem noFacCurveCount_iff (J : L27_1SupportInputs) :
    NoFacCurveCount J ↔
      ∃ noFac : ℕ → ℕ,
        ∀ n, 1 - J.success n =
          (noFac n : ℝ) / (singularCurveTotal J.p n : ℝ) :=
  Iff.rfl

/-! ## 3. The Wave-61 L27 block -/

/-- **The Wave-61 L27 block.**  It is the Wave-58 block with

* `noFac` removed (it is defined by choice from `noFacCount`);
* `noFac_eq` sharpened to the single existence statement `noFacCount`;
* `bad_le_noFac` removed (it is proved from `gcdFailCount`, `noFacCount` and
  `J.gcd_exit`).

All other entries are unchanged.  Every proved field of the Wave-58 block is
therefore derived, not assumed. -/
structure Wave61L27Inputs (J : L27_1SupportInputs) where
  /-- The gcd-exit probability is the concrete singular-curve fraction. -/
  gcdFailCount : ∀ n, J.gcdFail n = singularCurveFraction J.p n
  /-- The no-factor probability is a curve fraction at the `p²` scale. -/
  noFacCount : NoFacCurveCount J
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
  budgetArithmetic : L27BudgetSupportInputs J

namespace Wave61L27Inputs

variable {J : L27_1SupportInputs}

/-- **The no-factor count is a definition**, obtained from the existence
statement. -/
noncomputable def noFac (W : Wave61L27Inputs J) : ℕ → ℕ :=
  W.noFacCount.choose

/-- The defining fraction identity for the chosen count. -/
theorem noFac_eq (W : Wave61L27Inputs J) :
    ∀ n, 1 - J.success n =
      (W.noFac n : ℝ) / (singularCurveTotal J.p n : ℝ) :=
  W.noFacCount.choose_spec

/-- **`bad_le_noFac` is proved**, not assumed. -/
theorem bad_le_noFac (W : Wave61L27Inputs J) :
    ∀ n, singularCurveCount J.p n ≤ W.noFac n :=
  bad_le_noFac_of_counts W.gcdFailCount W.noFac W.noFac_eq

/-- The derived no-factor count structure at the `p²` scale. -/
noncomputable def noFactorData (W : Wave61L27Inputs J) :
    PaperNoFactorCurveCount J.p (fun n => 1 - J.success n) :=
  Cogentic.RandomizedPaperEndpointWave44.noFactorCurveCountOfCounts_support
    (p := J.p) (success := J.success) J.p_pos
    (fun n => J.success_nonneg n) W.noFac W.noFac_eq W.bad_le_noFac

/-- The derived success cap `success ≤ 1 - 1/p`, a consequence of the count
containment and the singular fraction. -/
theorem success_le_one_sub_inv (W : Wave61L27Inputs J) (n : ℕ) :
    J.success n ≤ 1 - 1 / (J.p n : ℝ) := by
  have h : 1 / (J.p n : ℝ) ≤ 1 - J.success n :=
    PaperNoFactorCurveCount.inv_le W.noFactorData J.p_pos n
  linarith

/-- **The arithmetic consequence of `budgetArithmetic`.**  The explicit budget
bundle gives `CurveBudget`; this is a theorem, not a new field. -/
theorem budgetArithmetic_curveBudget (W : Wave61L27Inputs J) :
    CurveBudget J.p J.y J.psi J.curves J.κ J.η :=
  W.budgetArithmetic.curveBudget

/-- **The arithmetic consequence of `budgetArithmetic`.**  The cofactor
`o (scale)` bound gives the `log₂` multiplier `LogFactorSubexp`. -/
theorem budgetArithmetic_logFactorSubexp (W : Wave61L27Inputs J) :
    LogFactorSubexp J.cofactor :=
  W.budgetArithmetic.logFactorSubexp

/-- **`cutoff` is exactly the explicit arithmetic inequality `1 ≤ scale`.**
Under the budget identity `y = exp (scale)` the all-`n` cutoff is the scalar
bound `∀ n, 1 ≤ scale n`; it is not a new probabilistic input. -/
theorem cutoff_iff_scale_ge_one (W : Wave61L27Inputs J) :
    StageOneCutoffExpOne J.y ↔ ∀ n, 1 ≤ scale n := by
  have hy : ∀ n, J.y n = Real.exp (scale n) := by
    intro n
    rw [W.budgetArithmetic.y_eq n]
    rfl
  constructor
  · intro h n
    have hn := h n
    rw [hy n] at hn
    exact (Real.exp_le_exp).mp hn
  · intro h n
    rw [hy n]
    exact (Real.exp_le_exp).mpr (h n)

/-- The derived `gcdFail = 1/p` form of `gcdFailCount`. -/
theorem gcdFail_eq_one_div (W : Wave61L27Inputs J) (n : ℕ) :
    J.gcdFail n = 1 / (J.p n : ℝ) :=
  (W.gcdFailCount n).trans (singularCurveFraction_eq_inv J.p J.p_pos n)

/-- **The transport to the Wave-58 block.**  Every removed field is filled by a
definition or a proof. -/
noncomputable def toWave58L27Inputs (W : Wave61L27Inputs J) :
    Wave58L27Inputs J where
  gcdFailCount := W.gcdFailCount
  noFac := W.noFac
  noFac_eq := W.noFac_eq
  bad_le_noFac := W.bad_le_noFac
  fullKill := W.fullKill
  cutoff := W.cutoff
  residuals := W.residuals
  θ := W.θ
  θ_pos := W.θ_pos
  kappa_le := W.kappa_le
  central_trace := W.central_trace
  p_prime := W.p_prime
  waterhouse_model := W.waterhouse_model
  orderCount_dominates_raw := W.orderCount_dominates_raw
  budget := W.budgetArithmetic

/-- **The reduction is exact**: every Wave-58 block gives a Wave-61 block, so
the Wave-61 presentation assumes nothing that Wave 58 did not.  The only change
is that the existential `noFacCount` is witnessed by the Wave-58 count. -/
noncomputable def ofWave58L27Inputs (W : Wave58L27Inputs J) :
    Wave61L27Inputs J where
  gcdFailCount := W.gcdFailCount
  noFacCount := ⟨W.noFac, W.noFac_eq⟩
  fullKill := W.fullKill
  cutoff := W.cutoff
  residuals := W.residuals
  θ := W.θ
  θ_pos := W.θ_pos
  kappa_le := W.kappa_le
  central_trace := W.central_trace
  p_prime := W.p_prime
  waterhouse_model := W.waterhouse_model
  orderCount_dominates_raw := W.orderCount_dominates_raw
  budgetArithmetic := W.budget

/-- The transported block has the same chosen no-factor count. -/
theorem toWave58L27Inputs_noFac (W : Wave61L27Inputs J) :
    W.toWave58L27Inputs.noFac = W.noFac := rfl

/-- The transported block has the derived containment. -/
theorem toWave58L27Inputs_bad_le_noFac (W : Wave61L27Inputs J) :
    W.toWave58L27Inputs.bad_le_noFac = W.bad_le_noFac := rfl

/-- **Transport to the Wave-54 block** through the Wave-58 block. -/
noncomputable def toWave54L27Inputs (W : Wave61L27Inputs J) :
    Wave54L27Inputs J :=
  W.toWave58L27Inputs.toWave54L27Inputs

/-- **The literal `RatedLeaf`.** -/
noncomputable def toRatedLeaf (W : Wave61L27Inputs J) : RatedLeaf :=
  W.toWave58L27Inputs.toRatedLeaf

/-- **The ledger loss is unchanged**: it is literally the parent ECM deficit
`J.loss`. -/
theorem toRatedLeaf_loss (W : Wave61L27Inputs J) (n : ℕ) :
    W.toRatedLeaf.loss n = J.loss n :=
  Wave58L27Inputs.toRatedLeaf_loss W.toWave58L27Inputs n

/-- A genuine (nonzero) loss wherever the per-curve failure is nonzero. -/
theorem toRatedLeaf_loss_pos (W : Wave61L27Inputs J) {n : ℕ}
    (h : 0 < J.splitFail n) : 0 < W.toRatedLeaf.loss n :=
  Wave58L27Inputs.toRatedLeaf_loss_pos W.toWave58L27Inputs h

end Wave61L27Inputs

/-! ## 4. The Wave-61 ledger and record -/

/-- **The Wave-61 ledger.**  It is the Wave-58 ledger at the transported L27
block, so it is definitionally unchanged. -/
noncomputable def wave61Slots (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_core : Wave61L27Inputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) : C5LossSlots :=
  wave58Slots line l19 l20_2 l20_4 l21 l27_data l27_core.toWave58L27Inputs
    l30 l34 p1

/-- **The ledger is unchanged**: the Wave-61 slots are the Wave-58 slots at the
transported block. -/
theorem wave61Slots_eq_wave58Slots (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_core : Wave61L27Inputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) :
    wave61Slots line l19 l20_2 l20_4 l21 l27_data l27_core l30 l34 p1 =
      wave58Slots line l19 l20_2 l20_4 l21 l27_data
        l27_core.toWave58L27Inputs l30 l34 p1 := rfl

/-- **The Wave-61 ledger, term by term.**  It is the Wave-58 sum; the L27 slot
is literally `J.loss`. -/
theorem wave61Slots_total_eq (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_core : Wave61L27Inputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) (n : ℕ) :
    (wave61Slots line l19 l20_2 l20_4 l21 l27_data l27_core l30 l34 p1).total n =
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
  rw [wave61Slots_eq_wave58Slots]
  exact wave58Slots_total_eq line l19 l20_2 l20_4 l21 l27_data
    l27_core.toWave58L27Inputs l30 l34 p1 n

/-- **The Wave-61 L27 slot is literally the parent ECM deficit `J.loss`.** -/
theorem wave61Slots_l27_loss_eq {J : L27_1SupportInputs}
    (l27_core : Wave61L27Inputs J) (n : ℕ) :
    l27_core.toRatedLeaf.loss n = J.loss n :=
  Wave61L27Inputs.toRatedLeaf_loss l27_core n

/-- **The Wave-61 combined residual record.**  It is the Wave-58 record with the
L27 block replaced by `Wave61L27Inputs`. -/
structure PaperResidualFor61 (line : DirichletLZerosOnLine)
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
  /-- **L27 with the computable kill fields derived.** -/
  l27_core : Wave61L27Inputs l27_data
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
  /-- Adapter: the concrete C5 loss is dominated by the Wave-61 ledger. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave61Slots line l19 l20_2 l20_4 l21 l27_data l27_core
        l30 l34 p1).total n

namespace PaperResidualFor61

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **`PaperResidualFor61 → PaperResidualFor58`** by filling the derived kill
fields. -/
noncomputable def toPaperResidualFor58
    (I : PaperResidualFor61 line K ι N χ E D) :
    PaperResidualFor58 line K ι N χ E D where
  l19 := I.l19
  l20_2 := I.l20_2
  l20_4 := I.l20_4
  l21 := I.l21
  l27_data := I.l27_data
  l27_core := I.l27_core.toWave58L27Inputs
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
  loss_le := by
    intro n hN
    simpa only [wave61Slots] using I.loss_le n hN

/-- **`PaperResidualFor61 → FullyDischargedInputs` directly.** -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor61 line K ι N χ E D) : FullyDischargedInputs E D :=
  I.toPaperResidualFor58.toFullyDischargedInputs

/-- The direct transport keeps the Wave-61 L27 leaf. -/
theorem toFullyDischargedInputs_l27
    (I : PaperResidualFor61 line K ι N χ E D) :
    I.toFullyDischargedInputs.l27_1 = I.l27_core.toRatedLeaf := rfl

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor61 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

/-- **The L27 loss of the record is exactly the parent ECM deficit.** -/
theorem l27_loss_eq (I : PaperResidualFor61 line K ι N χ E D) (n : ℕ) :
    I.l27_core.toRatedLeaf.loss n = I.l27_data.loss n :=
  Wave61L27Inputs.toRatedLeaf_loss I.l27_core n

/-- **The derived kill fields of the record.** -/
theorem l27_kill_derived (I : PaperResidualFor61 line K ι N χ E D) :
    (∀ n, singularCurveCount I.l27_data.p n ≤ I.l27_core.noFac n) ∧
      (∀ n, 1 - I.l27_data.success n =
        (I.l27_core.noFac n : ℝ) /
          (singularCurveTotal I.l27_data.p n : ℝ)) ∧
      (∀ n, I.l27_data.gcdFail n =
        1 / (I.l27_data.p n : ℝ)) ∧
      CurveBudget I.l27_data.p I.l27_data.y I.l27_data.psi
        I.l27_data.curves I.l27_data.κ I.l27_data.η ∧
      LogFactorSubexp I.l27_data.cofactor :=
  ⟨I.l27_core.bad_le_noFac, I.l27_core.noFac_eq, I.l27_core.gcdFail_eq_one_div,
    I.l27_core.budgetArithmetic_curveBudget,
    I.l27_core.budgetArithmetic_logFactorSubexp⟩

/-- **The remaining kill residuals of the record**, exactly five. -/
theorem l27_kill_remaining (I : PaperResidualFor61 line K ι N χ E D) :
    (∀ n, I.l27_data.gcdFail n = singularCurveFraction I.l27_data.p n) ∧
      NoFacCurveCount I.l27_data ∧
      FullKillSupportMass I.l27_data ∧
      StageOneCutoffExpOne I.l27_data.y ∧
      Nonempty (L27BudgetSupportInputs I.l27_data) :=
  ⟨I.l27_core.gcdFailCount, I.l27_core.noFacCount, I.l27_core.fullKill,
    I.l27_core.cutoff, ⟨I.l27_core.budgetArithmetic⟩⟩

end PaperResidualFor61

/-! ## 5. The Wave-61 endpoint -/

/-- **Wave-61 paper endpoint.**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`
and every balanced-schedule epoch family `E` carrying a `PaperResidualFor61`
record, the kernel driver outputs a permutation of `n.primeFactorsList` with
expected serialized bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

The L27 kill block has the computable count `bad_le_noFac` and the count
`noFac` derived; the remaining kill residuals are exactly `gcdFailCount`,
`noFacCount`, `fullKill`, `cutoff` and `budgetArithmetic`. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave61Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor61 line K ι N χ (E s) D) →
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
    serialized_assembled_balancedEnvelopeInfimum_from_wave58Inputs line
  refine ⟨k, sound, ?_⟩
  intro K instK instNF ι instF instDec N instN χ E hI
  exact hmain K ι N χ E fun s D hvalid => (hI s D hvalid).toPaperResidualFor58

/-! ## 6. Residual accounting: proved vs remaining -/

/-- The seven kill-law entries of the Wave-58 block. -/
def wave58KillFieldNames : List String :=
  ["gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
   "budgetArithmetic"]

theorem wave58KillFieldNames_length : wave58KillFieldNames.length = 7 := rfl

/-- **The proved/derived kill entries.**  `noFac` is a definition (choice from
`NoFacCurveCount`) and `bad_le_noFac` is the count arithmetic of
`bad_le_noFac_of_counts`. -/
def wave61ProvedKillFieldNames : List String :=
  ["noFac", "bad_le_noFac"]

theorem wave61ProvedKillFieldNames_length :
    wave61ProvedKillFieldNames.length = 2 := rfl

/-- **The remaining kill entries.**  `noFac_eq` is sharpened to the existence
statement `noFacCount`; the other four are the genuine model/probabilistic/
budget residuals. -/
def wave61RemainingKillFieldNames : List String :=
  ["gcdFailCount", "noFacCount", "fullKill", "cutoff", "budgetArithmetic"]

theorem wave61RemainingKillFieldNames_length :
    wave61RemainingKillFieldNames.length = 5 := rfl

theorem wave61_proved_subset_wave58 :
    wave61ProvedKillFieldNames.all
      (fun s => wave58KillFieldNames.contains s) = true := by
  decide

/-- The seven original entries are exactly two proved entries plus the five
remaining entries once `noFac_eq` is renamed to the count-existence
`noFacCount`. -/
theorem wave61_original_seven_renamed :
    wave58KillFieldNames.flatMap
      (fun s => if s = "noFac" then ["noFac"] else
        if s = "bad_le_noFac" then ["bad_le_noFac"] else
        if s = "noFac_eq" then ["noFacCount"] else [s]) =
      ["gcdFailCount", "noFac", "noFacCount", "bad_le_noFac", "fullKill",
        "cutoff", "budgetArithmetic"] := by
  decide

theorem wave61_proved_and_remaining_lengths :
    wave61ProvedKillFieldNames.length + wave61RemainingKillFieldNames.length =
      wave58KillFieldNames.length := by
  decide

/-- **`noFac` is no longer a residual entry.** -/
theorem wave61_no_noFac_residual :
    wave61RemainingKillFieldNames.contains "noFac" = false := by
  decide

/-- **`bad_le_noFac` is no longer a residual entry.** -/
theorem wave61_no_bad_le_noFac_residual :
    wave61RemainingKillFieldNames.contains "bad_le_noFac" = false := by
  decide

/-- **`noFac_eq` is replaced by `noFacCount`.** -/
theorem wave61_noFacCount_entry :
    wave61RemainingKillFieldNames.contains "noFacCount" = true := by
  decide

/-- The genuine model/probabilistic/binomial entries remain. -/
theorem wave61_remaining_kill_entries :
    wave61RemainingKillFieldNames.contains "gcdFailCount" = true ∧
      wave61RemainingKillFieldNames.contains "fullKill" = true ∧
      wave61RemainingKillFieldNames.contains "cutoff" = true ∧
      wave61RemainingKillFieldNames.contains "budgetArithmetic" = true :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- **The exact Wave-61 global residual list.**  It is the Wave-58 list with
`noFac` and `bad_le_noFac` removed and `noFac_eq` renamed `noFacCount`. -/
def wave61RemainingFieldNames : List String :=
  ["zetaRH", "localCount",
   "orderPicSurjective", "orderRelativePicIndex", "siegelLower", "θ", "θ_pos",
   "kappa_le", "central_trace", "p_prime", "waterhouse_model",
   "orderCount_dominates_raw",
   "hasseSupport",
   "gcdFailCount", "noFacCount", "fullKill", "cutoff",
   "budgetArithmetic",
   "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"]

theorem wave61RemainingFieldNames_exact :
    wave61RemainingFieldNames =
      ["zetaRH", "localCount",
       "orderPicSurjective", "orderRelativePicIndex", "siegelLower", "θ", "θ_pos",
       "kappa_le", "central_trace", "p_prime", "waterhouse_model",
       "orderCount_dominates_raw",
       "hasseSupport",
       "gcdFailCount", "noFacCount", "fullKill", "cutoff",
       "budgetArithmetic",
       "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"] := rfl

theorem wave61RemainingFieldNames_length :
    wave61RemainingFieldNames.length = 27 := by
  rw [wave61RemainingFieldNames_exact]
  decide

/-- **The Wave-61 list is exactly the Wave-58 list with the two proved entries
deleted and `noFac_eq` renamed.** -/
theorem wave61RemainingFieldNames_eq_wave58_remove :
    wave61RemainingFieldNames =
      (wave58RemainingFieldNames.filter
        (fun s => decide (s ≠ "noFac" ∧ s ≠ "bad_le_noFac"))).map
        (fun s => if s = "noFac_eq" then "noFacCount" else s) := by
  rw [wave58RemainingFieldNames_exact]
  decide

/-- **Two entries are removed and one is renamed**, so the length drops by two
from 29 to 27. -/
theorem wave61_length_eq_wave58_sub_two :
    wave61RemainingFieldNames.length = wave58RemainingFieldNames.length - 2 := by
  rw [wave61RemainingFieldNames_eq_wave58_remove]
  rw [wave58RemainingFieldNames_exact]
  decide

/-- **`noFac` is gone from the global list.** -/
theorem wave61_no_noFac_global :
    wave61RemainingFieldNames.contains "noFac" = false := by
  rw [wave61RemainingFieldNames_exact]
  decide

/-- **`bad_le_noFac` is gone from the global list.** -/
theorem wave61_no_bad_le_noFac_global :
    wave61RemainingFieldNames.contains "bad_le_noFac" = false := by
  rw [wave61RemainingFieldNames_exact]
  decide

/-- **`noFacCount` is present.** -/
theorem wave61_noFacCount_global :
    wave61RemainingFieldNames.contains "noFacCount" = true := by
  rw [wave61RemainingFieldNames_exact]
  decide

/-- **Every genuine Wave-58 residual other than the two proved entries survives**
(with `noFac_eq` renamed). -/
theorem wave61_contains_wave58_except_proved :
    (wave58RemainingFieldNames.filter
        (fun s => decide (s ≠ "noFac" ∧ s ≠ "bad_le_noFac"))).all
      (fun s => decide (s = "noFac_eq") ||
        wave61RemainingFieldNames.contains s) = true := by
  rw [wave58RemainingFieldNames_exact, wave61RemainingFieldNames_exact]
  decide

/-! ## 7. Non-derivability witnesses (why the remaining entries remain) -/

/-- **`gcdFailCount` is not forced by the stored gcd-exit bundle.**  The
half-fraction `1/(2p)` satisfies the stored bound but is not the singular
fraction; hence the identification remains a genuine residual. -/
theorem gcdFailCount_not_forced (p : ℕ → ℕ) (hp : ∀ n, 1 < p n) :
    ∃ g noFactor : ℕ → ℝ,
      GCDExitBound p g noFactor ∧ ¬ ∀ n, g n = 1 / (p n : ℝ) :=
  Cogentic.RandomizedL27KillData.gcdExitBound_not_forces_eq p hp

/-- **`fullKill` is not implied by the stored stage-one estimate.**  The numbers
`SC = CT = 1`, smooth point mass `2`, `success = 1/2`, `log y = 2` satisfy the
stored bound but violate full kill. -/
theorem fullKill_not_forced :
    ∃ (SC CT SP success logy : ℝ),
      0 < CT ∧ 1 < logy ∧ 0 ≤ success ∧ SC ≤ SP ∧
        SC / CT / logy ≤ success ∧ ¬ SP ≤ success * CT :=
  Cogentic.RandomizedL27KillData.stageOneBound_not_imp_fullKill

/-- **`cutoff` is not implied by the interface field `1 < y`.** -/
theorem cutoff_not_forced :
    ∃ y : ℕ → ℝ, (∀ n, 1 < y n) ∧ ¬ StageOneCutoffExpOne y :=
  Cogentic.RandomizedL27KillData.cutoff_not_of_y_gt_one

/-! ## Axiom audit -/

#print axioms singularFraction_eq_inv
#print axioms gcdFailCount_iff_inv
#print axioms bad_le_noFac_of_counts
#print axioms noFacCurveCount_iff
#print axioms Wave61L27Inputs.noFac
#print axioms Wave61L27Inputs.noFac_eq
#print axioms Wave61L27Inputs.bad_le_noFac
#print axioms Wave61L27Inputs.noFactorData
#print axioms Wave61L27Inputs.success_le_one_sub_inv
#print axioms Wave61L27Inputs.budgetArithmetic_curveBudget
#print axioms Wave61L27Inputs.budgetArithmetic_logFactorSubexp
#print axioms Wave61L27Inputs.cutoff_iff_scale_ge_one
#print axioms Wave61L27Inputs.gcdFail_eq_one_div
#print axioms Wave61L27Inputs.toWave58L27Inputs
#print axioms Wave61L27Inputs.toWave54L27Inputs
#print axioms Wave61L27Inputs.toRatedLeaf
#print axioms Wave61L27Inputs.toRatedLeaf_loss
#print axioms wave61Slots
#print axioms wave61Slots_eq_wave58Slots
#print axioms wave61Slots_total_eq
#print axioms PaperResidualFor61.toPaperResidualFor58
#print axioms PaperResidualFor61.toFullyDischargedInputs
#print axioms PaperResidualFor61.l27_kill_derived
#print axioms PaperResidualFor61.l27_kill_remaining
#print axioms serialized_assembled_balancedEnvelopeInfimum_from_wave61Inputs
#print axioms wave61RemainingFieldNames_exact
#print axioms wave61RemainingFieldNames_length
#print axioms wave61RemainingFieldNames_eq_wave58_remove
#print axioms wave61_length_eq_wave58_sub_two
#print axioms gcdFailCount_not_forced
#print axioms fullKill_not_forced
#print axioms cutoff_not_forced

end Cogentic.RandomizedL27KillDerived
