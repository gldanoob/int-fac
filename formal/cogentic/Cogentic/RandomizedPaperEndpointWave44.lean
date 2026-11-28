import Cogentic.RandomizedPaperEndpointWave43
import Cogentic.RandomizedL27KillData

/-!
# Wave 44: the Wave-43 endpoint with the L27 kill law in reduced form

Wave 43 still carried the L27.1 kill law as six opaque entries

* `gcdFail_eq` — the singular-curve probability is exactly `1 / p`;
* `noFactorData` — the no-factor curve count at the `p²` scale;
* `scalarM` — the stage-one scalar;
* `success_ge_killed` — the killed-point mass lies in the success mass;
* `scalarCover` — every stage-one-smooth order divides the stage-one scalar;
* `cutoff` — the stage-one cutoff satisfies `e ≤ y`.

`Cogentic.RandomizedL27KillData` shows that these six entries are not
independent:

* `scalarM` can be taken to be the explicit factorial
  `⌊w n⌋!` of the stage-one power bound, and `scalarCover` is the theorem
  that every smooth order (a positive integer at most `w n`) divides it;
* `success_ge_killed` is *equivalent* to the log-free full-kill statement
  `smoothPointMass n ≤ success n * CT n`, because under the scalar cover the
  killed mass is literally the smooth mass;
* `noFactorData` decomposes into a count `noFac`, the probability identity
  `1 - success = noFac / p²`, and the containment `p ≤ noFac` of the singular
  curves (the total bound is derived from nonnegativity of `success`);
* `gcdFail_eq` is the concrete singular-curve fraction `p / p²`.

This file introduces the Hasse-free mirror of that reduction.  The Wave-43 L27
block is indexed by `L27_1SupportInputs`, so the reduced bundle is stated over
that record (the point masses are the support-record ones of
`Cogentic.RandomizedPaperEndpointWave41`).  The six residual entries are
replaced by

* `gcdFailCount`, `noFac`, `noFac_eq`, `bad_le_noFac` — the singular fraction
  and the three no-factor count entries;
* `fullKill` — the log-free full-kill mass containment;
* `cutoff` — the stage-one cutoff.

`Wave44L27Inputs` carries these together with the fifteen assembly components of
Wave 43 and the budget bundle.  The stage-one scalar and its cover, the
killed/success containment, the no-factor structure and the stage-one success
law are *theorems*, not fields.  `Wave44L27Inputs.toWave43L27Inputs` fills the
six Wave-43 kill-law fields with those theorems and passes the assembly data
through; the transport `PaperResidualFor44 → PaperResidualFor43` and the
endpoint `serialized_assembled_balancedEnvelopeInfimum_from_wave44Inputs` are
then immediate.

The residual list `wave44RemainingFieldNames` has the same length as the
Wave-43 list, with `gcdFail_eq`, `noFactorData`, `scalarM`, `success_ge_killed`
and `scalarCover` removed; in particular neither `scalarM` nor `scalarCover`
occurs.  `cutoff` remains a genuine arithmetic input.

No `sorry`, `admit`, `axiom`, `native_decide`, and no loss, probability, count,
class number or error is set to zero.
-/

set_option linter.unusedVariables false

noncomputable section

namespace Cogentic.RandomizedPaperEndpointWave44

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
open Cogentic.RandomizedL34ChebReduction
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
open Cogentic.RandomizedPaperLeafStatements
open Cogentic.RandomizedPreprocessing
open Cogentic.RandomizedSerializedDriver
open Cogentic.RandomizedUniversalSchedule
open Cogentic.RandomizedWave17Audit

universe u v

/-! ## 1. The reduced kill-law data over the Hasse-free record -/

/-- The log-free full-kill statement over the support record: the whole
smooth-curve point mass lies in the success mass. -/
def FullKillSupportMass (J : L27_1SupportInputs) : Prop :=
  ∀ n, J.smoothPointMass n ≤ J.success n * J.CT n

/-- **The explicit stage-one scalar** over the support record: the factorial of
the integer part of the stage-one power bound `w`.  This is the Hasse-free
mirror of `Cogentic.RandomizedL27KillData.stageOneScalar`. -/
def factorialScalar (J : L27_1SupportInputs) (n : ℕ) : ℕ :=
  Nat.factorial (Nat.floor (J.w n))

/-- **Every smooth order divides the explicit factorial scalar.**  A smooth
order is a positive integer at most `w n` (`L27_1SupportInputs.smooth_bound`),
hence at most `⌊w n⌋`, hence divides `⌊w n⌋!`. -/
theorem smooth_order_dvd_factorialScalar (J : L27_1SupportInputs) :
    ∀ n j, J.smooth n j = true → j ∣ factorialScalar J n := by
  intro n j hs
  have hj : j ≤ Nat.floor (J.w n) := Nat.le_floor (J.smooth_bound n j hs)
  simpa [factorialScalar] using Nat.dvd_factorial (J.smooth_order_pos hs) hj

/-- **The no-factor curve data from the smaller count input** over an arbitrary
prime family and success probability.  The total bound `noFac ≤ p²` is derived
from nonnegativity of the success probability, so it is not an independent
input. -/
def noFactorCurveCountOfCounts_support {p : ℕ → ℕ} {success : ℕ → ℝ}
    (hp : ∀ n, 0 < p n) (hsuccess : ∀ n, 0 ≤ success n)
    (noFac : ℕ → ℕ)
    (hnoFac : ∀ n, 1 - success n =
      (noFac n : ℝ) / (singularCurveTotal p n : ℝ))
    (hbad : ∀ n, singularCurveCount p n ≤ noFac n) :
    PaperNoFactorCurveCount p (fun n => 1 - success n) where
  noFac := noFac
  noFac_eq := hnoFac
  bad_le_noFac := hbad
  noFac_le_total := by
    intro n
    have hT : (0 : ℝ) < (singularCurveTotal p n : ℝ) :=
      PaperNoFactorCurveCount.total_pos hp n
    have hle : 1 - success n ≤ 1 := by linarith [hsuccess n]
    rw [hnoFac n, div_le_one hT] at hle
    exact_mod_cast hle

/-! ## 2. The Wave-44 L27 block -/

/-- **The Wave-44 L27 block.**  It is the Wave-43 block with six kill-law
fields replaced by the reduced bundle:

* the singular-curve fraction `gcdFailCount` (instead of `gcdFail_eq`);
* the three no-factor count entries `noFac`, `noFac_eq`, `bad_le_noFac`
  (instead of the packaged `noFactorData`);
* the log-free full-kill mass containment `fullKill` (instead of the
  scalar-indexed `success_ge_killed`);
* the cutoff `cutoff`.

There is no `scalarM` and no `scalarCover`: the stage-one scalar is the explicit
factorial `⌊w n⌋!` and the cover is proved from `smooth_bound`.  The fifteen
assembly components of Wave 43 and the budget are retained. -/
structure Wave44L27Inputs (J : L27_1SupportInputs) where
  /-- The gcd-exit probability is the concrete singular-curve fraction `p / p²`. -/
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
  /-- The Hurwitz class number `H(-D)`. -/
  hurwitz : ℤ → ℝ
  /-- The quadratic `L`-value `L(1, χ_D)`. -/
  L1 : ℤ → ℝ
  /-- The Dirichlet class-number formula and the arithmetic positivity data. -/
  classInput : DirichletClassNumberInput hurwitz L1
  /-- The uniform lower bound for `L(1, χ_D)`. -/
  l : ℝ
  /-- The `L`-lower bound is positive. -/
  l_pos : 0 < l
  /-- `l` is a lower bound for the quadratic `L`-value on Frobenius
  discriminants. -/
  l_one_lower : ∀ D : ℤ, IsFrobeniusDiscriminant D → l ≤ L1 D
  /-- Nondegeneracy fraction `D(p,j) ≥ θp` on the central window. -/
  θ : ℝ
  /-- The nondegeneracy fraction is positive. -/
  θ_pos : 0 < θ
  /-- The Hasse-scale constant is below the Siegel constant `(1/(2π)) l` at
  scale `√θ`. -/
  kappa_le : J.κ ≤ (classNumberFormulaConstant * l) * Real.sqrt θ
  /-- Smooth orders lie in the central trace window `t² ≤ (4 - θ)p`. -/
  central_trace : CentralTraceWindow J.p J.smooth θ
  /-- The target prime is prime, so the curve model is over a field. -/
  p_prime : ∀ n, (J.p n).Prime
  /-- The explicit finite raw equation-count form of Deuring/Waterhouse. -/
  waterhouse_model : ∀ n,
    WaterhouseWeightedModelCount (J.p n) (p_prime n) hurwitz
  /-- The abstract order count dominates the raw finite curve count. -/
  orderCount_dominates_raw : ∀ n j,
    rawCurveOrderCount J.p p_prime n j ≤ J.orderCount n j
  /-- The `j`-line fibre count. -/
  fiber : JLineFiberInput J.p J.orderCount J.orderTop
  /-- The target prime exceeds the two removed small primes. -/
  p_ge_four : ∀ n, 4 ≤ J.p n
  /-- The explicit curve-count and cofactor budget parameters. -/
  budget : L27BudgetSupportInputs J

namespace Wave44L27Inputs

variable {J : L27_1SupportInputs}

/-! ## 3. The derived kill-law fields -/

/-- The derived singular-curve probability `1/p`. -/
theorem gcdFail_eq (W : Wave44L27Inputs J) :
    ∀ n, J.gcdFail n = 1 / (J.p n : ℝ) :=
  fun n => (W.gcdFailCount n).trans
    (singularCurveFraction_eq_inv J.p J.p_pos n)

/-- The derived no-factor count data. -/
def noFactorData (W : Wave44L27Inputs J) :
    PaperNoFactorCurveCount J.p (fun n => 1 - J.success n) :=
  noFactorCurveCountOfCounts_support (p := J.p) (success := J.success)
    J.p_pos (fun n => J.success_nonneg n) W.noFac W.noFac_eq W.bad_le_noFac

/-- The derived success cap `success ≤ 1 - 1/p`. -/
theorem success_le_one_sub_inv (W : Wave44L27Inputs J) (n : ℕ) :
    J.success n ≤ 1 - 1 / (J.p n : ℝ) := by
  have h : 1 / (J.p n : ℝ) ≤ 1 - J.success n :=
    PaperNoFactorCurveCount.inv_le W.noFactorData J.p_pos n
  linarith

/-- The scalar cover of the block, with the explicit factorial scalar. -/
theorem scalarCover (W : Wave44L27Inputs J) :
    ∀ n j, J.smooth n j = true → j ∣ factorialScalar J n :=
  smooth_order_dvd_factorialScalar J

/-- The derived `success_ge_killed` field at the explicit factorial scalar. -/
theorem success_ge_killed (W : Wave44L27Inputs J) :
    ∀ n,
      J.killedPointMass (fun n j => scalarKillCount (factorialScalar J n) j) n ≤
        J.success n * J.CT n := by
  intro n
  rw [J.killedPointMass_scalarCovers (factorialScalar J) W.scalarCover n]
  exact W.fullKill n

/-- The stage-one success law of the block, derived without any extra input. -/
theorem stageOneSuccess (W : Wave44L27Inputs J) :
    StageOneSuccess (smoothFraction J.smooth J.orderCount J.orderTop) J.y
      J.success :=
  J.stageOneSuccess_of_scalarCovers (factorialScalar J) W.scalarCover
    W.success_ge_killed W.cutoff

/-- **The six Wave-43 kill-law fields recovered from the reduced bundle.**  The
scalar is the factorial one, the cover and the killed/success containment are
derived, and the no-factor structure is assembled from the counts. -/
theorem kill_data_recovered (W : Wave44L27Inputs J) :
    (∀ n, J.gcdFail n = 1 / (J.p n : ℝ)) ∧
      Nonempty (PaperNoFactorCurveCount J.p (fun n => 1 - J.success n)) ∧
      (∀ n,
        J.killedPointMass
          (fun n j => scalarKillCount (factorialScalar J n) j) n ≤
          J.success n * J.CT n) ∧
      (∀ n j, J.smooth n j = true → j ∣ factorialScalar J n) ∧
      StageOneCutoffExpOne J.y :=
  ⟨W.gcdFail_eq, ⟨W.noFactorData⟩, W.success_ge_killed, W.scalarCover, W.cutoff⟩

/-! ## 4. Filling the Wave-43 fields -/

/-- **The Wave-43 block from the reduced kill data.**  The six kill-law fields
are exactly the derived theorems `gcdFail_eq`, `noFactorData`, the factorial
scalar, `success_ge_killed`, `scalarCover` and `cutoff`; the assembly
components and the budget are passed through.  This is the Hasse-free mirror of
`Cogentic.RandomizedL27KillData.Wave40KillData.toWave40`. -/
noncomputable def toWave43L27Inputs (W : Wave44L27Inputs J) :
    Wave43L27Inputs J where
  gcdFail_eq := W.gcdFail_eq
  noFactorData := W.noFactorData
  scalarM := factorialScalar J
  success_ge_killed := W.success_ge_killed
  scalarCover := W.scalarCover
  cutoff := W.cutoff
  hurwitz := W.hurwitz
  L1 := W.L1
  classInput := W.classInput
  l := W.l
  l_pos := W.l_pos
  l_one_lower := W.l_one_lower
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

/-- The constructor uses exactly the factorial scalar. -/
theorem toWave43L27Inputs_scalarM (W : Wave44L27Inputs J) :
    W.toWave43L27Inputs.scalarM = factorialScalar J := rfl

/-- The filled `gcdFail_eq` is the reduced singular-fraction field. -/
theorem toWave43L27Inputs_gcdFail_eq (W : Wave44L27Inputs J) :
    W.toWave43L27Inputs.gcdFail_eq = W.gcdFail_eq := rfl

/-- The filled no-factor data is assembled from the count entries. -/
theorem toWave43L27Inputs_noFactorData (W : Wave44L27Inputs J) :
    W.toWave43L27Inputs.noFactorData = W.noFactorData := rfl

/-- The filled scalar cover is the factorial cover. -/
theorem toWave43L27Inputs_scalarCover (W : Wave44L27Inputs J) :
    W.toWave43L27Inputs.scalarCover = W.scalarCover := rfl

/-- The filled killed/success containment is derived from `fullKill`. -/
theorem toWave43L27Inputs_success_ge_killed (W : Wave44L27Inputs J) :
    W.toWave43L27Inputs.success_ge_killed = W.success_ge_killed := rfl

/-- The block reassembled at the Wave-41 level. -/
noncomputable def toWave41L27Inputs (W : Wave44L27Inputs J) :
    Wave41L27Inputs J :=
  W.toWave43L27Inputs.toWave41L27Inputs

/-- The Wave-41 transport keeps the factorial scalar. -/
theorem toWave41L27Inputs_scalarM (W : Wave44L27Inputs J) :
    W.toWave41L27Inputs.scalarM = factorialScalar J := rfl

/-- The Wave-44 block derives the L27.1 ledger cap. -/
theorem loss_le_exp_ledger (W : Wave44L27Inputs J) :
    ∀ᶠ n : ℕ in atTop, J.loss n ≤ Real.exp (-(2 : ℝ) * scale n) :=
  W.toWave41L27Inputs.loss_le_exp_ledger

/-- The Wave-44 block derives the manuscript-rate cap. -/
theorem loss_le_exp_paper (W : Wave44L27Inputs J) :
    ∀ᶠ n : ℕ in atTop,
      J.loss n ≤ Real.exp (-((J.cRate / 2) * J.rate n)) :=
  W.toWave41L27Inputs.loss_le_exp_paper

/-- The two final L27.1 loss caps, with the literal ECM deficit `J.loss`. -/
theorem reduction (W : Wave44L27Inputs J) :
    J.DeuringLenstraCounts ∧
      (∀ᶠ n : ℕ in atTop, J.loss n ≤ Real.exp (-(2 : ℝ) * scale n)) ∧
      (∀ᶠ n : ℕ in atTop,
        J.loss n ≤ Real.exp (-((J.cRate / 2) * J.rate n))) :=
  W.toWave41L27Inputs.reduction

end Wave44L27Inputs

/-! ## 5. The Wave-44 ledger, record and endpoint -/

/-- **The Wave-44 ledger.**  It is the Wave-43 ledger at the reassembled
Wave-43 L27 block. -/
noncomputable def wave44Slots {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_finish : Wave44L27Inputs l27_data)
    (l30 : Wave31L30Inputs) (l34 : Wave39L34CanonicalInputs K ι N χ)
    (p1 : SubexpPrepassInput) : C5LossSlots :=
  wave43Slots line l19 l20_2 l20_4 l21 l27_data l27_finish.toWave43L27Inputs
    l30 l34 p1

/-- The Wave-44 ledger is definitionally the Wave-43 ledger at the filled
block. -/
theorem wave44Slots_eq_wave43Slots {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_finish : Wave44L27Inputs l27_data)
    (l30 : Wave31L30Inputs) (l34 : Wave39L34CanonicalInputs K ι N χ)
    (p1 : SubexpPrepassInput) :
    wave44Slots line l19 l20_2 l20_4 l21 l27_data l27_finish l30 l34 p1 =
      wave43Slots line l19 l20_2 l20_4 l21 l27_data
        l27_finish.toWave43L27Inputs l30 l34 p1 := rfl

/-- **The Wave-44 combined residual record.**  It is the Wave-43 record with the
L27 finish block replaced by the reduced `Wave44L27Inputs`.  All other fields,
including the literal C5 loss adapter, are copied verbatim. -/
structure PaperResidualFor44 (line : DirichletLZerosOnLine)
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
  /-- The L21.2 analytic input: Riemann hypothesis plus the central short
  interval count. -/
  l21 : Wave27L21Inputs
  /-- **The parent L27.1 ECM data without Hasse**: every `L27_1Inputs` field
  except `hasse`, with `hasseSupport` in its place. -/
  l27_data : L27_1SupportInputs
  /-- **The reduced L27 block**: the singular fraction, the no-factor counts,
  the log-free full-kill mass, the cutoff, the assembly components and the
  budget. -/
  l27_finish : Wave44L27Inputs l27_data
  /-- **L30 with the sharp count derived** from the Buchstab estimate and the
  odd-half parity fraction. -/
  l30 : Wave31L30Inputs
  /-- **L34 at the canonical Chebotarev count**. -/
  l34 : Wave39L34CanonicalInputs K ι N χ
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
  /-- Adapter: the concrete C5 loss is dominated by the Wave-44 ledger. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave44Slots line l19 l20_2 l20_4 l21 l27_data l27_finish
        l30 l34 p1).total n

namespace PaperResidualFor44

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **`PaperResidualFor44 → PaperResidualFor43`**, by filling the six Wave-43
kill-law fields with the derived theorems.  The loss adapter is unchanged: the
ledger is the Wave-43 ledger at the filled block. -/
noncomputable def toPaperResidualFor43
    (I : PaperResidualFor44 line K ι N χ E D) :
    PaperResidualFor43 line K ι N χ E D where
  l19 := I.l19
  l20_2 := I.l20_2
  l20_4 := I.l20_4
  l21 := I.l21
  l27_data := I.l27_data
  l27_finish := I.l27_finish.toWave43L27Inputs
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
    simpa only [wave44Slots] using I.loss_le n hN

/-- **`PaperResidualFor44 → FullyDischargedInputs`**, through the Wave-43
record. -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor44 line K ι N χ E D) : FullyDischargedInputs E D :=
  I.toPaperResidualFor43.toFullyDischargedInputs

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor44 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

/-! ### L27: the reduced block on the record -/

/-- The L27 loss of the Wave-44 record is exactly the actual ECM loss. -/
theorem l27_loss (I : PaperResidualFor44 line K ι N χ E D) (n : ℕ) :
    I.l27_finish.toWave41L27Inputs.toRatedLeaf.loss n = I.l27_data.loss n := rfl

/-- **The stage-one scalar is the explicit factorial**, not a residual field. -/
theorem l27_scalarM (I : PaperResidualFor44 line K ι N χ E D) :
    I.l27_finish.toWave43L27Inputs.scalarM = factorialScalar I.l27_data := rfl

/-- **The scalar cover is derived**, not a residual field. -/
theorem l27_scalarCover (I : PaperResidualFor44 line K ι N χ E D) :
    ∀ n j, I.l27_data.smooth n j = true →
      j ∣ factorialScalar I.l27_data n :=
  I.l27_finish.scalarCover

/-- **The killed/success containment is derived from `fullKill`.** -/
theorem l27_success_ge_killed (I : PaperResidualFor44 line K ι N χ E D) :
    ∀ n,
      I.l27_data.killedPointMass
        (fun n j => scalarKillCount (factorialScalar I.l27_data n) j) n ≤
        I.l27_data.success n * I.l27_data.CT n :=
  I.l27_finish.success_ge_killed

/-- **The no-factor structure is derived from the count entries.** -/
def l27_noFactorData (I : PaperResidualFor44 line K ι N χ E D) :
    PaperNoFactorCurveCount I.l27_data.p
      (fun n => 1 - I.l27_data.success n) :=
  I.l27_finish.noFactorData

/-- **The singular-curve probability is `1/p`**, derived from the fraction. -/
theorem l27_gcdFail_eq (I : PaperResidualFor44 line K ι N χ E D) :
    ∀ n, I.l27_data.gcdFail n = 1 / (I.l27_data.p n : ℝ) :=
  I.l27_finish.gcdFail_eq

/-- **The stage-one success law is derived** from the reduced kill data. -/
theorem l27_stageOne (I : PaperResidualFor44 line K ι N χ E D) :
    StageOneSuccess
      (smoothFraction I.l27_data.smooth I.l27_data.orderCount
        I.l27_data.orderTop)
      I.l27_data.y I.l27_data.success :=
  I.l27_finish.stageOneSuccess

/-- **The complete remaining L27 input reported by the Wave-44 block**: the
singular fraction, the no-factor count entries, the log-free full-kill mass, the
cutoff, the fifteen assembly components and the budget.  There is no `scalarM`,
no `scalarCover` and no scalar-indexed `success_ge_killed`. -/
theorem l27_remaining (I : PaperResidualFor44 line K ι N χ E D) :
    (∀ n, I.l27_data.gcdFail n =
        singularCurveFraction I.l27_data.p n) ∧
      (∀ n, 1 - I.l27_data.success n =
        (I.l27_finish.noFac n : ℝ) /
          (singularCurveTotal I.l27_data.p n : ℝ)) ∧
      (∀ n, singularCurveCount I.l27_data.p n ≤ I.l27_finish.noFac n) ∧
      FullKillSupportMass I.l27_data ∧
      StageOneCutoffExpOne I.l27_data.y ∧
      HurwitzClassNumberFormulaLower I.l27_finish.hurwitz
        I.l27_finish.L1 classNumberFormulaConstant ∧
      UnitWeightPositive I.l27_finish.classInput.weight ∧
      OrderClassNumberPositive I.l27_finish.classInput.classNumber ∧
      HurwitzDominatesWeightedClassNumber I.l27_finish.hurwitz
        I.l27_finish.classInput.classNumber I.l27_finish.classInput.weight ∧
      0 < I.l27_finish.l ∧
      (∀ D' : ℤ, IsFrobeniusDiscriminant D' →
        I.l27_finish.l ≤ I.l27_finish.L1 D') ∧
      0 < I.l27_finish.θ ∧
      (I.l27_data.κ ≤
        (classNumberFormulaConstant * I.l27_finish.l) *
          Real.sqrt I.l27_finish.θ) ∧
      CentralTraceWindow I.l27_data.p I.l27_data.smooth I.l27_finish.θ ∧
      (∀ n, (I.l27_data.p n).Prime) ∧
      (∀ n, WaterhouseWeightedModelCount (I.l27_data.p n)
        (I.l27_finish.p_prime n) I.l27_finish.hurwitz) ∧
      (∀ n j, rawCurveOrderCount I.l27_data.p I.l27_finish.p_prime n j ≤
        I.l27_data.orderCount n j) ∧
      JLineFiberInput I.l27_data.p I.l27_data.orderCount I.l27_data.orderTop ∧
      (∀ n, 4 ≤ I.l27_data.p n) ∧
      HasseSupport I.l27_data.orderCount I.l27_data.orderTop :=
  ⟨I.l27_finish.gcdFailCount,
    I.l27_finish.noFac_eq,
    I.l27_finish.bad_le_noFac,
    I.l27_finish.fullKill,
    I.l27_finish.cutoff,
    I.l27_finish.classInput.hurwitzFormulaLower,
    I.l27_finish.classInput.weight_pos,
    I.l27_finish.classInput.classNumber_pos,
    I.l27_finish.classInput.hurwitz_dominates,
    I.l27_finish.l_pos,
    I.l27_finish.l_one_lower,
    I.l27_finish.θ_pos,
    I.l27_finish.kappa_le,
    I.l27_finish.central_trace,
    I.l27_finish.p_prime,
    I.l27_finish.waterhouse_model,
    I.l27_finish.orderCount_dominates_raw,
    I.l27_finish.fiber,
    I.l27_finish.p_ge_four,
    I.l27_data.hasseSupport⟩

/-! ### L34, L30 and L21: unchanged from Wave 43 -/

/-- The L34 canonical count is the main term. -/
theorem l34_count_canonical (I : PaperResidualFor44 line K ι N χ E D) :
    I.l34.count = mainOf I.l34.liX I.l34.liBeta0 := rfl

/-- The Chebotarev residual is derived. -/
theorem l34_cheb_derived (I : PaperResidualFor44 line K ι N χ E D) :
    ChebotarevResidualInput I.l34.C I.l34.cZ (cutoff I.l34.T) I.l34.degree
      I.l34.count I.l34.liX I.l34.liBeta0 :=
  I.l34.cheb

/-- The L34 loss is exactly the actual probe miss. -/
theorem l34_loss_eq (I : PaperResidualFor44 line K ι N χ E D) (n : ℕ) :
    (I.l34.ratedLeaf line).loss n = I.l34.actualMiss n :=
  I.l34.ratedLeaf_loss_eq line n

/-- **The complete remaining L30 analytic input** is the Buchstab large-prime
estimate together with the odd-half parity fraction. -/
theorem l30_remaining (I : PaperResidualFor44 line K ι N χ E D) :
    BuchstabLargePrimeShortIntervalLower I.l30.counts.c I.l30.counts.p
        I.l30.counts.ε ∧
      CentralOddHalfParity I.l30.counts.θ I.l30.counts.p I.l30.counts.ε :=
  ⟨I.l30.counts.hbuchstab, I.l30.counts.hparity⟩

/-- **The complete remaining L21.2 analytic input** is the Riemann hypothesis
and the central short count. -/
theorem l21_remaining (I : PaperResidualFor44 line K ι N χ E D) :
    RiemannZetaZerosOnLine ∧
      ShortIntervalSmoothCountLower elementaryX elementaryC elementaryX :=
  ⟨I.l21.zetaRH, I.l21.localCount⟩

end PaperResidualFor44

/-! ## 6. Schedule form and the K/E-generic endpoint -/

/-- **The schedule-indexed form of the Wave-44 record.** -/
abbrev PaperResidualFor44Schedule (line : DirichletLZerosOnLine)
    (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i))
    (E : ∀ _s n, 3 ≤ n → HardEpochData n) (D : ℝ)
    (s : BalancedRationalSchedule) :=
  PaperResidualFor44 line K ι N χ (E s) D

/-- **Wave-44 paper endpoint.**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`,
every explicit abelian factorization, and every balanced-schedule epoch family
`E` carrying a `PaperResidualFor44 line K ι N χ (E s) D` record, the kernel
driver outputs a permutation of `n.primeFactorsList` with expected serialized
bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

The L27 block of the record is the reduced `Wave44L27Inputs`: the singular
fraction and the no-factor counts replace `gcdFail_eq` and `noFactorData`, the
log-free full-kill mass replaces the scalar-indexed `success_ge_killed`, and the
stage-one scalar and its cover are the explicit factorial and its theorem.  The
assembly components, the cutoff and the budget are retained. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave44Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor44 line K ι N χ (E s) D) →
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
    serialized_assembled_balancedEnvelopeInfimum_from_wave43Inputs line
  refine ⟨k, sound, ?_⟩
  intro K instK instNF ι instF instDec N instN χ E hI
  exact hmain K ι N χ E fun s D hvalid =>
    (hI s D hvalid).toPaperResidualFor43

/-! ## 7. Residual accounting -/

/-- The field names of the reduced kill bundle.  They are exactly the
`Wave40KillData` field names of `Cogentic.RandomizedL27KillData`. -/
def wave44KillFieldNames : List String :=
  ["gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff"]

theorem wave44KillFieldNames_length : wave44KillFieldNames.length = 6 := rfl

/-- **The reduced bundle has the Wave-40 kill-data shape.** -/
theorem wave44KillFieldNames_eq_wave40 :
    wave44KillFieldNames = wave40KillDataFieldNames := rfl

/-- The fifteen assembly components of the block, in declaration order. -/
def wave44AssemblyFieldNames : List String :=
  ["hurwitz", "L1", "classInput", "l", "l_pos", "l_one_lower", "θ", "θ_pos",
   "kappa_le", "central_trace", "p_prime", "waterhouse_model",
   "orderCount_dominates_raw", "fiber", "p_ge_four"]

theorem wave44AssemblyFieldNames_length :
    wave44AssemblyFieldNames.length = 15 := rfl

/-- The field names of `Wave44L27Inputs`, in declaration order: the six reduced
kill-law entries, the fifteen assembly components, and the budget. -/
def wave44L27FieldNames : List String :=
  ["gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
   "hurwitz", "L1", "classInput", "l", "l_pos", "l_one_lower", "θ", "θ_pos",
   "kappa_le", "central_trace", "p_prime", "waterhouse_model",
   "orderCount_dominates_raw", "fiber", "p_ge_four", "budget"]

theorem wave44L27FieldNames_length : wave44L27FieldNames.length = 22 := rfl

/-- **The block is exactly the reduced kill data, the assembly components and
the budget.** -/
theorem wave44L27FieldNames_exact :
    wave44L27FieldNames =
      wave44KillFieldNames ++ wave44AssemblyFieldNames ++ ["budget"] := rfl

/-- **Neither `scalarM` nor `scalarCover` is a field of the reduced block.** -/
theorem wave44L27_no_scalar_fields :
    wave44L27FieldNames.all
        (fun s => decide (s ≠ "scalarM" ∧ s ≠ "scalarCover")) = true := by
  decide

/-- **`success_ge_killed` is replaced by the log-free `fullKill`.** -/
theorem wave44L27_fullKill_entry :
    wave44L27FieldNames.contains "fullKill" = true := by
  decide

/-- **`gcdFail_eq` is replaced by the concrete singular count.** -/
theorem wave44L27_gcdFailCount_entry :
    wave44L27FieldNames.contains "gcdFailCount" = true := by
  decide

/-- The field names of `PaperResidualFor44`; there is no `l18_4` field. -/
def wave44FieldNames : List String :=
  ["l19", "l20_2", "l20_4", "l21", "l27_data", "l27_finish",
   "l30", "l34", "p1", "c1", "c2", "c3", "c4", "concrete", "concrete_eq",
   "c5Data", "loss_le"]

theorem wave44FieldNames_length : wave44FieldNames.length = 17 := rfl

/-- The record carries no L18.4 hypothesis; the certificate is constructed from
the GRH input `line`. -/
theorem wave44_no_l18_4 :
    wave44FieldNames.all (fun s => decide (s ≠ "l18_4")) = true := by
  decide

/-- **The exact Wave-44 residual list.**

Relative to Wave 43, the five entries `gcdFail_eq`, `noFactorData`, `scalarM`,
`success_ge_killed` and `scalarCover` are gone.  They are replaced by
`gcdFailCount`, `noFac`, `noFac_eq`, `bad_le_noFac` and `fullKill`; the cutoff
and every other entry is unchanged.  In particular there is no `scalarM` and no
`scalarCover`: the scalar is the explicit factorial and the cover is a theorem.
The list still contains `hasseSupport`, the Wave-31 Buchstab/parity, the
Wave-27 `{RH, count}` input, the assembly components, the budget arithmetic, the
factorization and the Wave-38 range arithmetic. -/
def wave44RemainingFieldNames : List String :=
  ["zetaRH", "localCount", "hbuchstab", "hparity",
   "hurwitz", "L1", "classInput", "l", "l_pos", "l_one_lower", "θ", "θ_pos",
   "kappa_le", "central_trace", "p_prime", "waterhouse_model",
   "orderCount_dominates_raw", "fiber", "p_ge_four",
   "hasseSupport",
   "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
   "budgetArithmetic",
   "factorization", "cZ_pos", "rangeArithmetic",
   "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"]

theorem wave44RemainingFieldNames_exact :
    wave44RemainingFieldNames =
      ["zetaRH", "localCount", "hbuchstab", "hparity",
       "hurwitz", "L1", "classInput", "l", "l_pos", "l_one_lower", "θ", "θ_pos",
       "kappa_le", "central_trace", "p_prime", "waterhouse_model",
       "orderCount_dominates_raw", "fiber", "p_ge_four",
       "hasseSupport",
       "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
       "budgetArithmetic",
       "factorization", "cZ_pos", "rangeArithmetic",
       "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"] :=
  rfl

theorem wave44RemainingFieldNames_length :
    wave44RemainingFieldNames.length = 39 := rfl

/-- **`scalarM` is no longer a residual entry.** -/
theorem wave44_no_scalarM_residual :
    wave44RemainingFieldNames.all (fun s => decide (s ≠ "scalarM")) = true := by
  decide

/-- **`scalarCover` is no longer a residual entry.** -/
theorem wave44_no_scalarCover_residual :
    wave44RemainingFieldNames.all (fun s => decide (s ≠ "scalarCover")) = true := by
  decide

/-- The scalar-indexed `success_ge_killed` is no longer a residual entry. -/
theorem wave44_no_success_ge_killed_residual :
    wave44RemainingFieldNames.all
      (fun s => decide (s ≠ "success_ge_killed")) = true := by
  decide

/-- The packaged no-factor structure is no longer a residual entry. -/
theorem wave44_no_noFactorData_residual :
    wave44RemainingFieldNames.all
      (fun s => decide (s ≠ "noFactorData")) = true := by
  decide

/-- The packaged singular equality is replaced by the concrete count. -/
theorem wave44_no_gcdFail_eq_residual :
    wave44RemainingFieldNames.all (fun s => decide (s ≠ "gcdFail_eq")) = true := by
  decide

/-- The five Wave-43 kill-law names replaced by the reduced bundle. -/
def wave44ReplacedNames : List String :=
  ["gcdFail_eq", "noFactorData", "scalarM", "success_ge_killed", "scalarCover"]

theorem wave44ReplacedNames_length : wave44ReplacedNames.length = 5 := rfl

/-- **Every Wave-43 residual entry other than the five replaced names remains in
the Wave-44 list.** -/
theorem wave44_contains_wave43_except_replaced :
    (wave43RemainingFieldNames.filter
        (fun s => decide (s ≠ "gcdFail_eq" ∧ s ≠ "noFactorData" ∧
          s ≠ "scalarM" ∧ s ≠ "success_ge_killed" ∧ s ≠ "scalarCover"))).all
      (fun s => wave44RemainingFieldNames.contains s) = true := by
  decide

/-- **The Wave-44 list is not obtained by leaving the five opaque names in
place.** -/
theorem wave44_removes_exactly :
    wave43RemainingFieldNames.all
        (fun s => decide (s ≠ "gcdFail_eq" ∧ s ≠ "noFactorData" ∧
          s ≠ "scalarM" ∧ s ≠ "success_ge_killed" ∧ s ≠ "scalarCover")) = false ∧
      wave44RemainingFieldNames.all
        (fun s => decide (s ≠ "gcdFail_eq" ∧ s ≠ "noFactorData" ∧
          s ≠ "scalarM" ∧ s ≠ "success_ge_killed" ∧ s ≠ "scalarCover")) = true := by
  decide

/-- **All six reduced kill-law entries are present.** -/
theorem wave44_kill_law_entries :
    wave44RemainingFieldNames.contains "gcdFailCount" = true ∧
      wave44RemainingFieldNames.contains "noFac" = true ∧
      wave44RemainingFieldNames.contains "noFac_eq" = true ∧
      wave44RemainingFieldNames.contains "bad_le_noFac" = true ∧
      wave44RemainingFieldNames.contains "fullKill" = true ∧
      wave44RemainingFieldNames.contains "cutoff" = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The support replacement is present. -/
theorem wave44_hasseSupport_residual :
    wave44RemainingFieldNames.contains "hasseSupport" = true := by
  decide

/-- The budget bundle is the replacement residual entry. -/
theorem wave44_budgetArithmetic_residual :
    wave44RemainingFieldNames.contains "budgetArithmetic" = true := by
  decide

/-- **None of the derived L27 entries is a block field.** -/
theorem wave44_no_derived_l27_fields :
    wave44L27FieldNames.all (fun s => decide (s ≠ "siegel_lower")) = true ∧
      wave44L27FieldNames.all (fun s => decide (s ≠ "deuringLenstraCounts")) = true ∧
      wave44L27FieldNames.all (fun s => decide (s ≠ "curveBudget")) = true ∧
      wave44L27FieldNames.all (fun s => decide (s ≠ "logFactorSubexp")) = true ∧
      wave44L27FieldNames.all (fun s => decide (s ≠ "stageOneSuccess")) = true ∧
      wave44L27FieldNames.all (fun s => decide (s ≠ "pointKill")) = true ∧
      wave44L27FieldNames.all (fun s => decide (s ≠ "kill_mass")) = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## 8. Axiom audit -/

#print axioms smooth_order_dvd_factorialScalar
#print axioms noFactorCurveCountOfCounts_support
#print axioms Wave44L27Inputs.gcdFail_eq
#print axioms Wave44L27Inputs.noFactorData
#print axioms Wave44L27Inputs.success_le_one_sub_inv
#print axioms Wave44L27Inputs.scalarCover
#print axioms Wave44L27Inputs.success_ge_killed
#print axioms Wave44L27Inputs.stageOneSuccess
#print axioms Wave44L27Inputs.kill_data_recovered
#print axioms Wave44L27Inputs.toWave43L27Inputs
#print axioms Wave44L27Inputs.toWave43L27Inputs_scalarM
#print axioms Wave44L27Inputs.toWave41L27Inputs
#print axioms Wave44L27Inputs.loss_le_exp_ledger
#print axioms Wave44L27Inputs.loss_le_exp_paper
#print axioms Wave44L27Inputs.reduction
#print axioms wave44Slots
#print axioms wave44Slots_eq_wave43Slots
#print axioms PaperResidualFor44.toPaperResidualFor43
#print axioms PaperResidualFor44.toFullyDischargedInputs
#print axioms PaperResidualFor44.nonempty_fullyDischargedInputs
#print axioms PaperResidualFor44.l27_scalarM
#print axioms PaperResidualFor44.l27_scalarCover
#print axioms PaperResidualFor44.l27_success_ge_killed
#print axioms PaperResidualFor44.l27_remaining
#print axioms serialized_assembled_balancedEnvelopeInfimum_from_wave44Inputs
#print axioms wave44RemainingFieldNames_exact
#print axioms wave44_contains_wave43_except_replaced
#print axioms wave44_removes_exactly
#print axioms wave44_no_scalarM_residual
#print axioms wave44_no_scalarCover_residual

end Cogentic.RandomizedPaperEndpointWave44
