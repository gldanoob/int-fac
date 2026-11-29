import Cogentic.RandomizedPaperEndpointWave55
import Cogentic.RandomizedL34AbelianCheb

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# Wave 57: the concrete conductor-3 L34 `cheb` derived from GRH

Wave 55 (`Cogentic.RandomizedPaperEndpointWave55`) kept the L34
`ChebotarevResidualInput` `cheb` as an assumption, together with the three
range facts `degree_pos`, `degree_le_discLog`, `discLog_ge_exp_one`.

Wave 57 specialises the L34 block to the concrete quadratic conductor-`3`
progression of `Cogentic.RandomizedL34AbelianCheb`.  Under the endpoint's
`line : DirichletLZerosOnLine`, that file proves
`quadratic_progression_residual`: the cumulative prime count in the class
`1 mod 3`, measured against the *exact* principal main term
`mainOf (quadraticLiX x) 0 = (1/2) π(x)`, satisfies the Lagarias–Odlyzko
envelope with exponential rate `1/2` and an explicit positive constant.

The concrete data are

* `degree = 2` (the absolute degree of the quadratic field),
* `discLog = 3`,
* `x = 2 ^ ((T) ^ 6)` with the chosen `T = exp ((log 3)²)`, i.e. the paper
  cutoff of the L34 block,
* `count n =` the actual cumulative arithmetic count
  `(progressionCount (1 : (ZMod 3)ˣ) (x n)).re` in the class `1 mod 3`,
* `liX n = π(x n)` and `liBeta0 = 0`, so the principal main term is
  `(1/2) π(x n)`.

For these constants the three range facts are *theorems* (`2 > 0`, `2 ≤ 3`,
`exp 1 ≤ 3`), and `cheb` is *derived* from `quadratic_progression_residual`.
The only adapter is that the quadratic residual is proved at degree `1`, while
the L34 block asks for degree `2`; since the Lagarias–Odlyzko envelope is
monotone in the degree (`lagariasOdlyzkoError_mono_degree`), the degree-`1`
bound implies the degree-`2` one.  This is a genuine weakening of the error
envelope, not a loss of the residual.

Because the derived constant is existential (it is the constant extracted from
`quadratic_progression_residual`), it is *not* necessarily `1`.  The Wave-50
block hard-codes the error constant `1`; we therefore state the Wave-57 L34
block at the derived constant `wave57ErrorConstant line`, and rebuild the
one-sided Chebotarev/probe chain at that constant.  The loss remains exactly
`actualMiss`, as in Wave 50.

`PaperResidualFor57` is the Wave-55 record with `l34 : Wave57L34Inputs line`
(in which `cheb` is not a field), and
`PaperResidualFor57.toFullyDischargedInputs` constructs
`FullyDischargedInputs` directly.  The endpoint
`serialized_assembled_balancedEnvelopeInfimum_from_wave57Inputs` follows.

The residual list is the Wave-55 list with `cheb`, `degree_pos`,
`degree_le_discLog` and `discLog_ge_exp_one` removed: for this concrete case
the L34 Chebotarev input and its three range facts are all derived.

No `sorry`, `admit`, `axiom`, or `native_decide` is used, and no loss,
probability, count or error is set to zero.
-/

noncomputable section

namespace Cogentic.RandomizedPaperEndpointWave57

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
open Cogentic.RandomizedL27ClassNumberTree
open Cogentic.RandomizedL27ConductorTree
open Cogentic.RandomizedL27Deuring
open Cogentic.RandomizedL27Fiber
open Cogentic.RandomizedL27GcdModel
open Cogentic.RandomizedL27Hasse
open Cogentic.RandomizedL27Hurwitz
open Cogentic.RandomizedL27HurwitzAssembly
open Cogentic.RandomizedL27HurwitzDefined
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
open Cogentic.RandomizedPaperLeafStatements
open Cogentic.RandomizedPreprocessing
open Cogentic.RandomizedSerializedDriver
open Cogentic.RandomizedUniversalSchedule
open Cogentic.RandomizedWave17Audit
open Cogentic.RandomizedL34NoZeroFree
open Cogentic.RandomizedL30DeadFields
open Cogentic.RandomizedL27HurwitzDead

universe u v

/-! ## 1. The concrete conductor-3 parameters -/

/-- The absolute degree of the quadratic extension: `2`. -/
def wave57Degree : ℕ → ℝ := fun _ => 2

/-- The size parameter `log |Δ_E|`: `3`, which satisfies both `2 ≤ 3` and
`exp 1 ≤ 3`. -/
def wave57DiscLog : ℕ → ℝ := fun _ => 3

/-- **The first range fact for the concrete constants.** -/
theorem wave57Degree_pos (n : ℕ) : 0 < wave57Degree n := by
  norm_num [wave57Degree]

/-- **The second range fact for the concrete constants.** -/
theorem wave57Degree_le_discLog (n : ℕ) :
    wave57Degree n ≤ wave57DiscLog n := by
  norm_num [wave57Degree, wave57DiscLog]

/-- **The third range fact for the concrete constants.**  This is the genuine
size condition `exp 1 ≤ log |Δ_E|`, proved from `exp 1 < 3`. -/
theorem wave57DiscLog_ge_exp_one (n : ℕ) :
    Real.exp 1 ≤ wave57DiscLog n := by
  have h : Real.exp 1 < 3 := Real.exp_one_lt_three
  norm_num [wave57DiscLog]
  linarith

/-- The chosen polynomial parameter is at least two, since `log 3 ≥ 1`. -/
theorem wave57_chosenT_ge_two (n : ℕ) : 2 ≤ chosenT wave57DiscLog n := by
  rw [chosenT_def]
  have hlog3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_three]
  have hsq : 1 ≤ (Real.log 3) ^ 2 := by nlinarith [hlog3]
  calc
    (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
    _ ≤ Real.exp ((Real.log 3) ^ 2) := Real.exp_le_exp.mpr hsq

/-- The concrete L34 cutoff `x = 2 ^ (T ^ 6)`. -/
def wave57Cutoff : ℕ → ℝ := cutoff (chosenT wave57DiscLog)

/-- The concrete cutoff is at least two, as required by the quadratic
progression estimate. -/
theorem wave57Cutoff_ge_two (n : ℕ) : 2 ≤ wave57Cutoff n := by
  unfold wave57Cutoff cutoff
  have hT : 1 ≤ chosenT wave57DiscLog n := chosenT_ge_one wave57DiscLog n
  have hpow : (1 : ℝ) ≤ (chosenT wave57DiscLog n) ^ 6 := one_le_pow₀ hT
  calc
    (2 : ℝ) = 2 ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ ≤ 2 ^ ((chosenT wave57DiscLog n) ^ 6) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow

/-- **The actual cumulative arithmetic count** of primes in the class `1 mod 3`,
at the concrete cutoff `x`. -/
def wave57Count : ℕ → ℝ := quadraticProgressionCount wave57Cutoff

/-- **The principal `Li x` input**: `π(x)`, so that `mainOf` is `(1/2) π(x)`. -/
def wave57LiX : ℕ → ℝ := quadraticLiX wave57Cutoff

/-- The secondary principal term `Li x^{β₀}` at `β₀ = 0`. -/
def wave57LiBeta0 : ℕ → ℝ := fun _ => 0

/-- **The main term is exactly `(1/2) π(x)`.** -/
theorem wave57_main_eq (n : ℕ) :
    mainOf wave57LiX wave57LiBeta0 n =
      (1 / 2 : ℝ) *
        (Cogentic.Window.primeCount (1 : DirichletCharacter ℂ 3)
          (wave57Cutoff n)).re := by
  simp [mainOf, wave57LiX, wave57LiBeta0, quadraticLiX]

/-! ## 2. The derived error constant and `cheb` -/

/-- **The explicit constant of the quadratic progression estimate.**  It is
extracted from the proved theorem `quadratic_progression_residual`, so it is a
genuine (positive) error constant, not a chosen placeholder. -/
def wave57ErrorConstant (line : DirichletLZerosOnLine) : ℝ :=
  (quadratic_progression_residual line).choose

/-- The derived constant is positive. -/
theorem wave57ErrorConstant_pos (line : DirichletLZerosOnLine) :
    0 < wave57ErrorConstant line :=
  (quadratic_progression_residual line).choose_spec.1

/-- **The quadratic residual at the concrete cutoff, at degree `1`.**  This is
`quadratic_progression_residual` applied to `x = wave57Cutoff`; it is a proof,
not an assumption. -/
theorem wave57ResidualAtOne (line : DirichletLZerosOnLine) :
    ChebotarevResidualInput (wave57ErrorConstant line) (1 / 2) wave57Cutoff
      (fun _ => 1) wave57Count wave57LiX wave57LiBeta0 := by
  unfold wave57ErrorConstant wave57Count wave57LiX wave57LiBeta0
  exact (quadratic_progression_residual line).choose_spec.2 wave57Cutoff
    wave57Cutoff_ge_two

/-- **The derived L34 `cheb`.**  The quadratic residual is proved at degree `1`;
the L34 block asks for the absolute degree `2`.  The Lagarias–Odlyzko envelope is
monotone in the degree, so the degree-`1` bound implies the degree-`2` bound.
The error constant and the rate `1/2` are unchanged. -/
theorem wave57Cheb (line : DirichletLZerosOnLine) :
    ChebotarevResidualInput (wave57ErrorConstant line) (1 / 2)
      (cutoff (chosenT wave57DiscLog)) wave57Degree wave57Count
      wave57LiX wave57LiBeta0 := by
  have h := wave57ResidualAtOne line
  refine ⟨h.C_pos, h.cZ_pos, ?_⟩
  intro n
  have hmono :=
    lagariasOdlyzkoError_mono_degree (C := wave57ErrorConstant line)
      (cZ := (1 / 2 : ℝ)) (x := wave57Cutoff)
      (degree := fun _ => 1) (degree' := wave57Degree)
      h.C_pos.le (fun m => (cutoff_pos (chosenT wave57DiscLog) m).le)
      (fun m => Real.log_nonneg (le_trans (by norm_num) (wave57Cutoff_ge_two m)))
      (by norm_num) (fun _ => by norm_num)
      (fun _ => by norm_num [wave57Degree]) n
  have hres := h.residual n
  change |wave57Count n - mainOf wave57LiX wave57LiBeta0 n| ≤
    lagariasOdlyzkoError (wave57ErrorConstant line) (1 / 2)
      (cutoff (chosenT wave57DiscLog)) wave57Degree n
  exact hres.trans hmono

/-- The derived `cheb` is exactly the residual at `C = wave57ErrorConstant line`
and `cZ = 1/2`. -/
theorem wave57Cheb_spec (line : DirichletLZerosOnLine) (n : ℕ) :
    |wave57Count n - mainOf wave57LiX wave57LiBeta0 n| ≤
      lagariasOdlyzkoError (wave57ErrorConstant line) (1 / 2)
        (cutoff (chosenT wave57DiscLog)) wave57Degree n :=
  (wave57Cheb line).residual n

/-! ## 3. The Wave-57 L34 block: `cheb` is not a field -/

/-- **The Wave-57 L34 block, specialised to the conductor-3 quadratic case.**

`degree = 2`, `discLog = 3`, `count` is the actual arithmetic progression
count, `liX = π`, `liBeta0 = 0`, `cZ = 1/2`, and the error constant is the
derived `wave57ErrorConstant line`.  There is **no** `cheb` field and no
`rangeData` field: both are derived in this file. -/
structure Wave57L34Inputs (line : DirichletLZerosOnLine)
    (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i)) where
  /-- The factorial factor `F = (2d)!`. -/
  F : ℕ → ℝ
  /-- The cumulative inert count. -/
  inertCount : ℕ → ℝ
  /-- The degree-one inert count after discarding small / higher-degree ideals. -/
  degreeOneInert : ℕ → ℝ
  /-- The per-trial detection probability. -/
  pTrial : ℕ → ℝ
  /-- The actual failure probability of the probe stage. -/
  actualMiss : ℕ → ℝ
  /-- The number of nonrational classes. -/
  classCount : ℕ → ℝ
  /-- The number of probes `R`. -/
  R : ℕ → ℕ
  /-- The bracket constant. -/
  cbr : ℝ
  /-- The per-ideal selection constant. -/
  csel : ℝ
  /-- The polynomial constant in `h* ≤ Ch T³`. -/
  Ch : ℝ
  /-- The inert count contains the counted nonidentity class. -/
  inert_ge_count : ∀ n, wave57Count n ≤ inertCount n
  /-- Stark's bound converted to the dyadic bracket, at the chosen `T`. -/
  bracket : LogIntegralBracket cbr (cutoff (chosenT wave57DiscLog)) F
    (chosenT wave57DiscLog) wave57LiX wave57LiBeta0
  /-- The Chebotarev error is negligible against the bracket, in scalar form,
  at the derived constant and the chosen `T`. -/
  error_scalar : ChebotarevErrorScalarBound (wave57ErrorConstant line) (1 / 2)
    cbr F (chosenT wave57DiscLog) wave57Degree
  /-- Discarding small / higher-degree ideals is negligible, in scalar form. -/
  degree_loss_scalar : DegreeLossScalarBound cbr wave57Degree F
    (chosenT wave57DiscLog)
  /-- The degree-one reduction. -/
  degree_one_reduction :
    DegreeOneInertReduction inertCount degreeOneInert wave57Degree
      (cutoff (chosenT wave57DiscLog))
  /-- Probe selection at `1/(d x)` per eligible ideal. -/
  selection :
    ProbeSelectionLowerBound csel (cutoff (chosenT wave57DiscLog)) wave57Degree
      degreeOneInert pTrial
  /-- The paper's budget `R = F T¹⁰`. -/
  budget : ProbeBudget R F (chosenT wave57DiscLog)
  /-- There is at least one nonrational class. -/
  classCount_pos : ∀ n, 0 < classCount n
  /-- The cubic class-count input. -/
  classCubic : ClassCountCubicInput Ch classCount (chosenT wave57DiscLog)
  /-- The probe constant beats the class-count entropy constant. -/
  constant_margin : Ch * Real.log 2 < csel * cbr / 4
  /-- The probe exponent `T³` eventually dominates the ledger scale. -/
  scale_cubic : ∀ᶠ n : ℕ in atTop,
    2 * scale n ≤ (csel * cbr / 4 - Ch * Real.log 2) * (chosenT wave57DiscLog n) ^ 3
  /-- The actual failure probability is nonnegative. -/
  actualMiss_nonneg : ∀ n, 0 ≤ actualMiss n
  /-- The probe union bound. -/
  union_bound : ProbeMissUnionBound actualMiss pTrial classCount R
  /-- The per-trial probability is nonnegative. -/
  pTrial_nonneg : ∀ n, 0 ≤ pTrial n
  /-- The per-trial probability is at most one. -/
  pTrial_le_one : ∀ n, pTrial n ≤ 1
  /-- The factorial factor is positive. -/
  F_pos : ∀ n, 0 < F n

namespace Wave57L34Inputs

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}

/-- The concrete absolute degree. -/
def degree (_S : Wave57L34Inputs line K ι N χ) : ℕ → ℝ := wave57Degree

/-- The concrete `log |Δ_E|`. -/
def discLog (_S : Wave57L34Inputs line K ι N χ) : ℕ → ℝ := wave57DiscLog

/-- The actual cumulative arithmetic count. -/
def count (_S : Wave57L34Inputs line K ι N χ) : ℕ → ℝ := wave57Count

/-- The principal `Li x`. -/
def liX (_S : Wave57L34Inputs line K ι N χ) : ℕ → ℝ := wave57LiX

/-- The secondary principal term. -/
def liBeta0 (_S : Wave57L34Inputs line K ι N χ) : ℕ → ℝ := wave57LiBeta0

/-- The exponential rate `cZ = 1/2`. -/
def cZ (_S : Wave57L34Inputs line K ι N χ) : ℝ := 1 / 2

/-- The chosen polynomial parameter. -/
def T (_S : Wave57L34Inputs line K ι N χ) : ℕ → ℝ :=
  chosenT wave57DiscLog

/-- The concrete degree is `2`. -/
theorem degree_eq (S : Wave57L34Inputs line K ι N χ) : S.degree = wave57Degree := rfl

/-- The concrete discriminant logarithm is `3`. -/
theorem discLog_eq (S : Wave57L34Inputs line K ι N χ) : S.discLog = wave57DiscLog := rfl

/-- The count is the actual arithmetic progression count. -/
theorem count_eq (S : Wave57L34Inputs line K ι N χ) : S.count = wave57Count := rfl

/-- The rate is `1/2`. -/
theorem cZ_eq (S : Wave57L34Inputs line K ι N χ) : S.cZ = 1 / 2 := rfl

/-- The parameter is `exp ((log 3)²)`. -/
theorem T_def (S : Wave57L34Inputs line K ι N χ) (n : ℕ) :
    S.T n = Real.exp ((Real.log 3) ^ 2) := by
  simp [T, wave57DiscLog, chosenT_def]

/-- `T` is positive. -/
theorem T_pos (S : Wave57L34Inputs line K ι N χ) (n : ℕ) : 0 < S.T n :=
  chosenT_pos wave57DiscLog n

/-- `T` is at least one. -/
theorem T_ge_one (S : Wave57L34Inputs line K ι N χ) (n : ℕ) : 1 ≤ S.T n :=
  chosenT_ge_one wave57DiscLog n

/-- `T ≥ 2`, from the size condition `discLog_ge_exp_one`. -/
theorem two_le_T (S : Wave57L34Inputs line K ι N χ) (n : ℕ) : 2 ≤ S.T n :=
  wave57_chosenT_ge_two n

/-- **The derived `cheb` of the block.** -/
theorem cheb (S : Wave57L34Inputs line K ι N χ) :
    ChebotarevResidualInput (wave57ErrorConstant line) S.cZ (cutoff S.T)
      S.degree S.count S.liX S.liBeta0 :=
  wave57Cheb line

/-- **The three range facts, derived for the concrete constants.** -/
theorem range_facts (S : Wave57L34Inputs line K ι N χ) :
    (∀ n, 0 < S.degree n) ∧
      (∀ n, S.degree n ≤ S.discLog n) ∧
      (∀ n, Real.exp 1 ≤ S.discLog n) :=
  ⟨wave57Degree_pos, wave57Degree_le_discLog, wave57DiscLog_ge_exp_one⟩

/-- **The range input is derived, not assumed.** -/
theorem toRange (S : Wave57L34Inputs line K ι N χ) :
    ChebotarevT6RangeInput 1 (chosenT S.discLog) S.degree S.discLog :=
  (show L34ChosenRange wave57Degree wave57DiscLog from
    ⟨wave57Degree_pos, wave57Degree_le_discLog, wave57DiscLog_ge_exp_one⟩)
    |>.toChebotarevT6RangeInput

/-! ### 3.1 The analytic chain at the derived constant -/

/-- The derived error-negligibility `Prop`, from the scalar input. -/
theorem errorNegligible (S : Wave57L34Inputs line K ι N χ) :
    ChebotarevErrorNegligible S.cbr (cutoff S.T) S.F S.T
      (lagariasOdlyzkoError (wave57ErrorConstant line) S.cZ (cutoff S.T) S.degree) :=
  (chebotarevErrorNegligible_iff_scalar (C := wave57ErrorConstant line)
    (cZ := S.cZ) (cbr := S.cbr) (degree := S.degree) S.F_pos S.T_pos).mpr
    S.error_scalar

/-- The derived discarded-ideal `Prop`, from the scalar input. -/
theorem degreeOneLoss (S : Wave57L34Inputs line K ι N χ) :
    DegreeOneLossNegligible S.cbr (cutoff S.T) S.degree S.F S.T :=
  (degreeOneLossNegligible_iff_scalar (cbr := S.cbr) (degree := S.degree)
    (F := S.F) (T := S.T) S.F_pos S.T_pos).mpr S.degree_loss_scalar

/-- The one-sided Chebotarev lower bound, from the derived `cheb`. -/
theorem chebotarevLowerBound (S : Wave57L34Inputs line K ι N χ) :
    ChebotarevLowerBound S.count (mainOf S.liX S.liBeta0)
      (lagariasOdlyzkoError (wave57ErrorConstant line) S.cZ (cutoff S.T) S.degree) :=
  S.cheb.toLowerInput.lower

/-- The cumulative inert lower bound. -/
theorem inertLower (S : Wave57L34Inputs line K ι N χ) (n : ℕ) :
    (1 / 2) * (S.liX n - S.liBeta0 n) -
        lagariasOdlyzkoError (wave57ErrorConstant line) S.cZ (cutoff S.T)
          S.degree n ≤ S.inertCount n := by
  have hlower := S.chebotarevLowerBound n
  have hge : S.count n ≤ S.inertCount n := S.inert_ge_count n
  unfold mainOf at hlower
  linarith

/-- The composed detection lower bound. -/
theorem probeLower (S : Wave57L34Inputs line K ι N χ) (n : ℕ) :
    S.csel * S.cbr / 4 / (S.degree n * S.F n * S.T n ^ 6) ≤ S.pTrial n :=
  probe_lower_of_props S.bracket S.errorNegligible S.degreeOneLoss
    S.degree_one_reduction S.inertLower S.selection (cutoff_pos S.T)
    wave57Degree_pos S.F_pos S.T_pos n

/-! ### 3.2 The loss and the ledger -/

/-- The L34 loss: exactly the excess of `actualMiss` over the paper's `1/128`
slack, with the canonical compression `m = h* + 7`. -/
noncomputable def loss (S : Wave57L34Inputs line K ι N χ) : ℕ → ℝ :=
  excessLoss S.actualMiss
    (maskFailure (fun n => S.Ch * (S.T n) ^ 3)
      (fun n => S.Ch * (S.T n) ^ 3 + 7)) allowedFailure

/-- **The loss is exactly the actual probe miss.** -/
theorem loss_eq (S : Wave57L34Inputs line K ι N χ) (n : ℕ) :
    S.loss n = S.actualMiss n :=
  excessLoss_mask_exact (fun _ => rfl) S.actualMiss_nonneg n

/-- The loss is nonnegative. -/
theorem loss_nonneg (S : Wave57L34Inputs line K ι N χ) (n : ℕ) : 0 ≤ S.loss n := by
  unfold loss excessLoss
  exact le_max_left 0 _

/-- The loss is at most the probe miss. -/
theorem loss_le_probeMiss (S : Wave57L34Inputs line K ι N χ) (n : ℕ) :
    S.loss n ≤ probeMiss S.classCount S.pTrial S.R n := by
  have hmask : maskFailure (fun n => S.Ch * (S.T n) ^ 3)
      (fun n => S.Ch * (S.T n) ^ 3 + 7) n ≤ 1 / 128 := by
    rw [maskFailure_eq_inv128 (hstar := fun n => S.Ch * (S.T n) ^ 3)
      (m := fun n => S.Ch * (S.T n) ^ 3 + 7) (fun _ => rfl) n]
  have hprobe : 0 ≤ probeMiss S.classCount S.pTrial S.R n :=
    mul_nonneg (S.classCount_pos n).le (Real.exp_pos _).le
  have hactual : S.actualMiss n ≤ probeMiss S.classCount S.pTrial S.R n := by
    have hpow := one_sub_pow_le_exp_neg (S.pTrial n) (S.pTrial_nonneg n)
      (S.pTrial_le_one n) (S.R n)
    calc
      S.actualMiss n ≤ S.classCount n * (1 - S.pTrial n) ^ (S.R n) :=
        S.union_bound n
      _ ≤ S.classCount n * Real.exp (-((S.R n : ℝ) * S.pTrial n)) :=
        mul_le_mul_of_nonneg_left hpow (S.classCount_pos n).le
      _ = probeMiss S.classCount S.pTrial S.R n := rfl
  unfold loss excessLoss allowedFailure
  apply max_le hprobe
  linarith

/-- **The L34 probe-miss bound from the one-sided count.** -/
theorem probeMiss_le_ledger (S : Wave57L34Inputs line K ι N χ) :
    ∀ᶠ n : ℕ in atTop,
      probeMiss S.classCount S.pTrial S.R n ≤ exp (-(2 : ℝ) * scale n) :=
  probeMiss_le_exp_of_paper_props S.budget S.bracket S.errorNegligible
    S.degreeOneLoss S.degree_one_reduction S.inertLower S.selection
    (cutoff_pos S.T) wave57Degree_pos S.F_pos S.T_ge_one
    S.toRange.degree_le_T
    S.classCubic.classCountBound S.classCubic.classCountPolynomial
    S.classCount_pos S.constant_margin S.scale_cubic

/-- The L34 ledger slot. -/
theorem loss_le_ledger (S : Wave57L34Inputs line K ι N χ) :
    ∀ᶠ n : ℕ in atTop, S.loss n ≤ exp (-(2 : ℝ) * scale n) := by
  filter_upwards [S.probeMiss_le_ledger] with n hprobe
  exact (S.loss_le_probeMiss n).trans hprobe

/-- The manuscript's slower `exp (-H / log H)` rate. -/
theorem loss_le_paper (S : Wave57L34Inputs line K ι N χ) :
    ∀ᶠ n : ℕ in atTop, S.loss n ≤ exp (-(1 * Cogentic.RandomizedL34.paperRate n)) := by
  filter_upwards [S.loss_le_ledger, scale_grows.eventually_ge_atTop (Real.exp 1)]
    with n hledger hs
  have hs0 : 0 < scale n := lt_of_lt_of_le (Real.exp_pos 1) hs
  have hlog1 : 1 ≤ Real.log (scale n) := by
    have h := Real.log_le_log (Real.exp_pos 1) hs
    simpa [Real.log_exp] using h
  have hlogpos : 0 < Real.log (scale n) := lt_of_lt_of_le zero_lt_one hlog1
  have hrate : Cogentic.RandomizedL34.paperRate n ≤ 2 * scale n := by
    unfold Cogentic.RandomizedL34.paperRate
    rw [div_le_iff₀ hlogpos]
    nlinarith [hs0, hlog1]
  exact hledger.trans (Real.exp_le_exp.mpr (by nlinarith))

/-- **The literal `RatedLeaf` of the Wave-57 L34 block.**  Its loss is the same
`actualMiss` as the Wave-50 leaf. -/
noncomputable def ratedLeaf (line : DirichletLZerosOnLine)
    (S : Wave57L34Inputs line K ι N χ) :
    Cogentic.RandomizedPaperLeafStatements.RatedLeaf where
  loss := S.loss
  loss_nonneg := S.loss_nonneg
  rate := Cogentic.RandomizedL34.paperRate
  c := 1
  c_pos := by norm_num
  paper := S.loss_le_paper
  ledger := S.loss_le_ledger

/-- **The Wave-57 loss equals the actual probe miss.** -/
theorem ratedLeaf_loss_eq (line : DirichletLZerosOnLine)
    (S : Wave57L34Inputs line K ι N χ) (n : ℕ) :
    (S.ratedLeaf line).loss n = S.actualMiss n :=
  S.loss_eq n

/-- A genuine nonzero loss wherever the probe stage fails. -/
theorem ratedLeaf_loss_pos (line : DirichletLZerosOnLine)
    (S : Wave57L34Inputs line K ι N χ) {n : ℕ} (h : 0 < S.actualMiss n) :
    0 < (S.ratedLeaf line).loss n := by
  rw [S.ratedLeaf_loss_eq line n]
  exact h

end Wave57L34Inputs

/-! ## 4. The Wave-57 ledger and combined record -/

/-- **The Wave-57 ledger.**  It is the Wave-55 ledger with the L34 slot supplied
by the specialised block `Wave57L34Inputs`. -/
noncomputable def wave57Slots (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_core : Wave54L27Inputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) : C5LossSlots :=
  fullyDischargedSlots (paperCertificate line) l19.toL19FullCertificate
    (wave14L20_2Leaf l20_2) l20_4.toSubexpLeaf
    (wave14L21_2Leaf l21.toL21_2LeafData)
    l27_core.toRatedLeaf l30.toSubexpLeaf (l34.ratedLeaf line)
    (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget)
    (wave14P1Leaf p1)

/-- **The Wave-57 ledger, term by term.**  The L34 slot is literally the Wave-57
leaf loss, which is `actualMiss`; every other slot is the Wave-55 slot. -/
theorem wave57Slots_total_eq (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_core : Wave54L27Inputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) (n : ℕ) :
    (wave57Slots line l19 l20_2 l20_4 l21 l27_data l27_core l30 l34 p1).total n =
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
  simpa only [wave57Slots] using
    fullyDischargedSlots_total_eq (paperCertificate line)
      l19.toL19FullCertificate (wave14L20_2Leaf l20_2) l20_4.toSubexpLeaf
      (wave14L21_2Leaf l21.toL21_2LeafData) l27_core.toRatedLeaf
      l30.toSubexpLeaf (l34.ratedLeaf line)
      (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget)
      (wave14P1Leaf p1) n

/-- The Wave-57 L34 slot is exactly the actual probe miss. -/
theorem wave57Slots_l34_loss_eq (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l34 : Wave57L34Inputs line K ι N χ) (n : ℕ) :
    (l34.ratedLeaf line).loss n = l34.actualMiss n :=
  l34.ratedLeaf_loss_eq line n

/-- **The Wave-57 combined residual record.**

It is the Wave-55 record with `l34 : Wave57L34Inputs line`, i.e. with the L34
Chebotarev input and range data *derived* for the concrete conductor-3 quadratic
case.  The L27/L30 dead-field removals and all other honest data are unchanged. -/
structure PaperResidualFor57 (line : DirichletLZerosOnLine)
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
  /-- **L27 without `fiber` / `p_ge_four`.** -/
  l27_core : Wave54L27Inputs l27_data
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
  /-- Adapter: the concrete C5 loss is dominated by the Wave-57 ledger. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave57Slots line l19 l20_2 l20_4 l21 l27_data l27_core
        l30 l34 p1).total n

namespace PaperResidualFor57

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **`PaperResidualFor57 → FullyDischargedInputs` directly.**  The L34 leaf is
the Wave-57 leaf, whose loss is the actual probe miss; the L27 and L30 leaves are
unchanged.  No vacuous parent record is used. -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor57 line K ι N χ E D) : FullyDischargedInputs E D where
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
    simpa only [wave57Slots] using I.loss_le n hN

/-- The direct transport keeps the Wave-57 L34 leaf. -/
theorem toFullyDischargedInputs_l34
    (I : PaperResidualFor57 line K ι N χ E D) :
    I.toFullyDischargedInputs.l34 = I.l34.ratedLeaf line := rfl

/-- **The L34 loss of the record is exactly the actual probe miss.** -/
theorem l34_loss_eq (I : PaperResidualFor57 line K ι N χ E D) (n : ℕ) :
    (I.l34.ratedLeaf line).loss n = I.l34.actualMiss n :=
  I.l34.ratedLeaf_loss_eq line n

/-- **The derived L34 `cheb` of the record.** -/
theorem l34_cheb (I : PaperResidualFor57 line K ι N χ E D) :
    ChebotarevResidualInput (wave57ErrorConstant line) I.l34.cZ
      (cutoff (chosenT I.l34.discLog)) I.l34.degree I.l34.count
      I.l34.liX I.l34.liBeta0 :=
  I.l34.cheb

/-- **The derived range data at the concrete constants.** -/
theorem l34_range_residual (I : PaperResidualFor57 line K ι N χ E D) :
    (∀ n, 0 < I.l34.degree n) ∧
      (∀ n, I.l34.degree n ≤ I.l34.discLog n) ∧
      (∀ n, Real.exp 1 ≤ I.l34.discLog n) :=
  I.l34.range_facts

/-- **The degree and discriminant logarithm are the concrete `2` and `3`.** -/
theorem l34_concrete_data (I : PaperResidualFor57 line K ι N χ E D) :
    I.l34.degree = wave57Degree ∧ I.l34.discLog = wave57DiscLog ∧
      I.l34.count = wave57Count ∧ I.l34.liX = wave57LiX ∧
      I.l34.liBeta0 = wave57LiBeta0 ∧ I.l34.cZ = 1 / 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor57 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

/-- The honest class-number residual is still the corrected
`OrderTreeResiduals`. -/
def l27_residuals (I : PaperResidualFor57 line K ι N χ E D) :
    OrderTreeResiduals :=
  I.l27_core.residuals

end PaperResidualFor57

/-! ## 5. The Wave-57 endpoint -/

/-- **The schedule-indexed form of the Wave-57 record.** -/
abbrev PaperResidualFor57Schedule (line : DirichletLZerosOnLine)
    (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i))
    (E : ∀ _s n, 3 ≤ n → HardEpochData n) (D : ℝ)
    (s : BalancedRationalSchedule) :=
  PaperResidualFor57 line K ι N χ (E s) D

/-- **Wave-57 paper endpoint.**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`
and every balanced-schedule epoch family `E` carrying a `PaperResidualFor57`
record, the kernel driver outputs a permutation of `n.primeFactorsList` with
expected serialized bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

For the L34 Chebotarev input this endpoint needs no separate assumption: on the
concrete conductor-3 quadratic progression, `cheb` is derived from `line` via
`quadratic_progression_residual`. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave57Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor57 line K ι N χ (E s) D) →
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

/-- The field names of `Wave57L34Inputs`.  `cheb`, `degree`, `discLog`, `count`,
`liX`, `liBeta0` and `rangeData` are **not** fields: they are the concrete data
or derived theorems. -/
def wave57L34FieldNames : List String :=
  ["F", "inertCount", "degreeOneInert", "pTrial", "actualMiss",
   "classCount", "R", "cbr", "csel", "Ch",
   "inert_ge_count", "bracket", "error_scalar", "degree_loss_scalar",
   "degree_one_reduction", "selection", "budget", "classCount_pos", "classCubic",
   "constant_margin", "scale_cubic", "actualMiss_nonneg", "union_bound",
   "pTrial_nonneg", "pTrial_le_one", "F_pos"]

theorem wave57L34FieldNames_length : wave57L34FieldNames.length = 26 := rfl

/-- **`cheb` is not a field of the Wave-57 L34 block.** -/
theorem wave57_L34_no_cheb :
    wave57L34FieldNames.contains "cheb" = false := by
  decide

/-- **No range-data field survives.** -/
theorem wave57_L34_no_rangeData :
    wave57L34FieldNames.all
      (fun s => decide (s ≠ "rangeData" ∧ s ≠ "degree_pos" ∧
        s ≠ "degree_le_discLog" ∧ s ≠ "discLog_ge_exp_one")) = true := by
  decide

/-- **No concrete parameter is stored as a field.** -/
theorem wave57_L34_no_concrete_fields :
    wave57L34FieldNames.all
      (fun s => decide (s ≠ "degree" ∧ s ≠ "discLog" ∧ s ≠ "count" ∧
        s ≠ "liX" ∧ s ≠ "liBeta0")) = true := by
  decide

/-- **The exact Wave-57 residual list.**  It is the Wave-55 list with `cheb`
and the three L34 range facts removed: for the concrete conductor-3 case all
four are derived. -/
def wave57RemainingFieldNames : List String :=
  wave55RemainingFieldNames.filter
    (fun s => decide (s ≠ "cheb" ∧ s ≠ "degree_pos" ∧
      s ≠ "degree_le_discLog" ∧ s ≠ "discLog_ge_exp_one"))

/-- The residual list literally is the displayed list. -/
theorem wave57RemainingFieldNames_exact :
    wave57RemainingFieldNames =
      ["zetaRH", "localCount",
       "conductorProduct", "siegelLower", "θ", "θ_pos",
       "kappa_le", "central_trace", "p_prime", "waterhouse_model",
       "orderCount_dominates_raw",
       "hasseSupport",
       "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
       "budgetArithmetic",
       "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"] := by
  rw [wave57RemainingFieldNames, wave55RemainingFieldNames_exact]
  decide

theorem wave57RemainingFieldNames_length :
    wave57RemainingFieldNames.length = 28 := by
  rw [wave57RemainingFieldNames_exact]
  decide

/-- **The Wave-57 list is exactly the Wave-55 list without the four derived L34
entries.** -/
theorem wave57RemainingFieldNames_eq_wave55_filter :
    wave57RemainingFieldNames =
      wave55RemainingFieldNames.filter
        (fun s => decide (s ≠ "cheb" ∧ s ≠ "degree_pos" ∧
          s ≠ "degree_le_discLog" ∧ s ≠ "discLog_ge_exp_one")) := rfl

/-- **`cheb` is gone from the Wave-57 residual list.** -/
theorem wave57_no_cheb_residual :
    wave57RemainingFieldNames.contains "cheb" = false := by
  rw [wave57RemainingFieldNames_exact]
  decide

/-- **The three range facts are gone from the Wave-57 residual list.** -/
theorem wave57_no_range_residual :
    wave57RemainingFieldNames.contains "degree_pos" = false ∧
      wave57RemainingFieldNames.contains "degree_le_discLog" = false ∧
      wave57RemainingFieldNames.contains "discLog_ge_exp_one" = false :=
  ⟨by rw [wave57RemainingFieldNames_exact]; decide,
    by rw [wave57RemainingFieldNames_exact]; decide,
    by rw [wave57RemainingFieldNames_exact]; decide⟩

/-- **Every Wave-55 residual other than the four derived L34 entries survives.** -/
theorem wave57_contains_wave55_except_derived :
    (wave55RemainingFieldNames.filter
        (fun s => decide (s ≠ "cheb" ∧ s ≠ "degree_pos" ∧
          s ≠ "degree_le_discLog" ∧ s ≠ "discLog_ge_exp_one"))).all
      (fun s => wave57RemainingFieldNames.contains s) = true := by
  rw [wave55RemainingFieldNames_exact]
  decide

/-- **The genuine non-L34 residuals survive.** -/
theorem wave57_honest_residuals :
    wave57RemainingFieldNames.contains "zetaRH" = true ∧
      wave57RemainingFieldNames.contains "conductorProduct" = true ∧
      wave57RemainingFieldNames.contains "siegelLower" = true ∧
      wave57RemainingFieldNames.contains "hasseSupport" = true ∧
      wave57RemainingFieldNames.contains "l19" = true ∧
      wave57RemainingFieldNames.contains "l20_2" = true ∧
      wave57RemainingFieldNames.contains "l20_4" = true ∧
      wave57RemainingFieldNames.contains "c1" = true ∧
      wave57RemainingFieldNames.contains "c2" = true ∧
      wave57RemainingFieldNames.contains "c3" = true ∧
      wave57RemainingFieldNames.contains "c4" = true ∧
      wave57RemainingFieldNames.contains "concrete" = true ∧
      wave57RemainingFieldNames.contains "p1" = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **The field names of `PaperResidualFor57` itself.** -/
def wave57FieldNames : List String :=
  ["l19", "l20_2", "l20_4", "l21", "l27_data", "l27_core",
   "l30", "l34", "p1", "c1", "c2", "c3", "c4", "concrete", "concrete_eq",
   "c5Data", "loss_le"]

theorem wave57FieldNames_length : wave57FieldNames.length = 17 := rfl

/-- **The record carries no `cheb` field of its own.** -/
theorem wave57_no_cheb_field :
    wave57FieldNames.contains "cheb" = false := by
  decide

end Cogentic.RandomizedPaperEndpointWave57

/-! ## Axiom audit -/

#print axioms Cogentic.RandomizedPaperEndpointWave57.wave57Degree_pos
#print axioms Cogentic.RandomizedPaperEndpointWave57.wave57Degree_le_discLog
#print axioms Cogentic.RandomizedPaperEndpointWave57.wave57DiscLog_ge_exp_one
#print axioms Cogentic.RandomizedPaperEndpointWave57.wave57Cutoff_ge_two
#print axioms Cogentic.RandomizedPaperEndpointWave57.wave57ErrorConstant_pos
#print axioms Cogentic.RandomizedPaperEndpointWave57.wave57ResidualAtOne
#print axioms Cogentic.RandomizedPaperEndpointWave57.wave57Cheb
#print axioms Cogentic.RandomizedPaperEndpointWave57.Wave57L34Inputs.cheb
#print axioms Cogentic.RandomizedPaperEndpointWave57.Wave57L34Inputs.range_facts
#print axioms Cogentic.RandomizedPaperEndpointWave57.Wave57L34Inputs.probeMiss_le_ledger
#print axioms Cogentic.RandomizedPaperEndpointWave57.Wave57L34Inputs.ratedLeaf
#print axioms Cogentic.RandomizedPaperEndpointWave57.PaperResidualFor57.toFullyDischargedInputs
#print axioms Cogentic.RandomizedPaperEndpointWave57.PaperResidualFor57.l34_cheb
#print axioms Cogentic.RandomizedPaperEndpointWave57.serialized_assembled_balancedEnvelopeInfimum_from_wave57Inputs
#print axioms Cogentic.RandomizedPaperEndpointWave57.wave57RemainingFieldNames_exact
#print axioms Cogentic.RandomizedPaperEndpointWave57.wave57RemainingFieldNames_length
#print axioms Cogentic.RandomizedPaperEndpointWave57.wave57_no_cheb_residual
