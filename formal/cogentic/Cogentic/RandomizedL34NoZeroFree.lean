import Cogentic.RandomizedL34RangeChosen
import Cogentic.RandomizedPaperEndpointWave49

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# L34 without the zero-free, Stark or factorization fields

`Cogentic.RandomizedL34FactorizationQuadratic` proves that

```
DedekindZetaFactorsIntoDirichletOffPole K ι N χ
```

is **false** for every number field `K` when `NumberField.dedekindZeta` is the
`LSeries` value (it is junk-zero at `s = 0`, while the product of Dirichlet
`L`-functions is nonzero).  Hence every record that carries that field as an
assumption is vacuous.

This file audits the one-sided L34 chain and removes the vacuous fields:

* `Wave39L34Inputs.factorization` is used only to derive `zeroStrip`
  (`Wave37L34Inputs.toZeroStrip` → `L34ChebotarevSidesInputsStrip.zeroStrip`);
* `L34SidesCoreStrip.loss` never reads `sides`: it is
  `excessLoss actualMiss (maskFailure …) allowedFailure`;
* `L34SidesCoreStrip.ratedLeaf` reads only `sides.cheb.lower`
  (`L34SidesCoreStrip.inert_lower`), and the Stark field only through its
  `F_pos` projection, which the Wave-39 block already stores separately as
  `starkF_pos`.

We therefore define `Wave50L34Inputs` with the genuine `cheb`, the chosen range
data `L34ChosenRange degree discLog`, and the probe / `actualMiss` / class data,
but with **no** `factorization`, `zeroFree`, `zeroStrip`, `stark`, or `cz`.
`Wave50L34Inputs.ratedLeaf` is a literal `RatedLeaf` whose loss is the same
`actualMiss` (`ratedLeaf_loss_eq`).  `PaperResidualFor50` is rebuilt from the
honest Wave-49 L27/L30/L21/L18.4 fields, and
`PaperResidualFor50.toFullyDischargedInputs` is a direct construction (it does
not pass through the vacuous Wave-49 record).  The endpoint is
`serialized_assembled_balancedEnvelopeInfimum_from_wave50Inputs`.

The residual list `wave50RemainingFieldNames` is exactly the Wave-49 list with
`factorization` removed; no `zeroStrip`, `zeroFree` or `stark` entry was ever
present in the residual list, and none is added.

No `sorry`, `admit`, `axiom`, `native_decide`, and no loss, probability, count,
class number or error is set to zero.
-/

noncomputable section

namespace Cogentic.RandomizedL34NoZeroFree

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
open Cogentic.RandomizedPaperLeafStatements
open Cogentic.RandomizedPreprocessing
open Cogentic.RandomizedSerializedDriver
open Cogentic.RandomizedUniversalSchedule
open Cogentic.RandomizedWave17Audit

universe u v

/-! ## 1. The Wave-50 L34 block without factorization -/

/-- **The Wave-50 L34 block.**

Every field is genuine L34 data:

* the chosen parameters `K = 1`, `C = 1`, `T = exp ((log |Δ|)²)` are
  definitional, and the only arithmetic residual is
  `rangeData : L34ChosenRange degree discLog` (i.e. `degree_pos`,
  `degree_le_discLog`, `discLog_ge_exp_one`);
* `cheb` is the effective Chebotarev residual at `C = 1` and the chosen `T`;
* the probe stage is recorded by `pTrial`, `actualMiss`, `classCount`, `R`,
  `union_bound`, and the class-count / budget inputs.

There is **no** `factorization`, `zeroFree`, `zeroStrip`, `stark` or `cz` field:
none of them is read by the loss or by the ledger.  `F_pos` replaces the
`stark.F_pos` projection. -/
structure Wave50L34Inputs (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i)) where
  /-- The absolute degree `2d` of `E = K(√γ)`. -/
  degree : ℕ → ℝ
  /-- `log |Δ_E|`. -/
  discLog : ℕ → ℝ
  /-- The factorial factor `F = (2d)!`. -/
  F : ℕ → ℝ
  /-- A cumulative Chebotarev count. -/
  count : ℕ → ℝ
  /-- The cumulative inert count. -/
  inertCount : ℕ → ℝ
  /-- The degree-one inert count after discarding small / higher-degree ideals. -/
  degreeOneInert : ℕ → ℝ
  /-- `Li x`. -/
  liX : ℕ → ℝ
  /-- `Li x^{β₀}`, at the fixed `β₀ = 1/2`. -/
  liBeta0 : ℕ → ℝ
  /-- The per-trial detection probability. -/
  pTrial : ℕ → ℝ
  /-- The actual failure probability of the probe stage. -/
  actualMiss : ℕ → ℝ
  /-- The number of nonrational classes. -/
  classCount : ℕ → ℝ
  /-- The number of probes `R`. -/
  R : ℕ → ℕ
  /-- The constant `c` in the effective error. -/
  cZ : ℝ
  /-- The bracket constant. -/
  cbr : ℝ
  /-- The per-ideal selection constant. -/
  csel : ℝ
  /-- The polynomial constant in `h* ≤ Ch T³`. -/
  Ch : ℝ
  /-- **The reduced range residual**: `degree_pos`, `degree_le_discLog` and
  `discLog_ge_exp_one`.  The parameter identities `K = 1`, `C = 1` and
  `T = paperRangeT 1 discLog` are definitional, not fields. -/
  rangeData : L34ChosenRange degree discLog
  /-- The canonical Chebotarev error slack, at `C = 1` and the chosen `T`. -/
  cheb : ChebotarevResidualInput 1 cZ (cutoff (chosenT discLog)) degree count
    liX liBeta0
  /-- The inert count contains the counted nonidentity class. -/
  inert_ge_count : ∀ n, count n ≤ inertCount n
  /-- Stark's bound converted to the dyadic bracket, at the chosen `T`. -/
  bracket : LogIntegralBracket cbr (cutoff (chosenT discLog)) F (chosenT discLog)
    liX liBeta0
  /-- The Chebotarev error is negligible against the bracket, in scalar form,
  at `C = 1` and the chosen `T`. -/
  error_scalar : ChebotarevErrorScalarBound 1 cZ cbr F (chosenT discLog) degree
  /-- Discarding small / higher-degree ideals is negligible, in scalar form. -/
  degree_loss_scalar : DegreeLossScalarBound cbr degree F (chosenT discLog)
  /-- The degree-one reduction. -/
  degree_one_reduction :
    DegreeOneInertReduction inertCount degreeOneInert degree (cutoff (chosenT discLog))
  /-- Probe selection at `1/(d x)` per eligible ideal. -/
  selection :
    ProbeSelectionLowerBound csel (cutoff (chosenT discLog)) degree degreeOneInert pTrial
  /-- The paper's budget `R = F T¹⁰`. -/
  budget : ProbeBudget R F (chosenT discLog)
  /-- There is at least one nonrational class. -/
  classCount_pos : ∀ n, 0 < classCount n
  /-- The cubic class-count input. -/
  classCubic : ClassCountCubicInput Ch classCount (chosenT discLog)
  /-- The probe constant beats the class-count entropy constant. -/
  constant_margin : Ch * Real.log 2 < csel * cbr / 4
  /-- The probe exponent `T³` eventually dominates the ledger scale. -/
  scale_cubic : ∀ᶠ n : ℕ in atTop,
    2 * scale n ≤ (csel * cbr / 4 - Ch * Real.log 2) * (chosenT discLog n) ^ 3
  /-- The actual failure probability is nonnegative. -/
  actualMiss_nonneg : ∀ n, 0 ≤ actualMiss n
  /-- The probe union bound. -/
  union_bound : ProbeMissUnionBound actualMiss pTrial classCount R
  /-- The per-trial probability is nonnegative. -/
  pTrial_nonneg : ∀ n, 0 ≤ pTrial n
  /-- The per-trial probability is at most one. -/
  pTrial_le_one : ∀ n, pTrial n ≤ 1
  /-- The factorial factor is positive.  This is the only part of Stark that
  the loss chain ever reads (`stark.F_pos`); it is stored directly. -/
  F_pos : ∀ n, 0 < F n

namespace Wave50L34Inputs

variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}

/-- The chosen polynomial parameter. -/
def T (S : Wave50L34Inputs K ι N χ) : ℕ → ℝ :=
  chosenT S.discLog

/-- The chosen parameter is `exp ((log |Δ|)²)`. -/
theorem T_def (S : Wave50L34Inputs K ι N χ) (n : ℕ) :
    S.T n = Real.exp ((Real.log (S.discLog n)) ^ 2) :=
  chosenT_def S.discLog n

/-- `T` is positive. -/
theorem T_pos (S : Wave50L34Inputs K ι N χ) (n : ℕ) : 0 < S.T n :=
  chosenT_pos S.discLog n

/-- `T` is at least one, derived from the square. -/
theorem T_ge_one (S : Wave50L34Inputs K ι N χ) (n : ℕ) : 1 ≤ S.T n :=
  chosenT_ge_one S.discLog n

/-- `T ≥ 2`, from the size condition `discLog_ge_exp_one`. -/
theorem two_le_T (S : Wave50L34Inputs K ι N χ) (n : ℕ) : 2 ≤ S.T n :=
  S.rangeData.two_le_chosenT n

/-- `degree_pos`, the first reduced residual fact. -/
theorem degree_pos (S : Wave50L34Inputs K ι N χ) (n : ℕ) : 0 < S.degree n :=
  S.rangeData.degree_pos n

/-- `discLog_pos`, derived from the size condition. -/
theorem discLog_pos (S : Wave50L34Inputs K ι N χ) (n : ℕ) : 0 < S.discLog n :=
  S.rangeData.discLog_pos n

/-- **The derived packaged `T⁶` range input.** -/
theorem toRange (S : Wave50L34Inputs K ι N χ) :
    ChebotarevT6RangeInput 1 (chosenT S.discLog) S.degree S.discLog :=
  S.rangeData.toChebotarevT6RangeInput

/-- The polynomial parameter bounds the absolute degree. -/
theorem degree_le_T (S : Wave50L34Inputs K ι N χ) (n : ℕ) : S.degree n ≤ S.T n :=
  S.toRange.degree_le_T n

/-- The pointwise `T⁶` range budget. -/
theorem rangeT6 (S : Wave50L34Inputs K ι N χ) (n : ℕ) :
    S.degree n * (S.discLog n) ^ 2 ≤ Real.log 2 * (S.T n) ^ 6 :=
  S.rangeData.rangeT6 n

/-! ### 1.1 The analytic chain, unchanged -/

/-- The derived error-negligibility `Prop`, from the scalar input. -/
theorem errorNegligible (S : Wave50L34Inputs K ι N χ) :
    ChebotarevErrorNegligible S.cbr (cutoff S.T) S.F S.T
      (lagariasOdlyzkoError 1 S.cZ (cutoff S.T) S.degree) :=
  (chebotarevErrorNegligible_iff_scalar (C := (1 : ℝ)) (cZ := S.cZ)
    (cbr := S.cbr) (degree := S.degree) S.F_pos S.T_pos).mpr S.error_scalar

/-- The derived discarded-ideal `Prop`, from the scalar input. -/
theorem degreeOneLoss (S : Wave50L34Inputs K ι N χ) :
    DegreeOneLossNegligible S.cbr (cutoff S.T) S.degree S.F S.T :=
  (degreeOneLossNegligible_iff_scalar (cbr := S.cbr) (degree := S.degree)
    (F := S.F) (T := S.T) S.F_pos S.T_pos).mpr S.degree_loss_scalar

/-- The one-sided Chebotarev lower bound.  This is the only Chebotarev side the
ledger reads. -/
theorem chebotarevLowerBound (S : Wave50L34Inputs K ι N χ) :
    ChebotarevLowerBound S.count (mainOf S.liX S.liBeta0)
      (lagariasOdlyzkoError 1 S.cZ (cutoff S.T) S.degree) :=
  S.cheb.toLowerInput.lower

/-- The cumulative inert lower bound.  It uses `cheb.lower` and
`inert_ge_count`, and no zero-free field. -/
theorem inertLower (S : Wave50L34Inputs K ι N χ) (n : ℕ) :
    (1 / 2) * (S.liX n - S.liBeta0 n) -
        lagariasOdlyzkoError 1 S.cZ (cutoff S.T) S.degree n ≤ S.inertCount n := by
  have hlower := S.chebotarevLowerBound n
  have hge := S.inert_ge_count n
  unfold mainOf at hlower
  linarith

/-- The composed detection lower bound. -/
theorem probeLower (S : Wave50L34Inputs K ι N χ) (n : ℕ) :
    S.csel * S.cbr / 4 / (S.degree n * S.F n * S.T n ^ 6) ≤ S.pTrial n :=
  probe_lower_of_props S.bracket S.errorNegligible S.degreeOneLoss
    S.degree_one_reduction S.inertLower S.selection (cutoff_pos S.T)
    S.degree_pos S.F_pos S.T_pos n

/-! ### 1.2 The loss and the ledger -/

/-- The L34 loss: exactly the excess of `actualMiss` over the paper's `1/128`
slack, with the canonical compression `m = h* + 7`. -/
noncomputable def loss (S : Wave50L34Inputs K ι N χ) : ℕ → ℝ :=
  excessLoss S.actualMiss
    (maskFailure (fun n => S.Ch * (S.T n) ^ 3)
      (fun n => S.Ch * (S.T n) ^ 3 + 7)) allowedFailure

/-- **The loss is exactly the actual probe miss.**  The mask failure is exactly
`1/128` by the canonical compression, so it cancels against `allowedFailure`. -/
theorem loss_eq (S : Wave50L34Inputs K ι N χ) (n : ℕ) :
    S.loss n = S.actualMiss n :=
  excessLoss_mask_exact (fun _ => rfl) S.actualMiss_nonneg n

/-- The loss is nonnegative. -/
theorem loss_nonneg (S : Wave50L34Inputs K ι N χ) (n : ℕ) : 0 ≤ S.loss n := by
  unfold loss excessLoss
  exact le_max_left 0 _

/-- The loss is at most the probe miss. -/
theorem loss_le_probeMiss (S : Wave50L34Inputs K ι N χ) (n : ℕ) :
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
theorem probeMiss_le_ledger (S : Wave50L34Inputs K ι N χ) :
    ∀ᶠ n : ℕ in atTop,
      probeMiss S.classCount S.pTrial S.R n ≤ exp (-(2 : ℝ) * scale n) :=
  probeMiss_le_exp_of_paper_props S.budget S.bracket S.errorNegligible
    S.degreeOneLoss S.degree_one_reduction S.inertLower S.selection
    (cutoff_pos S.T) S.degree_pos S.F_pos S.T_ge_one S.degree_le_T
    S.classCubic.classCountBound S.classCubic.classCountPolynomial
    S.classCount_pos S.constant_margin S.scale_cubic

/-- The L34 ledger slot. -/
theorem loss_le_ledger (S : Wave50L34Inputs K ι N χ) :
    ∀ᶠ n : ℕ in atTop, S.loss n ≤ exp (-(2 : ℝ) * scale n) := by
  filter_upwards [S.probeMiss_le_ledger] with n hprobe
  exact (S.loss_le_probeMiss n).trans hprobe

/-- The manuscript's slower `exp (-H / log H)` rate. -/
theorem loss_le_paper (S : Wave50L34Inputs K ι N χ) :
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

/-- **The literal `RatedLeaf` of the factorization-free block.**  Its loss is
the same `actualMiss` as the Wave-39 leaf. -/
noncomputable def ratedLeaf (line : DirichletLZerosOnLine)
    (S : Wave50L34Inputs K ι N χ) :
    Cogentic.RandomizedPaperLeafStatements.RatedLeaf where
  loss := S.loss
  loss_nonneg := S.loss_nonneg
  rate := Cogentic.RandomizedL34.paperRate
  c := 1
  c_pos := by norm_num
  paper := S.loss_le_paper
  ledger := S.loss_le_ledger

/-- **The Wave-50 loss equals the actual probe miss.**  This is the precise
statement that the removed fields were dead: the leaf consumes only
`cheb.lower`, the range data and the probe/class counting data. -/
theorem ratedLeaf_loss_eq (line : DirichletLZerosOnLine)
    (S : Wave50L34Inputs K ι N χ) (n : ℕ) :
    (S.ratedLeaf line).loss n = S.actualMiss n :=
  S.loss_eq n

/-- The leaf's loss is nonnegative. -/
theorem ratedLeaf_loss_nonneg (line : DirichletLZerosOnLine)
    (S : Wave50L34Inputs K ι N χ) (n : ℕ) :
    0 ≤ (S.ratedLeaf line).loss n :=
  (S.ratedLeaf line).loss_nonneg n

/-- A genuine nonzero loss wherever the probe stage fails. -/
theorem ratedLeaf_loss_pos (line : DirichletLZerosOnLine)
    (S : Wave50L34Inputs K ι N χ) {n : ℕ} (h : 0 < S.actualMiss n) :
    0 < (S.ratedLeaf line).loss n := by
  rw [S.ratedLeaf_loss_eq line n]
  exact h

/-- The leaf's ledger slot. -/
theorem ratedLeaf_slot (line : DirichletLZerosOnLine)
    (S : Wave50L34Inputs K ι N χ) :
    ∀ᶠ n : ℕ in atTop,
      (S.ratedLeaf line).loss n ≤ exp (-(2 : ℝ) * scale n) :=
  (S.ratedLeaf line).slot

/-- The manuscript's paper rate holds for the assembled leaf. -/
theorem ratedLeaf_paper (line : DirichletLZerosOnLine)
    (S : Wave50L34Inputs K ι N χ) :
    ∀ᶠ n : ℕ in atTop,
      (S.ratedLeaf line).loss n ≤ exp (-((S.ratedLeaf line).c *
        (S.ratedLeaf line).rate n)) :=
  (S.ratedLeaf line).paper

end Wave50L34Inputs

/-! ## 2. The Wave-50 ledger and combined record -/

/-- **The Wave-50 ledger.**  It is the fully discharged ledger at the honest
Wave-49 L27/L30/L21/L18.4 fields and the Wave-50 L34 leaf. -/
noncomputable def wave50Slots {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_finish : Wave47L27DefinedInputs l27_data)
    (l30 : Wave31L30Inputs) (l34 : Wave50L34Inputs K ι N χ)
    (p1 : SubexpPrepassInput) : C5LossSlots :=
  fullyDischargedSlots (paperCertificate line) l19.toL19FullCertificate
    (wave14L20_2Leaf l20_2) l20_4.toSubexpLeaf
    (wave14L21_2Leaf l21.toL21_2LeafData)
    (l27_finish.toWave45L27DefinedInputs.toWave41L27Inputs.toRatedLeaf)
    l30.toWave26L30Inputs.toSubexpLeaf (l34.ratedLeaf line)
    (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget)
    (wave14P1Leaf p1)

/-- **The Wave-50 ledger, term by term.**  The L34 slot is literally the Wave-50
leaf loss, which is `actualMiss`; every other slot is the corresponding honest
Wave-49/L18.4 leaf. -/
theorem wave50Slots_total_eq {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_finish : Wave47L27DefinedInputs l27_data)
    (l30 : Wave31L30Inputs) (l34 : Wave50L34Inputs K ι N χ)
    (p1 : SubexpPrepassInput) (n : ℕ) :
    (wave50Slots line l19 l20_2 l20_4 l21 l27_data l27_finish l30 l34 p1).total n =
      (paperCertificate line).toInputs.loss n +
        (l19.toL19FullCertificate).toL19Inputs.poisson.loss n +
        (l19.toL19FullCertificate).toL19Inputs.zeroMode.loss n +
        (l19.toL19FullCertificate).toL19Inputs.thin.loss n +
        (wave14L20_2Leaf l20_2).loss n + l20_4.toSubexpLeaf.loss n +
        (wave14L21_2Leaf l21.toL21_2LeafData).loss n +
        (l27_finish.toWave45L27DefinedInputs.toWave41L27Inputs.toRatedLeaf).loss n +
        l30.toWave26L30Inputs.toSubexpLeaf.loss n + (l34.ratedLeaf line).loss n +
        (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget).loss n +
        (wave14P1Leaf p1).loss n := by
  simpa only [wave50Slots] using
    fullyDischargedSlots_total_eq (paperCertificate line)
      l19.toL19FullCertificate (wave14L20_2Leaf l20_2) l20_4.toSubexpLeaf
      (wave14L21_2Leaf l21.toL21_2LeafData)
      (l27_finish.toWave45L27DefinedInputs.toWave41L27Inputs.toRatedLeaf)
      l30.toWave26L30Inputs.toSubexpLeaf (l34.ratedLeaf line)
      (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget)
      (wave14P1Leaf p1) n

/-- **The Wave-50 L34 slot is unchanged.**  It is exactly the actual probe miss
of the same probe stage, so replacing the vacuous Wave-48/49 L34 block by
`Wave50L34Inputs` does not alter the ledger loss. -/
theorem wave50Slots_l34_loss_eq {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_finish : Wave47L27DefinedInputs l27_data)
    (l30 : Wave31L30Inputs) (l34 : Wave50L34Inputs K ι N χ)
    (p1 : SubexpPrepassInput) (n : ℕ) :
    (l34.ratedLeaf line).loss n = l34.actualMiss n :=
  l34.ratedLeaf_loss_eq line n

/-- **The Wave-50 combined residual record.**

It is built from the honest Wave-49 L27/L30/L21/L18.4 fields, with the L34
block replaced by the factorization-free `Wave50L34Inputs`.  There is no
`factorization`, `zeroStrip`, `zeroFree` or `stark` field anywhere in the
record. -/
structure PaperResidualFor50 (line : DirichletLZerosOnLine)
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
  /-- The honest Wave-47 corrected L27 block with the order-conductor
  residual bundle. -/
  l27_finish : Wave47L27DefinedInputs l27_data
  /-- L30 with the sharp count derived. -/
  l30 : Wave31L30Inputs
  /-- **L34 without `factorization`/`zeroStrip`/`zeroFree`/`stark`.** -/
  l34 : Wave50L34Inputs K ι N χ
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
  /-- Adapter: the concrete C5 loss is dominated by the Wave-50 ledger. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave50Slots line l19 l20_2 l20_4 l21 l27_data l27_finish
        l30 l34 p1).total n

namespace PaperResidualFor50

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **`PaperResidualFor50 → FullyDischargedInputs` directly.**  The L27 leaf is
the honest Wave-47/Wave-45/Wave-44/Wave-41 leaf, and the L34 leaf is the
Wave-50 `RatedLeaf`.  No vacuous parent record is used. -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor50 line K ι N χ E D) : FullyDischargedInputs E D where
  l18_4 := paperCertificate line
  l19 := I.l19.toL19FullCertificate
  l20_2 := wave14L20_2Leaf I.l20_2
  l20_4 := I.l20_4.toSubexpLeaf
  l21_2 := wave14L21_2Leaf I.l21.toL21_2LeafData
  l27_1 := I.l27_finish.toWave45L27DefinedInputs.toWave41L27Inputs.toRatedLeaf
  l30 := I.l30.toWave26L30Inputs.toSubexpLeaf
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
    simpa only [wave50Slots] using I.loss_le n hN

/-- The direct transport keeps the Wave-50 L34 leaf. -/
theorem toFullyDischargedInputs_l34
    (I : PaperResidualFor50 line K ι N χ E D) :
    I.toFullyDischargedInputs.l34 = I.l34.ratedLeaf line := rfl

/-- The direct transport keeps the honest Wave-47 L27 leaf. -/
theorem toFullyDischargedInputs_l27
    (I : PaperResidualFor50 line K ι N χ E D) :
    I.toFullyDischargedInputs.l27_1 =
      I.l27_finish.toWave45L27DefinedInputs.toWave41L27Inputs.toRatedLeaf := rfl

/-- The L34 loss of the record is exactly the actual probe miss. -/
theorem l34_loss_eq (I : PaperResidualFor50 line K ι N χ E D) (n : ℕ) :
    (I.l34.ratedLeaf line).loss n = I.l34.actualMiss n :=
  I.l34.ratedLeaf_loss_eq line n

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor50 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

/-- The honest class-number residual is still the corrected
`OrderTreeResiduals`. -/
def l27_residuals (I : PaperResidualFor50 line K ι N χ E D) :
    OrderTreeResiduals :=
  I.l27_finish.residuals

/-- The conductor residual is still the genuine order-conductor statement. -/
theorem l27_residuals_conductor
    (I : PaperResidualFor50 line K ι N χ E D) :
    ConductorProductResidual I.l27_finish.residuals.classNumber
      I.l27_finish.residuals.weight I.l27_finish.residuals.L1 :=
  I.l27_finish.residuals.conductor

/-- Siegel's lower bound, unchanged. -/
def l27_residuals_siegel (I : PaperResidualFor50 line K ι N χ E D) :
    SiegelLowerResidual I.l27_finish.residuals.L1 :=
  I.l27_finish.residuals.siegel

/-- **The retained effective Chebotarev residual `cheb`.** -/
theorem l34_cheb (I : PaperResidualFor50 line K ι N χ E D) :
    ChebotarevResidualInput 1 I.l34.cZ (cutoff (chosenT I.l34.discLog))
      I.l34.degree I.l34.count I.l34.liX I.l34.liBeta0 :=
  I.l34.cheb

/-- **The retained range data is exactly the three explicit facts.** -/
theorem l34_range_residual (I : PaperResidualFor50 line K ι N χ E D) :
    (∀ n, 0 < I.l34.degree n) ∧
      (∀ n, I.l34.degree n ≤ I.l34.discLog n) ∧
      (∀ n, Real.exp 1 ≤ I.l34.discLog n) :=
  ⟨I.l34.degree_pos, I.l34.rangeData.degree_le_discLog,
    I.l34.rangeData.discLog_ge_exp_one⟩

/-- The `T⁶` range input is derived, not assumed. -/
theorem l34_range (I : PaperResidualFor50 line K ι N χ E D) :
    ChebotarevT6RangeInput 1 (chosenT I.l34.discLog) I.l34.degree I.l34.discLog :=
  I.l34.toRange

end PaperResidualFor50

/-! ## 3. The Wave-50 endpoint -/

/-- **The schedule-indexed form of the Wave-50 record.** -/
abbrev PaperResidualFor50Schedule (line : DirichletLZerosOnLine)
    (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i))
    (E : ∀ _s n, 3 ≤ n → HardEpochData n) (D : ℝ)
    (s : BalancedRationalSchedule) :=
  PaperResidualFor50 line K ι N χ (E s) D

/-- **Wave-50 paper endpoint.**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`,
every balanced-schedule epoch family `E` carrying a `PaperResidualFor50` record,
the kernel driver outputs a permutation of `n.primeFactorsList` with expected
serialized bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

The record is built directly from `FullyDischargedInputs`; it does not pass
through the Wave-49 record, whose `factorization` field is false. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave50Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor50 line K ι N χ (E s) D) →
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

/-! ## 4. Residual accounting -/

/-- The field names of `Wave50L34Inputs`.  There is no `factorization`, no
`zeroFree`, no `zeroStrip`, no `stark` and no `cz`. -/
def wave50L34FieldNames : List String :=
  ["degree", "discLog", "F", "count",
   "inertCount", "degreeOneInert", "liX", "liBeta0", "pTrial", "actualMiss",
   "classCount", "R", "cZ", "cbr", "csel", "Ch", "rangeData",
   "cheb", "inert_ge_count", "bracket", "error_scalar", "degree_loss_scalar",
   "degree_one_reduction", "selection", "budget", "classCount_pos", "classCubic",
   "constant_margin", "scale_cubic", "actualMiss_nonneg", "union_bound",
   "pTrial_nonneg", "pTrial_le_one", "F_pos"]

theorem wave50L34FieldNames_length : wave50L34FieldNames.length = 34 := rfl

/-- **No vacuous L34 field survives in the Wave-50 block.** -/
theorem wave50_L34_no_vacuous_fields :
    wave50L34FieldNames.all
        (fun s => decide (s ≠ "factorization" ∧ s ≠ "zeroFree" ∧
          s ≠ "zeroStrip" ∧ s ≠ "stark" ∧ s ≠ "cz")) = true := by
  decide

/-- The genuine L34 content is present. -/
theorem wave50_L34_genuine_content :
    wave50L34FieldNames.contains "cheb" = true ∧
      wave50L34FieldNames.contains "rangeData" = true ∧
      wave50L34FieldNames.contains "actualMiss" = true ∧
      wave50L34FieldNames.contains "classCount" = true ∧
      wave50L34FieldNames.contains "pTrial" = true :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The exact residual list of `PaperResidualFor50`: the Wave-49 list with
`factorization` removed.  Neither `zeroStrip` nor `zeroFree` nor `stark` was
ever an entry. -/
def wave50RemainingFieldNames : List String :=
  ["zetaRH", "localCount", "hbuchstab", "hparity",
   "conductorProduct", "siegelLower", "θ", "θ_pos",
   "kappa_le", "central_trace", "p_prime", "waterhouse_model",
   "orderCount_dominates_raw", "fiber", "p_ge_four",
   "hasseSupport",
   "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
   "budgetArithmetic",
   "cheb", "degree_pos", "degree_le_discLog", "discLog_ge_exp_one",
   "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"]

/-- The residual list literally is the displayed list. -/
theorem wave50RemainingFieldNames_exact :
    wave50RemainingFieldNames =
      ["zetaRH", "localCount", "hbuchstab", "hparity",
       "conductorProduct", "siegelLower", "θ", "θ_pos",
       "kappa_le", "central_trace", "p_prime", "waterhouse_model",
       "orderCount_dominates_raw", "fiber", "p_ge_four",
       "hasseSupport",
       "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
       "budgetArithmetic",
       "cheb", "degree_pos", "degree_le_discLog", "discLog_ge_exp_one",
       "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"] :=
  rfl

theorem wave50RemainingFieldNames_length : wave50RemainingFieldNames.length = 36 :=
  rfl

/-- **The Wave-50 list is exactly the Wave-49 list with `factorization`
removed.**  Nothing else moves. -/
theorem wave50RemainingFieldNames_eq_wave49_filter :
    wave50RemainingFieldNames =
      Cogentic.RandomizedPaperEndpointWave49.wave49RemainingFieldNames.filter
        (fun s => decide (s ≠ "factorization")) := by
  rw [Cogentic.RandomizedPaperEndpointWave49.wave49RemainingFieldNames_exact]
  decide

/-- **`factorization` is gone from the Wave-50 residual list.** -/
theorem wave50_no_factorization_residual :
    wave50RemainingFieldNames.contains "factorization" = false := by
  decide

/-- **No zero-free, strip or Stark residual is present.** -/
theorem wave50_no_zero_residuals :
    wave50RemainingFieldNames.contains "zeroFree" = false ∧
      wave50RemainingFieldNames.contains "zeroStrip" = false ∧
      wave50RemainingFieldNames.contains "stark" = false :=
  ⟨by decide, by decide, by decide⟩

/-- **The Wave-49 list still contains `factorization`**, while the Wave-50 list
does not: the removal is exactly that one entry. -/
theorem wave50_removes_exactly_factorization :
    Cogentic.RandomizedPaperEndpointWave49.wave49RemainingFieldNames.contains
        "factorization" = true ∧
      wave50RemainingFieldNames.contains "factorization" = false :=
  ⟨by decide, wave50_no_factorization_residual⟩

/-- Every Wave-49 residual other than `factorization` survives. -/
theorem wave50_contains_wave49_except_factorization :
    (Cogentic.RandomizedPaperEndpointWave49.wave49RemainingFieldNames.filter
        (fun s => decide (s ≠ "factorization"))).all
      (fun s => wave50RemainingFieldNames.contains s) = true := by
  rw [Cogentic.RandomizedPaperEndpointWave49.wave49RemainingFieldNames_exact]
  decide

/-- The genuine L34 residuals survive. -/
theorem wave50_l34_residuals :
    wave50RemainingFieldNames.contains "cheb" = true ∧
      wave50RemainingFieldNames.contains "degree_pos" = true ∧
      wave50RemainingFieldNames.contains "degree_le_discLog" = true ∧
      wave50RemainingFieldNames.contains "discLog_ge_exp_one" = true :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- The honest L27 side is unchanged: the two class-number residuals and the
Hasse support are still present. -/
theorem wave50_honest_l27_residuals :
    wave50RemainingFieldNames.contains "conductorProduct" = true ∧
      wave50RemainingFieldNames.contains "siegelLower" = true ∧
      wave50RemainingFieldNames.contains "hasseSupport" = true :=
  ⟨by decide, by decide, by decide⟩

/-- **The Wave-50 field names of `PaperResidualFor50` itself.** -/
def wave50FieldNames : List String :=
  ["l19", "l20_2", "l20_4", "l21", "l27_data", "l27_finish",
   "l30", "l34", "p1", "c1", "c2", "c3", "c4", "concrete", "concrete_eq",
   "c5Data", "loss_le"]

theorem wave50FieldNames_length : wave50FieldNames.length = 17 := rfl

/-- **The record itself carries no `factorization` field.** -/
theorem wave50_no_factorization_field :
    wave50FieldNames.contains "factorization" = false := by
  decide

end Cogentic.RandomizedL34NoZeroFree

/-! ## Axiom audit -/

#print axioms Cogentic.RandomizedL34NoZeroFree.Wave50L34Inputs.T_def
#print axioms Cogentic.RandomizedL34NoZeroFree.Wave50L34Inputs.T_ge_one
#print axioms Cogentic.RandomizedL34NoZeroFree.Wave50L34Inputs.two_le_T
#print axioms Cogentic.RandomizedL34NoZeroFree.Wave50L34Inputs.toRange
#print axioms Cogentic.RandomizedL34NoZeroFree.Wave50L34Inputs.errorNegligible
#print axioms Cogentic.RandomizedL34NoZeroFree.Wave50L34Inputs.degreeOneLoss
#print axioms Cogentic.RandomizedL34NoZeroFree.Wave50L34Inputs.inertLower
#print axioms Cogentic.RandomizedL34NoZeroFree.Wave50L34Inputs.probeLower
#print axioms Cogentic.RandomizedL34NoZeroFree.Wave50L34Inputs.loss_eq
#print axioms Cogentic.RandomizedL34NoZeroFree.Wave50L34Inputs.loss_le_probeMiss
#print axioms Cogentic.RandomizedL34NoZeroFree.Wave50L34Inputs.probeMiss_le_ledger
#print axioms Cogentic.RandomizedL34NoZeroFree.Wave50L34Inputs.loss_le_ledger
#print axioms Cogentic.RandomizedL34NoZeroFree.Wave50L34Inputs.loss_le_paper
#print axioms Cogentic.RandomizedL34NoZeroFree.Wave50L34Inputs.ratedLeaf
#print axioms Cogentic.RandomizedL34NoZeroFree.Wave50L34Inputs.ratedLeaf_loss_eq
#print axioms Cogentic.RandomizedL34NoZeroFree.Wave50L34Inputs.ratedLeaf_loss_pos
#print axioms Cogentic.RandomizedL34NoZeroFree.Wave50L34Inputs.ratedLeaf_slot
#print axioms Cogentic.RandomizedL34NoZeroFree.PaperResidualFor50.toFullyDischargedInputs
#print axioms Cogentic.RandomizedL34NoZeroFree.wave50Slots_total_eq
#print axioms Cogentic.RandomizedL34NoZeroFree.wave50Slots_l34_loss_eq
#print axioms Cogentic.RandomizedL34NoZeroFree.PaperResidualFor50.toFullyDischargedInputs_l34
#print axioms Cogentic.RandomizedL34NoZeroFree.PaperResidualFor50.toFullyDischargedInputs_l27
#print axioms Cogentic.RandomizedL34NoZeroFree.PaperResidualFor50.l34_loss_eq
#print axioms Cogentic.RandomizedL34NoZeroFree.PaperResidualFor50.l34_cheb
#print axioms Cogentic.RandomizedL34NoZeroFree.PaperResidualFor50.l34_range_residual
#print axioms Cogentic.RandomizedL34NoZeroFree.PaperResidualFor50.l34_range
#print axioms Cogentic.RandomizedL34NoZeroFree.serialized_assembled_balancedEnvelopeInfimum_from_wave50Inputs
#print axioms Cogentic.RandomizedL34NoZeroFree.wave50L34FieldNames_length
#print axioms Cogentic.RandomizedL34NoZeroFree.wave50_L34_no_vacuous_fields
#print axioms Cogentic.RandomizedL34NoZeroFree.wave50_L34_genuine_content
#print axioms Cogentic.RandomizedL34NoZeroFree.wave50RemainingFieldNames_exact
#print axioms Cogentic.RandomizedL34NoZeroFree.wave50RemainingFieldNames_length
#print axioms Cogentic.RandomizedL34NoZeroFree.wave50RemainingFieldNames_eq_wave49_filter
#print axioms Cogentic.RandomizedL34NoZeroFree.wave50_no_factorization_residual
#print axioms Cogentic.RandomizedL34NoZeroFree.wave50_no_zero_residuals
#print axioms Cogentic.RandomizedL34NoZeroFree.wave50_removes_exactly_factorization
#print axioms Cogentic.RandomizedL34NoZeroFree.wave50_contains_wave49_except_factorization
#print axioms Cogentic.RandomizedL34NoZeroFree.wave50_l34_residuals
#print axioms Cogentic.RandomizedL34NoZeroFree.wave50_honest_l27_residuals
#print axioms Cogentic.RandomizedL34NoZeroFree.wave50FieldNames_length
#print axioms Cogentic.RandomizedL34NoZeroFree.wave50_no_factorization_field
