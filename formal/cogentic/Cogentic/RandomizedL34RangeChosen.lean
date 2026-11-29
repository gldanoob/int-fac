import Cogentic.RandomizedL34RangeArithmetic
import Cogentic.RandomizedPaperEndpointWave46

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# L34: the `rangeArithmetic` residual removed by *choosing* the paper parameters

The Wave-38/39 L34 block carried the bundled field

```
rangeArithmetic : L34RangeExponentArithmetic K C T degree discLog
```

whose seven fields were

```
0 < K, K ≤ 1, 1 ≤ C, 0 < degree n, degree n ≤ discLog n,
Real.exp 1 ≤ discLog n, T n = paperRangeT C discLog n.
```

The point of this file is that the paper's parameters are *chosen*, not
determined by the analytic record.  We fix the concrete choice

```
K = 1,  C = 1,  T n = exp ((log (discLog n))²) = paperRangeT 1 discLog n.
```

Then four of the seven arithmetic fields become theorems:

* `chosenK_pos : 0 < (1 : ℝ)`,
* `chosenK_le_one : (1 : ℝ) ≤ 1`,
* `chosenC_ge_one : (1 : ℝ) ≤ 1`,
* `chosenT_eq_paperRangeT : chosenT discLog = paperRangeT 1 discLog`.

What remains is exactly the genuinely independent arithmetic data of the
extension `E = K(√γ)`:

* `degree_pos : ∀ n, 0 < degree n`,
* `degree_le_discLog : ∀ n, degree n ≤ discLog n`
  (the paper's `2d ≤ log |Δ_E|`),
* `discLog_ge_exp_one : ∀ n, Real.exp 1 ≤ discLog n`
  (the size condition `1 ≤ log log |Δ_E|`).

None of these three follows from the rest of the Wave-46 block.  In that block
`degree` and `discLog` are free sequences: the only inequalities relating them
were precisely the removed `rangeArithmetic` bundle.  The remaining fields are
either analytic hypotheses stated at the chosen parameters (`cheb`,
`error_scalar`, `scale_cubic`, …) or inequalities through a division by
`degree`, which Lean evaluates as `0` at `degree n = 0`; they carry no
positivity of `degree` and no relation between `degree` and `discLog`.  The
Stark side condition `paperBeta0_ge_half` does not help either: it is stated for
`paperBeta0 F discLog = 1 - 1/(4 F discLog)`, and at `discLog = 0` the junk
value `1/0 = 0` makes it the trivial `1/2 ≤ 1`; even `discLog_pos` is not
recovered from it.  The three facts are therefore kept as the reduced residual
bundle `L34ChosenRange degree discLog`.  (`discLog_pos` itself is *derived*
from `discLog_ge_exp_one`, and is not a separate residual.)

## What is proved

* `L34ChosenRange.toRangeArithmetic` — the chosen `K`, `C`, `T` together with
  the three residual facts reconstruct the full
  `L34RangeExponentArithmetic 1 1 (paperRangeT 1 discLog) degree discLog`.
* `Wave48L34Inputs` — the Wave-39 L34 block with `K`, `C`, `T`, `T_ge_one` and
  `rangeArithmetic` deleted and with `rangeData : L34ChosenRange degree discLog`
  substituted.  The chosen `T` is definitionally `paperRangeT 1 discLog`.
* `Wave48L34Inputs.toWave39L34Inputs` — transport to the Wave-39 block, filling
  `K = 1`, `C = 1`, `T = paperRangeT 1 discLog`, deriving `T_ge_one` and
  reconstructing `rangeArithmetic` from `rangeData`.
* `PaperResidualFor48` and
  `serialized_assembled_balancedEnvelopeInfimum_from_wave48Inputs` — the
  Wave-46 record and endpoint with the chosen L34 block.
* `wave48RemainingFieldNames` — the Wave-46 residual list with the single
  `rangeArithmetic` entry replaced by exactly the three explicit facts
  `degree_pos`, `degree_le_discLog`, `discLog_ge_exp_one`.

No `sorry`, `admit`, `axiom`, `native_decide`, and no loss, probability, count,
class number or error is set to zero.
-/

noncomputable section

namespace Cogentic.RandomizedL34RangeChosen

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
open Cogentic.RandomizedL34Range
open Cogentic.RandomizedL34RangeArithmetic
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
open Cogentic.RandomizedPaperLeafStatements
open Cogentic.RandomizedPreprocessing
open Cogentic.RandomizedSerializedDriver
open Cogentic.RandomizedUniversalSchedule
open Cogentic.RandomizedWave17Audit

universe u v

/-! ## 1. The chosen parameter `T = exp ((log |Δ|)²)` -/

/-- **The chosen paper parameter.**  With `C = 1` and `K = 1`, the polynomial
parameter is `T n = exp ((log (discLog n))²)`. -/
def chosenT (discLog : ℕ → ℝ) : ℕ → ℝ :=
  paperRangeT 1 discLog

/-- The defining equation of `chosenT`. -/
theorem chosenT_def (discLog : ℕ → ℝ) (n : ℕ) :
    chosenT discLog n = Real.exp ((Real.log (discLog n)) ^ 2) := by
  simp [chosenT, paperRangeT]

/-- The chosen `T` is literally `paperRangeT 1 discLog`. -/
theorem chosenT_eq_paperRangeT (discLog : ℕ → ℝ) :
    chosenT discLog = paperRangeT 1 discLog := rfl

/-- The chosen `T` is positive. -/
theorem chosenT_pos (discLog : ℕ → ℝ) (n : ℕ) : 0 < chosenT discLog n :=
  Real.exp_pos _

/-- **The chosen `T` is at least one**, for *every* `discLog`.  This no longer
has to be a field: the square `(log (discLog n))²` is nonnegative. -/
theorem chosenT_ge_one (discLog : ℕ → ℝ) (n : ℕ) : 1 ≤ chosenT discLog n := by
  rw [chosenT_def]
  calc
    (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
    _ ≤ Real.exp ((Real.log (discLog n)) ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.log (discLog n))])

/-- **The chosen range constant is positive.** -/
theorem chosenK_pos : (0 : ℝ) < 1 := zero_lt_one

/-- **The chosen range constant is at most one.** -/
theorem chosenK_le_one : (1 : ℝ) ≤ 1 := le_rfl

/-- **The chosen exponent constant is at least one.** -/
theorem chosenC_ge_one : (1 : ℝ) ≤ 1 := le_rfl

/-! ## 2. The reduced, genuinely independent range data -/

/-- **The genuinely independent arithmetic data of the extension `E = K(√γ)`.**

These are the three facts that remain once `K = 1`, `C = 1` and
`T = paperRangeT 1 discLog` are chosen.  They are not implied by the rest of
the L34 block: `degree` and `discLog` are free sequences there, and the only
fields relating them were the removed `rangeArithmetic` bundle. -/
structure L34ChosenRange (degree discLog : ℕ → ℝ) : Prop where
  /-- **Genuine positivity of the absolute degree.** -/
  degree_pos : ∀ n, 0 < degree n
  /-- **The degree / discriminant relation** `d ≤ log |Δ_E|`
  (the paper's `2d ≤ log |Δ_E|`). -/
  degree_le_discLog : ∀ n, degree n ≤ discLog n
  /-- **The size condition** `log |Δ_E| ≥ e`, i.e. `1 ≤ log log |Δ_E|`. -/
  discLog_ge_exp_one : ∀ n, Real.exp 1 ≤ discLog n

namespace L34ChosenRange

/-- **The converse reduction.**  At the chosen parameters, the full
`L34RangeExponentArithmetic` bundle contains nothing beyond its three
arithmetic fields. -/
theorem ofRangeArithmetic {degree discLog : ℕ → ℝ}
    (A : L34RangeExponentArithmetic 1 1 (chosenT discLog) degree discLog) :
    L34ChosenRange degree discLog where
  degree_pos := A.degree_pos
  degree_le_discLog := A.degree_le_discLog
  discLog_ge_exp_one := A.discLog_ge_exp_one

variable {degree discLog : ℕ → ℝ}
variable (R : L34ChosenRange degree discLog)
include R

/-- `log |Δ_E|` is positive, derived from the size condition. -/
theorem discLog_pos (n : ℕ) : 0 < discLog n :=
  lt_of_lt_of_le (Real.exp_pos 1) (R.discLog_ge_exp_one n)

/-- `1 ≤ log log |Δ_E|`, derived from the size condition. -/
theorem log_discLog_ge_one (n : ℕ) : 1 ≤ Real.log (discLog n) :=
  (Real.le_log_iff_exp_le (R.discLog_pos n)).mpr (R.discLog_ge_exp_one n)

/-- **The size condition gives `T ≥ 2`.**  This is where
`discLog_ge_exp_one` enters: it gives `1 ≤ log log |Δ|`, hence
`exp ((log |Δ|)²) ≥ exp 1 > 2`. -/
theorem two_le_chosenT (n : ℕ) : 2 ≤ chosenT discLog n :=
  paperRangeT_ge_two le_rfl (R.log_discLog_ge_one n)

/-- **The full `L34RangeExponentArithmetic` at the chosen parameters.**  The
three residual facts plus `K = 1`, `C = 1` and `T = paperRangeT 1 discLog`
reconstruct the seven-field bundle. -/
theorem toRangeArithmetic :
    L34RangeExponentArithmetic 1 1 (chosenT discLog) degree discLog where
  K_pos := chosenK_pos
  K_le_one := chosenK_le_one
  C_ge_one := chosenC_ge_one
  degree_pos := R.degree_pos
  degree_le_discLog := R.degree_le_discLog
  discLog_ge_exp_one := R.discLog_ge_exp_one
  T_eq := fun _ => rfl

/-- The same reconstruction written with `paperRangeT 1 discLog` explicitly. -/
theorem toRangeArithmetic_paperRangeT :
    L34RangeExponentArithmetic 1 1 (paperRangeT 1 discLog) degree discLog :=
  R.toRangeArithmetic

/-- **The packaged `T⁶` range input**, derived from the chosen parameters and
the three residual facts. -/
theorem toChebotarevT6RangeInput :
    ChebotarevT6RangeInput 1 (chosenT discLog) degree discLog :=
  R.toRangeArithmetic.toChebotarevT6RangeInput

/-- **The pointwise `T⁶` range budget** at the chosen parameters. -/
theorem rangeT6 (n : ℕ) :
    degree n * (discLog n) ^ 2 ≤ Real.log 2 * (chosenT discLog n) ^ 6 := by
  simpa using R.toChebotarevT6RangeInput.toChebotarevRangeT6 n

end L34ChosenRange

/-- **The exact reduction of the range bundle.**  At `K = 1`, `C = 1` and
`T = exp ((log |Δ|)²)`, the seven-field `L34RangeExponentArithmetic` is
equivalent to the three genuinely independent range facts. -/
theorem l34RangeArithmetic_iff_chosenRange {degree discLog : ℕ → ℝ} :
    L34RangeExponentArithmetic 1 1 (chosenT discLog) degree discLog ↔
      L34ChosenRange degree discLog :=
  ⟨L34ChosenRange.ofRangeArithmetic, L34ChosenRange.toRangeArithmetic⟩

/-! ## 3. The Wave-48 L34 block: `K`, `C`, `T`, `T_ge_one` and
`rangeArithmetic` are gone -/

/-- **The Wave-48 L34 block.**

It is the Wave-39 block with the four parameter fields `K`, `C`, `T`,
`T_ge_one` and the arithmetic bundle `rangeArithmetic` removed.  The parameters
are chosen definitionally:

```
K = 1,  C = 1,  T n = exp ((log (discLog n))²),
```

and the only range arithmetic kept is `rangeData : L34ChosenRange degree
discLog`, i.e. `degree_pos`, `degree_le_discLog`, `discLog_ge_exp_one`.
Every analytic field is stated at the chosen `T` and `C`. -/
structure Wave48L34Inputs (K : Type u) [Field K] [NumberField K]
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
  /-- The zero-free-region constant `c_z`. -/
  cz : ℝ
  /-- The zero-free-region constant is positive. -/
  cz_pos : 0 < cz
  /-- **The explicit abelian factorization**: away from the pole, `ζ_K` is the
  product of the Dirichlet `L`-functions of `χ`. -/
  factorization : DedekindZetaFactorsIntoDirichletOffPole K ι N χ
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
  /-- The factorial factor is positive. -/
  starkF_pos : ∀ n, 0 < F n
  /-- **The paper's arithmetic side condition** `1/2 ≤ paperBeta0 F discLog`. -/
  paperBeta0_ge_half : ∀ n, 1 / 2 ≤ paperBeta0 F discLog n

namespace Wave48L34Inputs

variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}

/-- The chosen range constant, definitionally `1`. -/
def rangeK (_S : Wave48L34Inputs K ι N χ) : ℝ := 1

/-- The chosen exponent constant, definitionally `1`. -/
def rangeC (_S : Wave48L34Inputs K ι N χ) : ℝ := 1

/-- The chosen polynomial parameter, definitionally `paperRangeT 1 discLog`. -/
def rangeT (S : Wave48L34Inputs K ι N χ) : ℕ → ℝ :=
  chosenT S.discLog

/-- The chosen range constant is `1`. -/
theorem rangeK_eq (S : Wave48L34Inputs K ι N χ) : S.rangeK = 1 := rfl

/-- **The chosen range constant is positive**, derived rather than assumed. -/
theorem rangeK_pos (S : Wave48L34Inputs K ι N χ) : 0 < S.rangeK :=
  chosenK_pos

/-- **The chosen range constant is at most one**, derived rather than assumed. -/
theorem rangeK_le_one (S : Wave48L34Inputs K ι N χ) : S.rangeK ≤ 1 :=
  chosenK_le_one

/-- The chosen exponent constant is `1`. -/
theorem rangeC_eq (S : Wave48L34Inputs K ι N χ) : S.rangeC = 1 := rfl

/-- **The chosen exponent constant is at least one**, derived rather than
assumed. -/
theorem rangeC_ge_one (S : Wave48L34Inputs K ι N χ) : 1 ≤ S.rangeC :=
  chosenC_ge_one

/-- The chosen parameter is `paperRangeT 1 discLog`. -/
theorem rangeT_eq (S : Wave48L34Inputs K ι N χ) :
    S.rangeT = paperRangeT 1 S.discLog := rfl

/-- The chosen parameter is the exponential `exp ((log |Δ|)²)`. -/
theorem rangeT_apply (S : Wave48L34Inputs K ι N χ) (n : ℕ) :
    S.rangeT n = Real.exp ((Real.log (S.discLog n)) ^ 2) :=
  chosenT_def S.discLog n

/-- `degree_pos`, the first reduced residual fact. -/
theorem degree_pos (S : Wave48L34Inputs K ι N χ) (n : ℕ) : 0 < S.degree n :=
  S.rangeData.degree_pos n

/-- `degree_le_discLog`, the second reduced residual fact. -/
theorem degree_le_discLog (S : Wave48L34Inputs K ι N χ) (n : ℕ) :
    S.degree n ≤ S.discLog n :=
  S.rangeData.degree_le_discLog n

/-- `discLog_ge_exp_one`, the third reduced residual fact. -/
theorem discLog_ge_exp_one (S : Wave48L34Inputs K ι N χ) (n : ℕ) :
    Real.exp 1 ≤ S.discLog n :=
  S.rangeData.discLog_ge_exp_one n

/-- `log |Δ_E|` is positive, derived from the size condition. -/
theorem discLog_pos (S : Wave48L34Inputs K ι N χ) (n : ℕ) : 0 < S.discLog n :=
  S.rangeData.discLog_pos n

/-- `1 ≤ log log |Δ_E|`, derived from the size condition. -/
theorem log_discLog_ge_one (S : Wave48L34Inputs K ι N χ) (n : ℕ) :
    1 ≤ Real.log (S.discLog n) :=
  S.rangeData.log_discLog_ge_one n

/-- **The reconstructed raw range bundle** at the chosen parameters. -/
theorem toRangeArithmetic (S : Wave48L34Inputs K ι N χ) :
    L34RangeExponentArithmetic 1 1 (chosenT S.discLog) S.degree S.discLog :=
  S.rangeData.toRangeArithmetic

/-- **The derived packaged `T⁶` range input** at the chosen parameters. -/
theorem toRange (S : Wave48L34Inputs K ι N χ) :
    ChebotarevT6RangeInput 1 (chosenT S.discLog) S.degree S.discLog :=
  S.rangeData.toChebotarevT6RangeInput

/-- **`T` is at least one**, derived rather than assumed. -/
theorem T_ge_one (S : Wave48L34Inputs K ι N χ) (n : ℕ) : 1 ≤ chosenT S.discLog n :=
  chosenT_ge_one S.discLog n

/-- **`T ≥ 2`**, derived from the size condition `discLog_ge_exp_one`. -/
theorem two_le_T (S : Wave48L34Inputs K ι N χ) (n : ℕ) :
    2 ≤ chosenT S.discLog n :=
  S.rangeData.two_le_chosenT n

/-- **The pointwise `T⁶` range budget**, derived. -/
theorem rangeT6 (S : Wave48L34Inputs K ι N χ) (n : ℕ) :
    S.degree n * (S.discLog n) ^ 2 ≤
      Real.log 2 * (chosenT S.discLog n) ^ 6 :=
  S.rangeData.rangeT6 n

/-- **Transport to the Wave-39 L34 block.**  The parameter fields are filled
with the chosen values `K = 1`, `C = 1`, `T = paperRangeT 1 discLog`;
`T_ge_one` is the theorem `chosenT_ge_one`; and `rangeArithmetic` is
reconstructed from the three reduced residual facts.  Every other field is
copied verbatim. -/
noncomputable def toWave39L34Inputs (S : Wave48L34Inputs K ι N χ) :
    Wave39L34Inputs K ι N χ where
  degree := S.degree
  discLog := S.discLog
  F := S.F
  T := chosenT S.discLog
  count := S.count
  inertCount := S.inertCount
  degreeOneInert := S.degreeOneInert
  liX := S.liX
  liBeta0 := S.liBeta0
  pTrial := S.pTrial
  actualMiss := S.actualMiss
  classCount := S.classCount
  R := S.R
  cz := S.cz
  cz_pos := S.cz_pos
  factorization := S.factorization
  K := 1
  C := 1
  cZ := S.cZ
  cbr := S.cbr
  csel := S.csel
  Ch := S.Ch
  rangeArithmetic := S.rangeData.toRangeArithmetic
  T_ge_one := chosenT_ge_one S.discLog
  cheb := S.cheb
  inert_ge_count := S.inert_ge_count
  bracket := S.bracket
  error_scalar := S.error_scalar
  degree_loss_scalar := S.degree_loss_scalar
  degree_one_reduction := S.degree_one_reduction
  selection := S.selection
  budget := S.budget
  classCount_pos := S.classCount_pos
  classCubic := S.classCubic
  constant_margin := S.constant_margin
  scale_cubic := S.scale_cubic
  actualMiss_nonneg := S.actualMiss_nonneg
  union_bound := S.union_bound
  pTrial_nonneg := S.pTrial_nonneg
  pTrial_le_one := S.pTrial_le_one
  starkF_pos := S.starkF_pos
  paperBeta0_ge_half := S.paperBeta0_ge_half

/-- The transport fills the chosen parameters definitionally. -/
theorem toWave39L34Inputs_params (S : Wave48L34Inputs K ι N χ) :
    S.toWave39L34Inputs.K = 1 ∧
      S.toWave39L34Inputs.C = 1 ∧
      S.toWave39L34Inputs.T = paperRangeT 1 S.discLog :=
  ⟨rfl, rfl, rfl⟩

/-- The transport leaves the actual probe miss unchanged. -/
theorem toWave39L34Inputs_actualMiss (S : Wave48L34Inputs K ι N χ) :
    S.toWave39L34Inputs.actualMiss = S.actualMiss := rfl

/-- The transported range bundle is the reconstructed one. -/
theorem toWave39L34Inputs_rangeArithmetic (S : Wave48L34Inputs K ι N χ) :
    S.toWave39L34Inputs.rangeArithmetic = S.rangeData.toRangeArithmetic := rfl

/-- The transported L34 loss is exactly the actual probe miss. -/
theorem toWave39L34Inputs_loss_eq (line : DirichletLZerosOnLine)
    (S : Wave48L34Inputs K ι N χ) (n : ℕ) :
    (S.toWave39L34Inputs.ratedLeaf line).loss n = S.actualMiss n :=
  S.toWave39L34Inputs.ratedLeaf_loss_eq line n

end Wave48L34Inputs

/-! ## 4. The Wave-48 combined record -/

/-- **The Wave-48 combined residual record.**

It is the Wave-46 record with its L34 block replaced by `Wave48L34Inputs`, i.e.
with `K = 1`, `C = 1`, `T = exp ((log |Δ|)²)` chosen and with the
`rangeArithmetic` bundle reduced to `L34ChosenRange degree discLog`.  The C5
loss adapter is stated against the same Wave-45 ledger, reached through
`l34.toWave39L34Inputs`, so the chosen L34 block introduces no ledger change. -/
structure PaperResidualFor48 (line : DirichletLZerosOnLine)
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
  /-- **The parent L27.1 ECM data without Hasse.** -/
  l27_data : L27_1SupportInputs
  /-- **The Wave-46 reduced L27 block**. -/
  l27_finish : Wave46L27DefinedInputs l27_data
  /-- **L30 with the sharp count derived**. -/
  l30 : Wave31L30Inputs
  /-- **L34 with the paper parameters chosen**: `K = 1`, `C = 1`,
  `T = exp ((log |Δ|)²)`, and only `degree_pos`, `degree_le_discLog`,
  `discLog_ge_exp_one` retained as range arithmetic. -/
  l34 : Wave48L34Inputs K ι N χ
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
  /-- Adapter: the concrete C5 loss is dominated by the same Wave-45 ledger,
  reached through the transported Wave-39 L34 block. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave45Slots line l19 l20_2 l20_4 l21 l27_data
        l27_finish.toWave45L27DefinedInputs.toWave44L27Inputs l30
        l34.toWave39L34Inputs p1).total n

namespace PaperResidualFor48

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **Transport to the Wave-46 record.**  Only the L34 block is replaced, by
`Wave48L34Inputs.toWave39L34Inputs`; the ledger and the loss adapter are
definitionally unchanged. -/
noncomputable def toPaperResidualFor46
    (I : PaperResidualFor48 line K ι N χ E D) :
    PaperResidualFor46 line K ι N χ E D where
  l19 := I.l19
  l20_2 := I.l20_2
  l20_4 := I.l20_4
  l21 := I.l21
  l27_data := I.l27_data
  l27_finish := I.l27_finish
  l30 := I.l30
  l34 := I.l34.toWave39L34Inputs
  p1 := I.p1
  c1 := I.c1
  c2 := I.c2
  c3 := I.c3
  c4 := I.c4
  concrete := I.concrete
  concrete_eq := I.concrete_eq
  c5Data := I.c5Data
  loss_le := I.loss_le

/-- The transport replaces only the L34 block. -/
theorem toPaperResidualFor46_l34
    (I : PaperResidualFor48 line K ι N χ E D) :
    I.toPaperResidualFor46.l34 = I.l34.toWave39L34Inputs := rfl

/-- The chosen parameters survive the transport. -/
theorem toPaperResidualFor46_l34_params
    (I : PaperResidualFor48 line K ι N χ E D) :
    I.toPaperResidualFor46.l34.K = 1 ∧
      I.toPaperResidualFor46.l34.C = 1 ∧
      I.toPaperResidualFor46.l34.T = paperRangeT 1 I.l34.discLog :=
  I.l34.toWave39L34Inputs_params

/-- The loss adapter is unchanged by the parameter choice. -/
theorem toPaperResidualFor46_loss_le
    (I : PaperResidualFor48 line K ι N χ E D) (n : ℕ) (hN : 3 ≤ n) :
    I.toPaperResidualFor46.loss_le n hN = I.loss_le n hN := rfl

/-- **Transport to `FullyDischargedInputs`**, through the Wave-46 record. -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor48 line K ι N χ E D) : FullyDischargedInputs E D :=
  I.toPaperResidualFor46.toFullyDischargedInputs

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor48 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

/-- **The reduced L34 range residual is exactly the three explicit facts.** -/
theorem l34_range_residual
    (I : PaperResidualFor48 line K ι N χ E D) :
    0 < (1 : ℝ) ∧ (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧
      I.l34.rangeT = paperRangeT 1 I.l34.discLog ∧
      (∀ n, 0 < I.l34.degree n) ∧
      (∀ n, I.l34.degree n ≤ I.l34.discLog n) ∧
      (∀ n, Real.exp 1 ≤ I.l34.discLog n) :=
  ⟨chosenK_pos, chosenK_le_one, chosenC_ge_one, I.l34.rangeT_eq,
    I.l34.degree_pos, I.l34.degree_le_discLog, I.l34.discLog_ge_exp_one⟩

/-- **The L34 range input is derived** from the three reduced facts. -/
theorem l34_range (I : PaperResidualFor48 line K ι N χ E D) :
    ChebotarevT6RangeInput 1 (chosenT I.l34.discLog) I.l34.degree I.l34.discLog :=
  I.l34.toRange

/-- **The effective Chebotarev residual `cheb` is retained.** -/
theorem l34_cheb (I : PaperResidualFor48 line K ι N χ E D) :
    ChebotarevResidualInput 1 I.l34.cZ (cutoff (chosenT I.l34.discLog))
      I.l34.degree I.l34.count I.l34.liX I.l34.liBeta0 :=
  I.l34.cheb

/-- **The Wave-35 explicit abelian factorization is retained.** -/
theorem l34_factorization (I : PaperResidualFor48 line K ι N χ E D) :
    DedekindZetaFactorsIntoDirichletOffPole K ι N χ :=
  I.l34.factorization

/-- The L34 loss is exactly the actual probe miss. -/
theorem l34_loss_eq (I : PaperResidualFor48 line K ι N χ E D) (n : ℕ) :
    (I.l34.toWave39L34Inputs.ratedLeaf line).loss n = I.l34.actualMiss n :=
  I.l34.toWave39L34Inputs_loss_eq line n

end PaperResidualFor48

/-! ## 5. The Wave-48 endpoint -/

/-- **The schedule-indexed form of the Wave-48 record.** -/
abbrev PaperResidualFor48Schedule (line : DirichletLZerosOnLine)
    (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i))
    (E : ∀ _s n, 3 ≤ n → HardEpochData n) (D : ℝ)
    (s : BalancedRationalSchedule) :=
  PaperResidualFor48 line K ι N χ (E s) D

/-- **Wave-48 paper endpoint.**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`,
every explicit abelian factorization, and every balanced-schedule epoch family
`E` carrying a `PaperResidualFor48 line K ι N χ (E s) D` record, the kernel
driver outputs a permutation of `n.primeFactorsList` with expected serialized
bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

The L34 block now chooses the paper parameters `K = 1`, `C = 1` and
`T = exp ((log |Δ|)²)` definitionally, and keeps only the three genuinely
independent range facts. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave48Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor48 line K ι N χ (E s) D) →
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
    serialized_assembled_balancedEnvelopeInfimum_from_wave46Inputs line
  refine ⟨k, sound, ?_⟩
  intro K instK instNF ι instF instDec N instN χ E hI
  exact hmain K ι N χ E fun s D hvalid => (hI s D hvalid).toPaperResidualFor46

/-! ## 6. Residual accounting -/

/-- The field names of `Wave48L34Inputs`.  `K`, `C`, `T`, `T_ge_one` and
`rangeArithmetic` are absent; the reduced range bundle is `rangeData`. -/
def wave48L34FieldNames : List String :=
  ["degree", "discLog", "F", "count",
   "inertCount", "degreeOneInert", "liX", "liBeta0", "pTrial", "actualMiss",
   "classCount", "R", "cz", "cz_pos", "factorization",
   "cZ", "cbr", "csel", "Ch", "rangeData",
   "cheb", "inert_ge_count", "bracket", "error_scalar", "degree_loss_scalar",
   "degree_one_reduction", "selection", "budget", "classCount_pos", "classCubic",
   "constant_margin", "scale_cubic", "actualMiss_nonneg", "union_bound",
   "pTrial_nonneg", "pTrial_le_one", "starkF_pos", "paperBeta0_ge_half"]

theorem wave48L34FieldNames_length : wave48L34FieldNames.length = 38 := rfl

/-- **`rangeArithmetic` is not a field of the Wave-48 L34 block.** -/
theorem wave48_L34_no_rangeArithmetic :
    wave48L34FieldNames.contains "rangeArithmetic" = false := by
  decide

/-- **`K`, `C`, `T` and `T_ge_one` are no longer fields.** -/
theorem wave48_L34_no_parameter_fields :
    wave48L34FieldNames.all
        (fun s => decide (s ≠ "K" ∧ s ≠ "C" ∧ s ≠ "T" ∧ s ≠ "T_ge_one")) = true := by
  decide

/-- **The reduced range bundle is a field**, together with the factorization. -/
theorem wave48_L34_content :
    wave48L34FieldNames.contains "rangeData" = true ∧
      wave48L34FieldNames.contains "factorization" = true :=
  ⟨by decide, by decide⟩

/-- The field names of `PaperResidualFor48`. -/
def wave48FieldNames : List String :=
  ["l19", "l20_2", "l20_4", "l21", "l27_data", "l27_finish",
   "l30", "l34", "p1", "c1", "c2", "c3", "c4", "concrete", "concrete_eq",
   "c5Data", "loss_le"]

theorem wave48FieldNames_length : wave48FieldNames.length = 17 := rfl

/-- **The exact Wave-48 residual list.**  It is the Wave-46 list with the single
`rangeArithmetic` entry replaced by the three explicit facts
`degree_pos`, `degree_le_discLog`, `discLog_ge_exp_one`. -/
def wave48RemainingFieldNames : List String :=
  ["zetaRH", "localCount", "hbuchstab", "hparity",
   "conductorProduct", "siegelLower", "θ", "θ_pos",
   "kappa_le", "central_trace", "p_prime", "waterhouse_model",
   "orderCount_dominates_raw", "fiber", "p_ge_four",
   "hasseSupport",
   "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
   "budgetArithmetic",
   "factorization", "cheb", "degree_pos", "degree_le_discLog",
   "discLog_ge_exp_one",
   "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"]

/-- The residual list literally is the displayed list. -/
theorem wave48RemainingFieldNames_exact :
    wave48RemainingFieldNames =
      ["zetaRH", "localCount", "hbuchstab", "hparity",
       "conductorProduct", "siegelLower", "θ", "θ_pos",
       "kappa_le", "central_trace", "p_prime", "waterhouse_model",
       "orderCount_dominates_raw", "fiber", "p_ge_four",
       "hasseSupport",
       "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
       "budgetArithmetic",
       "factorization", "cheb", "degree_pos", "degree_le_discLog",
       "discLog_ge_exp_one",
       "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"] :=
  rfl

theorem wave48RemainingFieldNames_length : wave48RemainingFieldNames.length = 37 :=
  rfl

/-- **The Wave-48 list is the Wave-46 list with `rangeArithmetic` expanded to
the three explicit range facts.**  Nothing else moves. -/
theorem wave48RemainingFieldNames_eq_wave46_expand :
    wave48RemainingFieldNames =
      Cogentic.RandomizedPaperEndpointWave46.wave46RemainingFieldNames.flatMap
        (fun s => if s = "rangeArithmetic" then
          ["degree_pos", "degree_le_discLog", "discLog_ge_exp_one"] else [s]) := by
  decide

/-- **`rangeArithmetic` is gone from the Wave-48 residual list.** -/
theorem wave48_no_rangeArithmetic_residual :
    wave48RemainingFieldNames.contains "rangeArithmetic" = false := by
  decide

/-- **The removed bundle is replaced by exactly the three explicit facts.** -/
theorem wave48_range_residual_exact :
    wave48RemainingFieldNames.filter
        (fun s => decide (s = "degree_pos" ∨ s = "degree_le_discLog" ∨
          s = "discLog_ge_exp_one")) =
      ["degree_pos", "degree_le_discLog", "discLog_ge_exp_one"] := by
  decide

/-- **Every Wave-46 residual other than `rangeArithmetic` survives.** -/
theorem wave48_contains_wave46_except_rangeArithmetic :
    (Cogentic.RandomizedPaperEndpointWave46.wave46RemainingFieldNames.filter
        (fun s => decide (s ≠ "rangeArithmetic"))).all
      (fun s => wave48RemainingFieldNames.contains s) = true := by
  decide

/-- **The Wave-46 list still contains `rangeArithmetic`**, while the Wave-48
list does not: the choice removes exactly that entry. -/
theorem wave48_removes_exactly :
    Cogentic.RandomizedPaperEndpointWave46.wave46RemainingFieldNames.contains
        "rangeArithmetic" = true ∧
      wave48RemainingFieldNames.contains "rangeArithmetic" = false :=
  ⟨by decide, wave48_no_rangeArithmetic_residual⟩

/-- The three range facts are all present in the residual list. -/
theorem wave48_range_facts_residual :
    wave48RemainingFieldNames.contains "degree_pos" = true ∧
      wave48RemainingFieldNames.contains "degree_le_discLog" = true ∧
      wave48RemainingFieldNames.contains "discLog_ge_exp_one" = true :=
  ⟨by decide, by decide, by decide⟩

/-- The `T⁶` range input no longer needs its own residual entry: it is derived
from the three facts by `L34ChosenRange.toChebotarevT6RangeInput`. -/
theorem wave48_range_derived {line : DirichletLZerosOnLine}
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}
    (I : PaperResidualFor48 line K ι N χ E D) :
    ChebotarevT6RangeInput 1 (chosenT I.l34.discLog) I.l34.degree I.l34.discLog :=
  I.l34.toRange

/-! ## Axiom audit -/

#print axioms chosenT_def
#print axioms chosenT_pos
#print axioms chosenT_ge_one
#print axioms chosenK_pos
#print axioms chosenK_le_one
#print axioms chosenC_ge_one
#print axioms L34ChosenRange.discLog_pos
#print axioms L34ChosenRange.ofRangeArithmetic
#print axioms L34ChosenRange.two_le_chosenT
#print axioms L34ChosenRange.toRangeArithmetic
#print axioms l34RangeArithmetic_iff_chosenRange
#print axioms L34ChosenRange.toChebotarevT6RangeInput
#print axioms L34ChosenRange.rangeT6
#print axioms Wave48L34Inputs.rangeK_pos
#print axioms Wave48L34Inputs.rangeK_le_one
#print axioms Wave48L34Inputs.rangeC_ge_one
#print axioms Wave48L34Inputs.rangeT_eq
#print axioms Wave48L34Inputs.degree_pos
#print axioms Wave48L34Inputs.degree_le_discLog
#print axioms Wave48L34Inputs.discLog_ge_exp_one
#print axioms Wave48L34Inputs.toRangeArithmetic
#print axioms Wave48L34Inputs.toRange
#print axioms Wave48L34Inputs.T_ge_one
#print axioms Wave48L34Inputs.two_le_T
#print axioms Wave48L34Inputs.rangeT6
#print axioms Wave48L34Inputs.toWave39L34Inputs
#print axioms Wave48L34Inputs.toWave39L34Inputs_params
#print axioms Wave48L34Inputs.toWave39L34Inputs_loss_eq
#print axioms PaperResidualFor48.toPaperResidualFor46
#print axioms PaperResidualFor48.toPaperResidualFor46_l34
#print axioms PaperResidualFor48.toPaperResidualFor46_l34_params
#print axioms PaperResidualFor48.toPaperResidualFor46_loss_le
#print axioms PaperResidualFor48.toFullyDischargedInputs
#print axioms PaperResidualFor48.nonempty_fullyDischargedInputs
#print axioms PaperResidualFor48.l34_range_residual
#print axioms PaperResidualFor48.l34_range
#print axioms PaperResidualFor48.l34_cheb
#print axioms PaperResidualFor48.l34_factorization
#print axioms PaperResidualFor48.l34_loss_eq
#print axioms serialized_assembled_balancedEnvelopeInfimum_from_wave48Inputs
#print axioms wave48L34FieldNames_length
#print axioms wave48_L34_no_rangeArithmetic
#print axioms wave48_L34_no_parameter_fields
#print axioms wave48_L34_content
#print axioms wave48FieldNames_length
#print axioms wave48RemainingFieldNames_exact
#print axioms wave48RemainingFieldNames_length
#print axioms wave48RemainingFieldNames_eq_wave46_expand
#print axioms wave48_no_rangeArithmetic_residual
#print axioms wave48_range_residual_exact
#print axioms wave48_contains_wave46_except_rangeArithmetic
#print axioms wave48_removes_exactly
#print axioms wave48_range_facts_residual

end Cogentic.RandomizedL34RangeChosen
