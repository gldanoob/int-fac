import Cogentic.RandomizedL34RangeChosen
import Cogentic.RandomizedL27ConductorTree

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# Wave 49: the chosen L34 range on the *honest* Wave-47 record

`Cogentic.RandomizedL34RangeChosen` removed the L34 `rangeArithmetic` residual
by *choosing* the paper parameters

```
K = 1,  C = 1,  T n = exp ((log (discLog n))²) = paperRangeT 1 discLog
```

and keeping only the three genuinely independent facts of the extension
`E = K(√γ)`:

* `degree_pos : ∀ n, 0 < degree n`,
* `degree_le_discLog : ∀ n, degree n ≤ discLog n`,
* `discLog_ge_exp_one : ∀ n, Real.exp 1 ≤ discLog n`.

That reduction was applied to the **Wave-46** record `PaperResidualFor46`,
i.e. to the L27 block `Wave46L27DefinedInputs` whose class-number residual is
`TreeResiduals`.  But the Wave-47 file
`Cogentic.RandomizedL27ConductorTree` proves that this bundle is *empty*: the
`tree` package's class number is the maximal-order one, invariant under
`D ↦ D f²`, so `treeConductorProductResidual_false` and `not_treeResiduals`
hold.  The Wave-46 record is therefore vacuous, and reducing its L34 block,
while formally correct, says nothing.

The honest record is the Wave-47 one, `PaperResidualFor47`, whose L27 block
`Wave47L27DefinedInputs` carries the corrected `OrderTreeResiduals` with the
genuine order-conductor Euler-product residual
(`l27_residuals_conductor`).  This file applies the chosen-range reduction
there:

* the L34 field is the Wave-48 block `Wave48L34Inputs`, i.e. `K = 1`, `C = 1`,
  `T = chosenT discLog` are definitional and the range arithmetic is exactly
  `rangeData : L34ChosenRange degree discLog`;
* `l34_rangeArithmetic` reconstructs the full seven-field bundle through
  `l34RangeArithmetic_iff_chosenRange`, and `l34_range` derives the packaged
  `T⁶` input `ChebotarevT6RangeInput 1 (chosenT discLog) degree discLog`
  from it, with no new field;
* `PaperResidualFor49` is `PaperResidualFor47` with only that L34 block
  replaced.  Its loss adapter is stated against the identical Wave-45 ledger,
  reached through `l34.toWave39L34Inputs`, so no loss slot is weakened;
* `PaperResidualFor49.toPaperResidualFor47` changes nothing but the L34 block,
  and `serialized_assembled_balancedEnvelopeInfimum_from_wave49Inputs` follows
  from the Wave-47 endpoint.

The residual list `wave49RemainingFieldNames` is the Wave-47 list with the
single `rangeArithmetic` entry replaced by exactly the three explicit facts
above; it is identical, name for name, to the Wave-48 paper list, so the
accounting of the L34 reduction is unchanged, while the L27 side is now the
non-vacuous order-conductor block.

No `sorry`, `admit`, `axiom`, `native_decide`, and no loss, probability, count,
class number or error is set to zero.
-/

noncomputable section

namespace Cogentic.RandomizedPaperEndpointWave49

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
open Cogentic.RandomizedPaperLeafStatements
open Cogentic.RandomizedPreprocessing
open Cogentic.RandomizedSerializedDriver
open Cogentic.RandomizedUniversalSchedule
open Cogentic.RandomizedWave17Audit

universe u v

/-! ## 1. The chosen-range L34 block, on the honest record -/

/-- **The Wave-49 combined residual record.**

It is `PaperResidualFor47` — the honest record, whose L27 block carries the
order-conductor residual bundle `OrderTreeResiduals` — with its L34 field
replaced by the chosen-range block `Wave48L34Inputs`.  Concretely the L34
parameters are fixed definitionally at

```
K = 1,  C = 1,  T n = exp ((log (discLog n))²) = chosenT discLog n,
```

and the only range arithmetic kept is

```
rangeData : L34ChosenRange degree discLog,
```

i.e. exactly `degree_pos`, `degree_le_discLog`, `discLog_ge_exp_one`.  Every
analytic L34 field is stated at the chosen `T` and `C`.  The C5 loss adapter
is stated against the *same* Wave-45 ledger, reached through
`l34.toWave39L34Inputs`, so the choice introduces no ledger change. -/
structure PaperResidualFor49 (line : DirichletLZerosOnLine)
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
  /-- **The Wave-47 corrected L27 block**, with the honest order-conductor
  residual bundle.  Unchanged from `PaperResidualFor47`. -/
  l27_finish : Wave47L27DefinedInputs l27_data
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
  reached through the transported L34 block. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave45Slots line l19 l20_2 l20_4 l21 l27_data
        l27_finish.toWave45L27DefinedInputs.toWave44L27Inputs l30
        l34.toWave39L34Inputs p1).total n

namespace PaperResidualFor49

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **Transport to the Wave-47 record.**  Only the L34 block is replaced, by
`Wave48L34Inputs.toWave39L34Inputs`; the L27 finish, the ledger and the loss
adapter are definitionally unchanged. -/
noncomputable def toPaperResidualFor47
    (I : PaperResidualFor49 line K ι N χ E D) :
    PaperResidualFor47 line K ι N χ E D where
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
theorem toPaperResidualFor47_l34
    (I : PaperResidualFor49 line K ι N χ E D) :
    I.toPaperResidualFor47.l34 = I.l34.toWave39L34Inputs := rfl

/-- **The honest Wave-47 L27 block survives verbatim.** -/
theorem toPaperResidualFor47_l27_finish
    (I : PaperResidualFor49 line K ι N χ E D) :
    I.toPaperResidualFor47.l27_finish = I.l27_finish := rfl

/-- **The loss adapter is unchanged by the parameter choice.**  Both records
bound the concrete loss by `wave45Slots …` with the same numeric arguments. -/
theorem toPaperResidualFor47_loss_le
    (I : PaperResidualFor49 line K ι N χ E D) (n : ℕ) (hN : 3 ≤ n) :
    I.toPaperResidualFor47.loss_le n hN = I.loss_le n hN := rfl

/-- **The chosen parameters survive the transport.** -/
theorem toPaperResidualFor47_l34_params
    (I : PaperResidualFor49 line K ι N χ E D) :
    I.toPaperResidualFor47.l34.K = 1 ∧
      I.toPaperResidualFor47.l34.C = 1 ∧
      I.toPaperResidualFor47.l34.T = paperRangeT 1 I.l34.discLog :=
  I.l34.toWave39L34Inputs_params

/-- **Transport to `FullyDischargedInputs`**, through the Wave-47 record. -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor49 line K ι N χ E D) : FullyDischargedInputs E D :=
  I.toPaperResidualFor47.toFullyDischargedInputs

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor49 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

/-! ### The L34 range input is derived, not assumed -/

/-- **The full `L34RangeExponentArithmetic` at the chosen parameters**,
reconstructed from the three residual facts through
`l34RangeArithmetic_iff_chosenRange`.  Four of its seven fields (`K = 1 > 0`,
`K = 1 ≤ 1`, `C = 1 ≥ 1`, `T = paperRangeT 1 discLog`) are definitional. -/
theorem l34_rangeArithmetic
    (I : PaperResidualFor49 line K ι N χ E D) :
    L34RangeExponentArithmetic 1 1 (chosenT I.l34.discLog)
      I.l34.degree I.l34.discLog :=
  l34RangeArithmetic_iff_chosenRange.mpr I.l34.rangeData

/-- **The packaged `T⁶` range input**, derived from
`l34_rangeArithmetic`.  It has no residual entry of its own. -/
theorem l34_range (I : PaperResidualFor49 line K ι N χ E D) :
    ChebotarevT6RangeInput 1 (chosenT I.l34.discLog)
      I.l34.degree I.l34.discLog :=
  I.l34_rangeArithmetic.toChebotarevT6RangeInput

/-- The pointwise `T⁶` range budget, at the chosen parameters. -/
theorem l34_rangeT6 (I : PaperResidualFor49 line K ι N χ E D) (n : ℕ) :
    I.l34.degree n * (I.l34.discLog n) ^ 2 ≤
      Real.log 2 * (chosenT I.l34.discLog n) ^ 6 :=
  I.l34.rangeT6 n

/-- **The reduced L34 range residual is exactly the three explicit facts**,
with the chosen `K`, `C`, `T` written out. -/
theorem l34_range_residual
    (I : PaperResidualFor49 line K ι N χ E D) :
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧
      I.l34.rangeT = paperRangeT 1 I.l34.discLog ∧
      (∀ n, 0 < I.l34.degree n) ∧
      (∀ n, I.l34.degree n ≤ I.l34.discLog n) ∧
      (∀ n, Real.exp 1 ≤ I.l34.discLog n) :=
  ⟨chosenK_pos, chosenK_le_one, chosenC_ge_one, I.l34.rangeT_eq,
    I.l34.degree_pos, I.l34.degree_le_discLog, I.l34.discLog_ge_exp_one⟩

/-- **`T ≥ 1` is derived**, not a field. -/
theorem l34_T_ge_one (I : PaperResidualFor49 line K ι N χ E D) (n : ℕ) :
    1 ≤ chosenT I.l34.discLog n :=
  I.l34.T_ge_one n

/-- **`T ≥ 2`**, from the size condition `discLog_ge_exp_one`. -/
theorem l34_two_le_T (I : PaperResidualFor49 line K ι N χ E D) (n : ℕ) :
    2 ≤ chosenT I.l34.discLog n :=
  I.l34.two_le_T n

/-- **The effective Chebotarev residual `cheb` is retained**, at `C = 1` and
the chosen `T`. -/
theorem l34_cheb (I : PaperResidualFor49 line K ι N χ E D) :
    ChebotarevResidualInput 1 I.l34.cZ (cutoff (chosenT I.l34.discLog))
      I.l34.degree I.l34.count I.l34.liX I.l34.liBeta0 :=
  I.l34.cheb

/-- **The Wave-35 explicit abelian factorization is retained.** -/
theorem l34_factorization (I : PaperResidualFor49 line K ι N χ E D) :
    DedekindZetaFactorsIntoDirichletOffPole K ι N χ :=
  I.l34.factorization

/-- The L34 loss is exactly the actual probe miss: the choice of parameters
does not touch the loss. -/
theorem l34_loss_eq (I : PaperResidualFor49 line K ι N χ E D) (n : ℕ) :
    (I.l34.toWave39L34Inputs.ratedLeaf line).loss n = I.l34.actualMiss n :=
  I.l34.toWave39L34Inputs_loss_eq line n

/-! ### The honest L27 side is untouched -/

/-- **The class-number residual is the corrected `OrderTreeResiduals`.** -/
def l27_residuals (I : PaperResidualFor49 line K ι N χ E D) :
    OrderTreeResiduals :=
  I.l27_finish.residuals

/-- **The conductor residual is still the genuine order-conductor
statement**, transported unchanged from the Wave-47 block. -/
theorem l27_residuals_conductor
    (I : PaperResidualFor49 line K ι N χ E D) :
    ConductorProductResidual I.l27_finish.residuals.classNumber
      I.l27_finish.residuals.weight I.l27_finish.residuals.L1 :=
  I.l27_finish.residuals.conductor

/-- Siegel's lower bound, unchanged. -/
def l27_residuals_siegel (I : PaperResidualFor49 line K ι N χ E D) :
    SiegelLowerResidual I.l27_finish.residuals.L1 :=
  I.l27_finish.residuals.siegel

end PaperResidualFor49

/-! ## 2. The Wave-49 endpoint -/

/-- **The schedule-indexed form of the Wave-49 record.** -/
abbrev PaperResidualFor49Schedule (line : DirichletLZerosOnLine)
    (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i))
    (E : ∀ _s n, 3 ≤ n → HardEpochData n) (D : ℝ)
    (s : BalancedRationalSchedule) :=
  PaperResidualFor49 line K ι N χ (E s) D

/-- **Wave-49 paper endpoint.**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`,
every explicit abelian factorization, and every balanced-schedule epoch family
`E` carrying a `PaperResidualFor49 line K ι N χ (E s) D` record, the kernel
driver outputs a permutation of `n.primeFactorsList` with expected serialized
bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

The L27 side is the honest Wave-47 order-conductor block; the L34 side chooses
`K = 1`, `C = 1`, `T = exp ((log |Δ|)²)` definitionally and keeps only the
three genuinely independent range facts. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave49Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor49 line K ι N χ (E s) D) →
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
    serialized_assembled_balancedEnvelopeInfimum_from_wave47Inputs line
  refine ⟨k, sound, ?_⟩
  intro K instK instNF ι instF instDec N instN χ E hI
  exact hmain K ι N χ E fun s D hvalid => (hI s D hvalid).toPaperResidualFor47

/-! ## 3. Residual accounting -/

/-- The residual list of `PaperResidualFor49`: the Wave-47 list with the single
`rangeArithmetic` entry replaced by the three explicit range facts. -/
def wave49RemainingFieldNames : List String :=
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
theorem wave49RemainingFieldNames_exact :
    wave49RemainingFieldNames =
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

theorem wave49RemainingFieldNames_length : wave49RemainingFieldNames.length = 37 :=
  rfl

/-- **The Wave-49 list is the honest Wave-47 list with `rangeArithmetic`
expanded to the three explicit range facts.**  Nothing else moves. -/
theorem wave49RemainingFieldNames_eq_wave47_expand :
    wave49RemainingFieldNames =
      Cogentic.RandomizedL27ConductorTree.wave47RemainingFieldNames.flatMap
        (fun s => if s = "rangeArithmetic" then
          ["degree_pos", "degree_le_discLog", "discLog_ge_exp_one"] else [s]) := by
  rw [Cogentic.RandomizedL27ConductorTree.wave47RemainingFieldNames_exact]
  decide

/-- **`rangeArithmetic` is gone from the Wave-49 residual list.** -/
theorem wave49_no_rangeArithmetic_residual :
    wave49RemainingFieldNames.contains "rangeArithmetic" = false := by
  decide

/-- **The removed bundle is replaced by exactly the three explicit facts.** -/
theorem wave49_range_residual_exact :
    wave49RemainingFieldNames.filter
        (fun s => decide (s = "degree_pos" ∨ s = "degree_le_discLog" ∨
          s = "discLog_ge_exp_one")) =
      ["degree_pos", "degree_le_discLog", "discLog_ge_exp_one"] := by
  decide

/-- **Every Wave-47 residual other than `rangeArithmetic` survives.** -/
theorem wave49_contains_wave47_except_rangeArithmetic :
    (Cogentic.RandomizedL27ConductorTree.wave47RemainingFieldNames.filter
        (fun s => decide (s ≠ "rangeArithmetic"))).all
      (fun s => wave49RemainingFieldNames.contains s) = true := by
  rw [Cogentic.RandomizedL27ConductorTree.wave47RemainingFieldNames_exact]
  decide

/-- **The Wave-47 list still contains `rangeArithmetic`**, while the Wave-49
list does not: the choice removes exactly that entry. -/
theorem wave49_removes_exactly :
    Cogentic.RandomizedL27ConductorTree.wave47RemainingFieldNames.contains
        "rangeArithmetic" = true ∧
      wave49RemainingFieldNames.contains "rangeArithmetic" = false :=
  ⟨by decide, wave49_no_rangeArithmetic_residual⟩

/-- The three range facts are all present in the residual list. -/
theorem wave49_range_facts_residual :
    wave49RemainingFieldNames.contains "degree_pos" = true ∧
      wave49RemainingFieldNames.contains "degree_le_discLog" = true ∧
      wave49RemainingFieldNames.contains "discLog_ge_exp_one" = true :=
  ⟨by decide, by decide, by decide⟩

/-- **The honest L27 side is unchanged by the L34 reduction**: the two
class-number residuals are still `conductorProduct` and `siegelLower`, and the
`hasseSupport` field of the Wave-47 parent is still there. -/
theorem wave49_honest_l27_residuals :
    wave49RemainingFieldNames.contains "conductorProduct" = true ∧
      wave49RemainingFieldNames.contains "siegelLower" = true ∧
      wave49RemainingFieldNames.contains "hasseSupport" = true :=
  ⟨by decide, by decide, by decide⟩

/-- **The Wave-49 L34 accounting is name-for-name the Wave-48 one.**  Only the
L27 side differs: Wave-49 carries the non-vacuous `OrderTreeResiduals`, whereas
the Wave-46/Wave-48 `TreeResiduals` is empty. -/
theorem wave49RemainingFieldNames_eq_wave48 :
    wave49RemainingFieldNames =
      Cogentic.RandomizedL34RangeChosen.wave48RemainingFieldNames := by
  decide

/-- The `T⁶` range input no longer needs its own residual entry: it is derived
from the three facts through `l34RangeArithmetic_iff_chosenRange`. -/
theorem wave49_range_derived {line : DirichletLZerosOnLine}
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}
    (I : PaperResidualFor49 line K ι N χ E D) :
    ChebotarevT6RangeInput 1 (chosenT I.l34.discLog) I.l34.degree I.l34.discLog :=
  I.l34_range

/-! ## Axiom audit -/

#print axioms PaperResidualFor49.toPaperResidualFor47
#print axioms PaperResidualFor49.toPaperResidualFor47_l34
#print axioms PaperResidualFor49.toPaperResidualFor47_l27_finish
#print axioms PaperResidualFor49.toPaperResidualFor47_loss_le
#print axioms PaperResidualFor49.toPaperResidualFor47_l34_params
#print axioms PaperResidualFor49.toFullyDischargedInputs
#print axioms PaperResidualFor49.nonempty_fullyDischargedInputs
#print axioms PaperResidualFor49.l34_rangeArithmetic
#print axioms PaperResidualFor49.l34_range
#print axioms PaperResidualFor49.l34_rangeT6
#print axioms PaperResidualFor49.l34_range_residual
#print axioms PaperResidualFor49.l34_T_ge_one
#print axioms PaperResidualFor49.l34_two_le_T
#print axioms PaperResidualFor49.l34_cheb
#print axioms PaperResidualFor49.l34_factorization
#print axioms PaperResidualFor49.l34_loss_eq
#print axioms PaperResidualFor49.l27_residuals_conductor
#print axioms serialized_assembled_balancedEnvelopeInfimum_from_wave49Inputs
#print axioms wave49RemainingFieldNames_exact
#print axioms wave49RemainingFieldNames_length
#print axioms wave49RemainingFieldNames_eq_wave47_expand
#print axioms wave49_no_rangeArithmetic_residual
#print axioms wave49_range_residual_exact
#print axioms wave49_contains_wave47_except_rangeArithmetic
#print axioms wave49_removes_exactly
#print axioms wave49_range_facts_residual
#print axioms wave49_honest_l27_residuals
#print axioms wave49RemainingFieldNames_eq_wave48
#print axioms wave49_range_derived

end Cogentic.RandomizedPaperEndpointWave49
