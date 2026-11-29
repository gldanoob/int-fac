import Cogentic.RandomizedL27ClassNumberTree
import Cogentic.RandomizedPaperEndpointWave45

/-!
# Wave 46: the class-number tree discharge at the paper endpoint

`Cogentic.RandomizedL27ClassNumberTree` removes the maximal-order realization
`FundamentalOrderRealization classNumber weight L1` from the L27 class-number
side: the analytic class-number formula of the pinned `tree` package supplies
the concrete field `ℚ(√-D)`, its residue identification and the standard
invariants, leaving exactly the conductor-product bound and Siegel's lower
bound.  The resulting residual bundle `TreeResiduals` has two class-number
fields instead of three, and `Wave46L27DefinedInputs` is the Wave-45 defined
block with `residuals : TreeResiduals` in place of
`residuals : HurwitzDefinedResiduals`.

This file lifts that reduction to the paper endpoint.  `PaperResidualFor46`
is `PaperResidualFor45Defined` with

* `l27_finish : Wave46L27DefinedInputs l27_data` (so the class-number residual
  is `TreeResiduals`, carrying only `conductorProduct` and `siegelLower`), and
* the C5 loss adapter stated against
  `l27_finish.toWave45L27DefinedInputs.toWave44L27Inputs`, i.e. the *same*
  Wave-45 ledger: the endpoint loss is not weakened by the reduction.

The transport `PaperResidualFor46 → PaperResidualFor45Defined` only inserts the
proved maximal-order realization via
`Wave46L27DefinedInputs.toWave45L27DefinedInputs`; every other field, including
the whole L34 block and the loss adapter, is kept verbatim.  Composing with the
Wave-45 transports gives `FullyDischargedInputs`, and the endpoint theorem
`serialized_assembled_balancedEnvelopeInfimum_from_wave46Inputs` follows from
`serialized_assembled_balancedEnvelopeInfimum_from_wave45DefinedInputs` for
arbitrary `K` and epoch family `E`.

The residual list `wave46RemainingFieldNames` is the Wave-45 defined list with
`fundamentalOrderRealization` removed: 35 names, with no
`fundamentalOrderRealization` entry and exactly `conductorProduct` and
`siegelLower` on the class-number side.

No `sorry`, `admit`, `axiom`, `native_decide`, and no loss, probability, count,
class number or error is set to zero.
-/

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

noncomputable section

namespace Cogentic.RandomizedPaperEndpointWave46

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
open Cogentic.RandomizedL34Sides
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
open Cogentic.RandomizedPaperLeafStatements
open Cogentic.RandomizedPreprocessing
open Cogentic.RandomizedSerializedDriver
open Cogentic.RandomizedUniversalSchedule
open Cogentic.RandomizedWave17Audit

universe u v

/-! ## 1. The Wave-46 combined residual record -/

/-- **The Wave-46 combined residual record.**

It is `PaperResidualFor45Defined` with the L27 finish replaced by the Wave-46
defined block.  The class-number side is therefore `TreeResiduals`: the
conductor-product bound and Siegel's lower bound only, with the maximal-order
realization already proved.  The C5 loss adapter is stated against the same
Wave-45 ledger (`…toWave45L27DefinedInputs.toWave44L27Inputs`), so no loss slot
is changed by the reduction.  All other fields are copied verbatim. -/
structure PaperResidualFor46 (line : DirichletLZerosOnLine)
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
  /-- **The Wave-46 reduced L27 block**: the Wave-45 defined block with the
  class-number residual bundle `TreeResiduals`, which no longer contains a
  maximal-order realization. -/
  l27_finish : Wave46L27DefinedInputs l27_data
  /-- **L30 with the sharp count derived** from the Buchstab estimate and the
  odd-half parity fraction. -/
  l30 : Wave31L30Inputs
  /-- **L34 on the faithful Wave-39 block**: free cumulative `count`, the
  effective Chebotarev residual `cheb`, the Wave-35 `factorization`, the fixed
  critical line, and the Wave-38 `rangeArithmetic`. -/
  l34 : Wave39L34Inputs K ι N χ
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
  /-- Adapter: the concrete C5 loss is dominated by the *same* Wave-45 ledger,
  reached through `toWave45L27DefinedInputs`; the reduction introduces no loss. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave45Slots line l19 l20_2 l20_4 l21 l27_data
        l27_finish.toWave45L27DefinedInputs.toWave44L27Inputs l30 l34 p1).total n

namespace PaperResidualFor46

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **Transport to the Wave-45 defined record.**  The only structural step is
`Wave46L27DefinedInputs.toWave45L27DefinedInputs`, which inserts the proved
maximal-order realization; the L34 block and every other field are kept
verbatim, and the ledger is definitionally unchanged. -/
noncomputable def toPaperResidualFor45Defined
    (I : PaperResidualFor46 line K ι N χ E D) :
    PaperResidualFor45Defined line K ι N χ E D where
  l19 := I.l19
  l20_2 := I.l20_2
  l20_4 := I.l20_4
  l21 := I.l21
  l27_data := I.l27_data
  l27_finish := I.l27_finish.toWave45L27DefinedInputs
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
  loss_le := I.loss_le

/-- The L27 finish is the filled Wave-45 defined block. -/
theorem toPaperResidualFor45Defined_l27_finish
    (I : PaperResidualFor46 line K ι N χ E D) :
    I.toPaperResidualFor45Defined.l27_finish =
      I.l27_finish.toWave45L27DefinedInputs := rfl

/-- The L34 block is preserved verbatim. -/
theorem toPaperResidualFor45Defined_l34
    (I : PaperResidualFor46 line K ι N χ E D) :
    I.toPaperResidualFor45Defined.l34 = I.l34 := rfl

/-- **The C5 loss adapter is transported at the identical ledger.**  Both records
bound the concrete loss by `wave45Slots …` with the same numeric arguments, so
the class-number discharge adds no loss and removes no budget slot. -/
theorem toPaperResidualFor45Defined_loss_le
    (I : PaperResidualFor46 line K ι N χ E D) (n : ℕ) (hN : 3 ≤ n) :
    I.toPaperResidualFor45Defined.loss_le n hN = I.loss_le n hN := rfl

/-- **Transport to the Wave-45 record.**  Compose with the Wave-45 defined
transport; nothing but the L27 finish is reassembled. -/
noncomputable def toPaperResidualFor45
    (I : PaperResidualFor46 line K ι N χ E D) :
    PaperResidualFor45 line K ι N χ E D :=
  I.toPaperResidualFor45Defined.toPaperResidualFor45

/-- The Wave-45 L27 finish reached from the Wave-46 record. -/
theorem toPaperResidualFor45_l27_finish
    (I : PaperResidualFor46 line K ι N χ E D) :
    I.toPaperResidualFor45.l27_finish =
      I.l27_finish.toWave45L27DefinedInputs.toWave44L27Inputs := rfl

/-- The L34 block survives both transports verbatim. -/
theorem toPaperResidualFor45_l34
    (I : PaperResidualFor46 line K ι N χ E D) :
    I.toPaperResidualFor45.l34 = I.l34 := rfl

/-- **Transport to `FullyDischargedInputs`**, through the Wave-45 defined
record.  The L18.4 leaf is the constructed GRH certificate, the L27 leaf is the
Wave-41 Hasse-free leaf fed by the tree class-number discharge, and the L34
leaf is the genuine Wave-39 leaf. -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor46 line K ι N χ E D) : FullyDischargedInputs E D :=
  I.toPaperResidualFor45Defined.toFullyDischargedInputs

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor46 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

/-! ### The class-number residual is `TreeResiduals` -/

/-- **The L27 class-number residual bundle is `TreeResiduals`.** -/
def l27_residuals (I : PaperResidualFor46 line K ι N χ E D) : TreeResiduals :=
  I.l27_finish.residuals

/-- **The Wave-46 record carries `TreeResiduals`, not
`HurwitzDefinedResiduals`.**  The L27 residual bundle has exactly the two
class-number fields `conductor` and `siegel`. -/
theorem l27_residuals_conductor
    (I : PaperResidualFor46 line K ι N χ E D) :
    ConductorProductResidual treeClassNumber treeWeight treeL1 :=
  I.l27_finish.residuals.conductor

/-- **Siegel's lower bound is the second class-number residual.** -/
def l27_residuals_siegel
    (I : PaperResidualFor46 line K ι N χ E D) :
    SiegelLowerResidual treeL1 :=
  I.l27_finish.residuals.siegel

/-- **The maximal-order realization is discharged**, not assumed: the Wave-45
fill supplies it from `fundamentalOrderRealization_tree`. -/
theorem l27_fundamentalOrderRealization
    (I : PaperResidualFor46 line K ι N χ E D) :
    I.toPaperResidualFor45Defined.l27_finish.residuals.fundamentalOrderRealization =
      fundamentalOrderRealization_tree := rfl

/-- **The tree functions are the class-number data of the record.** -/
theorem l27_residuals_classNumber
    (I : PaperResidualFor46 line K ι N χ E D) :
    I.l27_finish.residuals.classNumber = treeClassNumber := rfl

/-- **The Hurwitz lower bound is retained** through the filled Wave-45 block. -/
theorem l27_hurwitzFormulaLower
    (I : PaperResidualFor46 line K ι N χ E D) :
    HurwitzClassNumberFormulaLower
      I.toPaperResidualFor45Defined.l27_finish.toWave44L27Inputs.hurwitz
      I.toPaperResidualFor45Defined.l27_finish.toWave44L27Inputs.L1
      classNumberFormulaConstant :=
  I.toPaperResidualFor45Defined.l27_finish.hurwitzFormulaLower

/-! ### L34: the faithful Wave-39 block, unchanged -/

/-- **The effective Chebotarev residual is the genuine `cheb` field.** -/
theorem l34_cheb (I : PaperResidualFor46 line K ι N χ E D) :
    ChebotarevResidualInput I.l34.C I.l34.cZ (cutoff I.l34.T) I.l34.degree
      I.l34.count I.l34.liX I.l34.liBeta0 :=
  I.l34.cheb

/-- **The Wave-35 explicit abelian factorization is retained.** -/
theorem l34_factorization (I : PaperResidualFor46 line K ι N χ E D) :
    DedekindZetaFactorsIntoDirichletOffPole K ι N χ :=
  I.l34.factorization

/-- **The Wave-38 `T⁶` range input is derived** from `rangeArithmetic`. -/
theorem l34_range (I : PaperResidualFor46 line K ι N χ E D) :
    ChebotarevT6RangeInput I.l34.K I.l34.T I.l34.degree I.l34.discLog :=
  I.l34.toRange

/-- The L34 loss is exactly the actual probe miss. -/
theorem l34_loss_eq (I : PaperResidualFor46 line K ι N χ E D) (n : ℕ) :
    (I.l34.ratedLeaf line).loss n = I.l34.actualMiss n :=
  I.l34.ratedLeaf_loss_eq line n

end PaperResidualFor46

/-! ## 2. The Wave-46 endpoint -/

/-- **The Wave-46 endpoint, `K`/`E`-generic.**

For the fixed critical line `line` there is a preprocessing length `k` and a
soundness proof such that, for *every* number field `K`, every index type with
levels and characters, every balanced-schedule epoch family `E`, and every
choice of `D` satisfying `PaperResidualFor46`, the kernel driver outputs a
permutation of `n.primeFactorsList` and its expected serialized bit cost is
eventually at most `exp ((balancedEnvelopeInfimum + ε) * scale n)`.

The record now uses the Wave-46 L27 block, whose class-number residual is the
two-field `TreeResiduals`; the transport inserts the proved maximal-order
realization and leaves the loss ledger unchanged. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave46Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor46 line K ι N χ (E s) D) →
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
    serialized_assembled_balancedEnvelopeInfimum_from_wave45DefinedInputs line
  refine ⟨k, sound, ?_⟩
  intro K instK instNF ι instF instDec N instN χ E hI
  exact hmain K ι N χ E fun s D hvalid => (hI s D hvalid).toPaperResidualFor45Defined

/-! ## 3. Residual accounting -/

/-- The field names of the Wave-46 L27 block, in declaration order.  The block
has the same sixteen geometric/kill/budget fields as the Wave-45 defined block:
only the *type* of `residuals` changes, from `HurwitzDefinedResiduals` to
`TreeResiduals`. -/
def wave46L27FieldNames : List String :=
  ["gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
   "residuals", "θ", "θ_pos", "kappa_le", "central_trace", "p_prime",
   "waterhouse_model", "orderCount_dominates_raw", "fiber", "p_ge_four", "budget"]

theorem wave46L27FieldNames_length : wave46L27FieldNames.length = 17 := rfl

/-- **The Wave-46 block is literally the Wave-45 defined block, field for
field.**  Only the residual bundle's type is reduced. -/
theorem wave46L27FieldNames_eq_wave45Defined :
    wave46L27FieldNames = wave45DefinedL27FieldNames := rfl

/-- **`fundamentalOrderRealization` is not a field of the L27 block.**  It was
never a top-level field of the Wave-45 defined block either; it lived inside
`residuals`, and the Wave-46 bundle `TreeResiduals` removes it. -/
theorem wave46L27_no_fundamentalOrderRealization :
    wave46L27FieldNames.all
        (fun s => decide (s ≠ "fundamentalOrderRealization")) = true := by
  decide

/-- The field names of `PaperResidualFor46`.  They are the Wave-45 defined
record's fields with `l27_finish` reinterpreted at the Wave-46 block. -/
def wave46FieldNames : List String :=
  ["l19", "l20_2", "l20_4", "l21", "l27_data", "l27_finish",
   "l30", "l34", "p1", "c1", "c2", "c3", "c4", "concrete", "concrete_eq",
   "c5Data", "loss_le"]

theorem wave46FieldNames_length : wave46FieldNames.length = 17 := rfl

/-- **The record itself has no `fundamentalOrderRealization` field.** -/
theorem wave46FieldNames_no_fundamentalOrderRealization :
    wave46FieldNames.all
        (fun s => decide (s ≠ "fundamentalOrderRealization")) = true := by
  decide

/-- **The exact residual list of the Wave-46 endpoint.**  It is the Wave-45
defined 36-name list with `fundamentalOrderRealization` removed. -/
def wave46RemainingFieldNames : List String :=
  wave45DefinedRemainingFieldNames.filter
    (fun s => decide (s ≠ "fundamentalOrderRealization"))

/-- **The exact residual list, written out.**  Thirty-five names; the only
class-number entries are `conductorProduct` and `siegelLower`. -/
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

/-- **The residual list is the Wave-45 defined list minus exactly
`fundamentalOrderRealization`.** -/
theorem wave46RemainingFieldNames_eq_wave45Defined_filter :
    wave46RemainingFieldNames =
      wave45DefinedRemainingFieldNames.filter
        (fun s => decide (s ≠ "fundamentalOrderRealization")) := rfl

/-- **`fundamentalOrderRealization` is gone from the residual list.** -/
theorem wave46_no_fundamentalOrderRealization :
    wave46RemainingFieldNames.contains "fundamentalOrderRealization" = false := by
  decide

/-- **The two remaining class-number residuals are exactly the conductor
product and Siegel's lower bound.** -/
theorem wave46_classNumber_residuals :
    wave46RemainingFieldNames.contains "conductorProduct" = true ∧
      wave46RemainingFieldNames.contains "siegelLower" = true :=
  ⟨by decide, by decide⟩

/-- The class-number residual names of the Wave-46 endpoint. -/
def wave46ClassNumberResidualNames : List String :=
  ["conductorProduct", "siegelLower"]

theorem wave46ClassNumberResidualNames_exact :
    wave46ClassNumberResidualNames = ["conductorProduct", "siegelLower"] := rfl

/-- **The exact class-number residual list is `TreeResiduals`' two fields.** -/
theorem wave46RemainingFieldNames_classNumber_exact :
    wave46RemainingFieldNames.filter
        (fun s => decide (s = "conductorProduct" ∨ s = "siegelLower")) =
      wave46ClassNumberResidualNames := by
  decide

/-- **Every Wave-45 defined residual other than `fundamentalOrderRealization`
survives.**  No other residual is silently dropped. -/
theorem wave46_contains_wave45Defined_except_fundamentalOrderRealization :
    (wave45DefinedRemainingFieldNames.filter
        (fun s => decide (s ≠ "fundamentalOrderRealization"))).all
      (fun s => wave46RemainingFieldNames.contains s) = true := by
  decide

/-- **The Wave-45 defined list still contains the maximal-order residual**,
while the Wave-46 list does not: the discharge removes exactly one entry. -/
theorem wave46_removes_exactly :
    wave45DefinedRemainingFieldNames.contains "fundamentalOrderRealization" = true ∧
      wave46RemainingFieldNames.contains "fundamentalOrderRealization" = false :=
  ⟨by decide, wave46_no_fundamentalOrderRealization⟩

/-! ## 4. Axiom audit -/

#print axioms PaperResidualFor46.toPaperResidualFor45Defined
#print axioms PaperResidualFor46.toPaperResidualFor45Defined_loss_le
#print axioms PaperResidualFor46.toPaperResidualFor45
#print axioms PaperResidualFor46.toFullyDischargedInputs
#print axioms PaperResidualFor46.nonempty_fullyDischargedInputs
#print axioms PaperResidualFor46.l27_residuals_conductor
#print axioms PaperResidualFor46.l27_residuals_siegel
#print axioms PaperResidualFor46.l27_fundamentalOrderRealization
#print axioms PaperResidualFor46.l27_hurwitzFormulaLower
#print axioms PaperResidualFor46.l34_cheb
#print axioms serialized_assembled_balancedEnvelopeInfimum_from_wave46Inputs
#print axioms wave46RemainingFieldNames_exact
#print axioms wave46RemainingFieldNames_length
#print axioms wave46_no_fundamentalOrderRealization
#print axioms wave46FieldNames_no_fundamentalOrderRealization
#print axioms wave46_classNumber_residuals

end Cogentic.RandomizedPaperEndpointWave46
