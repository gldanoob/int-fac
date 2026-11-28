import Cogentic.RandomizedPaperEndpointWave44
import Cogentic.RandomizedPaperEndpointWave41

/-!
# Wave 45: the Wave-44 L27 reduction with the faithful Wave-41 L34 block

Waves 42–44 replaced the L34 leaf by `Wave39L34CanonicalInputs`, which pins
`count = mainOf liX liBeta0` and derives `cheb` from the range arithmetic and the
single positivity field `cZ_pos`.  At that canonical count the Chebotarev
residual is vacuous: the residual inequality is `0 ≤ error`, carrying no counting
content (see `Cogentic.RandomizedL34ChebReduction`).  That weakens the statement
instead of proving the paper's effective Chebotarev input.

This file keeps the two genuine reductions in one record:

* **L27.1** is the Wave-44 block `Wave44L27Inputs` over the Hasse-free parent
  `L27_1SupportInputs`: the singular fraction `gcdFailCount`, the no-factor
  counts `noFac`, `noFac_eq`, `bad_le_noFac`, the log-free full-kill mass
  `fullKill`, the cutoff, the fifteen Hurwitz/Waterhouse assembly components and
  the explicit budget.  The stage-one scalar is the explicit factorial `⌊w n⌋!`
  and its cover is a theorem; the Deuring/Lenstra counts, both budget fields and
  the `RatedLeaf` are derived.  The elliptic residual is `hasseSupport`.
* **L34** is the faithful Wave-41 block: the genuine `Wave39L34Inputs` with a
  free cumulative count `count` and the effective Chebotarev residual `cheb`.
  It carries the Wave-35 explicit abelian `factorization`, the Wave-37 fixed
  critical line `β₀ = 1/2` with both half-line inequalities as theorems, and the
  Wave-38 raw `rangeArithmetic` deriving the `T⁶` range input.  There is no
  canonical `count` and no `cZ_pos` replacement: `cheb` is the real residual.
* **L30** is the Wave-31 block with the sharp count derived from the Buchstab
  large-prime estimate and the odd-half parity fraction.
* **L21.2** is the Wave-27 block with the Riemann hypothesis and the central
  short-interval smooth count.
* **L18.4** is not a record field: the GRH certificate `paperCertificate line`
  is constructed from the critical-line input `line`.

`PaperResidualFor45` is therefore the Wave-44 record with its canonical-count
L34 leaf replaced by the genuine Wave-39 one.  It transports directly to the
faithful `PaperResidualFor41` by filling the L27 finish with
`Wave44L27Inputs.toWave41L27Inputs` and keeping the L34 block verbatim, and hence
to `FullyDischargedInputs`.  The endpoint
`serialized_assembled_balancedEnvelopeInfimum_from_wave45Inputs` follows from the
Wave-41 endpoint.

The residual list `wave45RemainingFieldNames` is the Wave-44 list with `cZ_pos`
replaced by `cheb`.  In particular it contains `cheb` and does not contain
`cZ_pos`, and neither the L34 block nor the record uses the canonical-count
trick.

No `sorry`, `admit`, `axiom`, `native_decide`, and no loss, probability, count,
class number or error is set to zero.
-/

set_option linter.unusedVariables false

noncomputable section

namespace Cogentic.RandomizedPaperEndpointWave45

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
open Cogentic.RandomizedPaperLeafStatements
open Cogentic.RandomizedPreprocessing
open Cogentic.RandomizedSerializedDriver
open Cogentic.RandomizedUniversalSchedule
open Cogentic.RandomizedWave17Audit

universe u v

/-! ## 1. The faithful L34 field list -/

/-- The L34 block of Wave 45 is the genuine Wave-39 block, field for field: the
free cumulative `count`, the effective residual `cheb`, the Wave-35
`factorization`, the fixed critical line (no `beta0` field), and the Wave-38
`rangeArithmetic`.  In particular there is no canonical `cZ_pos` field. -/
def wave45L34FieldNames : List String := wave39L34FieldNames

/-- The Wave-45 L34 field list is literally the Wave-39 one. -/
theorem wave45L34FieldNames_eq_wave39 : wave45L34FieldNames = wave39L34FieldNames := rfl

/-- **The free cumulative count is a genuine L34 field.** -/
theorem wave45_L34_count_field :
    wave45L34FieldNames.contains "count" = true := by
  decide

/-- **The effective Chebotarev residual `cheb` is a genuine L34 field.** -/
theorem wave45_L34_cheb_field :
    wave45L34FieldNames.contains "cheb" = true := by
  decide

/-- **No canonical-count positivity constant is an L34 field.** -/
theorem wave45_L34_no_cZ_pos :
    wave45L34FieldNames.all (fun s => decide (s ≠ "cZ_pos")) = true := by
  decide

/-- The Wave-35 factorization, the Wave-37 fixed critical line and the Wave-38
range arithmetic are all retained. -/
theorem wave45_L34_wave35_37_38 :
    wave45L34FieldNames.contains "factorization" = true ∧
      wave45L34FieldNames.contains "rangeArithmetic" = true ∧
      wave45L34FieldNames.all (fun s => decide (s ≠ "beta0")) = true ∧
      wave45L34FieldNames.all (fun s => decide (s ≠ "half_le_beta0")) = true ∧
      wave45L34FieldNames.all (fun s => decide (s ≠ "beta0_le_half")) = true :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-! ## 2. The Wave-45 ledger -/

/-- **The Wave-45 ledger.**  It is the faithful Wave-41 ledger at the Wave-44
L27 block and the genuine Wave-39 L34 block. -/
noncomputable def wave45Slots {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_finish : Wave44L27Inputs l27_data)
    (l30 : Wave31L30Inputs) (l34 : Wave39L34Inputs K ι N χ)
    (p1 : SubexpPrepassInput) : C5LossSlots :=
  wave41Slots line l19 l20_2 l20_4 l21 l27_data
    l27_finish.toWave41L27Inputs l30 l34 p1

/-- The Wave-45 ledger is definitionally the Wave-41 ledger at the reassembled
L27 block; the L34 block is the genuine Wave-39 one. -/
theorem wave45Slots_eq_wave41Slots {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_finish : Wave44L27Inputs l27_data)
    (l30 : Wave31L30Inputs) (l34 : Wave39L34Inputs K ι N χ)
    (p1 : SubexpPrepassInput) :
    wave45Slots line l19 l20_2 l20_4 l21 l27_data l27_finish l30 l34 p1 =
      wave41Slots line l19 l20_2 l20_4 l21 l27_data
        l27_finish.toWave41L27Inputs l30 l34 p1 := rfl

/-! ## 3. The Wave-45 combined residual record -/

/-- **The Wave-45 combined residual record.**

It is the Wave-44 record with the canonical-count L34 leaf replaced by the
genuine Wave-39 L34 block.  The L27 data and finish are the Wave-44 reduced
block (Hasse-free, factorial stage-one scalar, log-free full kill); all other
fields, including the literal C5 loss adapter, are copied verbatim. -/
structure PaperResidualFor45 (line : DirichletLZerosOnLine)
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
  /-- Adapter: the concrete C5 loss is dominated by the Wave-45 ledger. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave45Slots line l19 l20_2 l20_4 l21 l27_data l27_finish
        l30 l34 p1).total n

namespace PaperResidualFor45

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **`PaperResidualFor45 → PaperResidualFor41`**, the faithful record.  The L27
finish is reassembled with `Wave44L27Inputs.toWave41L27Inputs`; the L34 block is
kept verbatim, so its genuine `cheb` is never replaced by a canonical count. -/
noncomputable def toPaperResidualFor41
    (I : PaperResidualFor45 line K ι N χ E D) :
    PaperResidualFor41 line K ι N χ E D where
  l19 := I.l19
  l20_2 := I.l20_2
  l20_4 := I.l20_4
  l21 := I.l21
  l27_data := I.l27_data
  l27_finish := I.l27_finish.toWave41L27Inputs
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
    simpa only [wave45Slots] using I.loss_le n hN

/-- **The L34 block is preserved verbatim** by the transport: no canonical-count
replacement occurs. -/
theorem toPaperResidualFor41_l34
    (I : PaperResidualFor45 line K ι N χ E D) :
    I.toPaperResidualFor41.l34 = I.l34 := rfl

/-- **The L27 finish is the faithful Wave-41 reassembly** of the Wave-44 reduced
block. -/
theorem toPaperResidualFor41_l27_finish
    (I : PaperResidualFor45 line K ι N χ E D) :
    I.toPaperResidualFor41.l27_finish = I.l27_finish.toWave41L27Inputs := rfl

/-- **`PaperResidualFor45 → FullyDischargedInputs`**, through the faithful
Wave-41 record.  The L18.4 leaf is the constructed GRH certificate, the L27 leaf
is the Hasse-free Wave-41 leaf, and the L34 leaf is the genuine Wave-39 leaf. -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor45 line K ι N χ E D) : FullyDischargedInputs E D :=
  I.toPaperResidualFor41.toFullyDischargedInputs

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor45 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

/-! ### L27: the Wave-44 reduced block, unchanged -/

/-- The L27 loss of the Wave-45 record is exactly the actual ECM loss. -/
theorem l27_loss (I : PaperResidualFor45 line K ι N χ E D) (n : ℕ) :
    I.l27_finish.toWave41L27Inputs.toRatedLeaf.loss n = I.l27_data.loss n := rfl

/-- **The stage-one scalar is the explicit factorial**, not a residual field. -/
theorem l27_scalarM (I : PaperResidualFor45 line K ι N χ E D) :
    I.l27_finish.toWave43L27Inputs.scalarM = factorialScalar I.l27_data := rfl

/-- **The scalar cover is derived**, not a residual field. -/
theorem l27_scalarCover (I : PaperResidualFor45 line K ι N χ E D) :
    ∀ n j, I.l27_data.smooth n j = true →
      j ∣ factorialScalar I.l27_data n :=
  I.l27_finish.scalarCover

/-- **The singular-curve probability is `1/p`**, derived from the fraction. -/
theorem l27_gcdFail_eq (I : PaperResidualFor45 line K ι N χ E D) :
    ∀ n, I.l27_data.gcdFail n = 1 / (I.l27_data.p n : ℝ) :=
  I.l27_finish.gcdFail_eq

/-- **The no-factor structure is derived from the count entries.** -/
def l27_noFactorData (I : PaperResidualFor45 line K ι N χ E D) :
    PaperNoFactorCurveCount I.l27_data.p
      (fun n => 1 - I.l27_data.success n) :=
  I.l27_finish.noFactorData

/-- **The log-free full-kill mass is the L27 residual.** -/
theorem l27_fullKill (I : PaperResidualFor45 line K ι N χ E D) :
    FullKillSupportMass I.l27_data :=
  I.l27_finish.fullKill

/-- **The stage-one cutoff is a genuine arithmetic input.** -/
theorem l27_cutoff (I : PaperResidualFor45 line K ι N χ E D) :
    StageOneCutoffExpOne I.l27_data.y :=
  I.l27_finish.cutoff

/-- The Deuring/Lenstra counts are derived. -/
theorem l27_deuring (I : PaperResidualFor45 line K ι N χ E D) :
    I.l27_data.DeuringLenstraCounts :=
  I.l27_finish.toWave41L27Inputs.deuringLenstraCounts

/-- The curve budget is derived. -/
theorem l27_curveBudget (I : PaperResidualFor45 line K ι N χ E D) :
    CurveBudget I.l27_data.p I.l27_data.y I.l27_data.psi I.l27_data.curves
      I.l27_data.κ I.l27_data.η :=
  I.l27_finish.toWave41L27Inputs.curveBudget

/-- The `log₂` multiplier is derived. -/
theorem l27_logFactorSubexp (I : PaperResidualFor45 line K ι N χ E D) :
    LogFactorSubexp I.l27_data.cofactor :=
  I.l27_finish.toWave41L27Inputs.logFactorSubexp

/-- The stage-one success law is derived from the reduced kill data. -/
theorem l27_stageOne (I : PaperResidualFor45 line K ι N χ E D) :
    StageOneSuccess
      (smoothFraction I.l27_data.smooth I.l27_data.orderCount
        I.l27_data.orderTop)
      I.l27_data.y I.l27_data.success :=
  I.l27_finish.stageOneSuccess

/-- **Support, not Hasse, is the L27 elliptic residual of the record.** -/
theorem l27_hasseSupport (I : PaperResidualFor45 line K ι N χ E D) :
    HasseSupport I.l27_data.orderCount I.l27_data.orderTop :=
  I.l27_data.hasseSupport

/-- The two final L27.1 loss caps of the record. -/
theorem l27_reduction (I : PaperResidualFor45 line K ι N χ E D) :
    I.l27_data.DeuringLenstraCounts ∧
      (∀ᶠ n : ℕ in atTop,
        I.l27_data.loss n ≤ Real.exp (-(2 : ℝ) * scale n)) ∧
      (∀ᶠ n : ℕ in atTop,
        I.l27_data.loss n ≤
          Real.exp (-((I.l27_data.cRate / 2) * I.l27_data.rate n))) :=
  I.l27_finish.toWave41L27Inputs.reduction

/-! ### L34: the faithful Wave-39 block, `cheb` retained -/

/-- **The effective Chebotarev residual is the genuine `cheb` field**, not the
canonical `0 ≤ error` residual. -/
theorem l34_cheb (I : PaperResidualFor45 line K ι N χ E D) :
    ChebotarevResidualInput I.l34.C I.l34.cZ (cutoff I.l34.T) I.l34.degree
      I.l34.count I.l34.liX I.l34.liBeta0 :=
  I.l34.cheb

/-- **The Wave-35 explicit abelian factorization is retained.** -/
theorem l34_factorization (I : PaperResidualFor45 line K ι N χ E D) :
    DedekindZetaFactorsIntoDirichletOffPole K ι N χ :=
  I.l34.factorization

/-- **The Wave-37 critical line is fixed**: both half-line inequalities are
theorems of the genuine Wave-39 block. -/
theorem l34_beta0_half (I : PaperResidualFor45 line K ι N χ E D) (n : ℕ) :
    I.l34.beta0 n = 1 / 2 :=
  I.l34.beta0_eq_half n

/-- **The Wave-38 `T⁶` range input is derived** from `rangeArithmetic`. -/
theorem l34_range (I : PaperResidualFor45 line K ι N χ E D) :
    ChebotarevT6RangeInput I.l34.K I.l34.T I.l34.degree I.l34.discLog :=
  I.l34.toRange

/-- The zero-free strip packet is derived from the critical line and the
factorization. -/
theorem l34_zeroStrip (I : PaperResidualFor45 line K ι N χ E D) :
    DedekindZetaStripInput K I.l34.beta0 I.l34.cz I.l34.discLog :=
  I.l34.toZeroStrip line

/-- Stark's exceptional-zero input is derived. -/
theorem l34_stark (I : PaperResidualFor45 line K ι N χ E D) :
    StarkExceptionalZeroInput I.l34.beta0 I.l34.F I.l34.discLog :=
  I.l34.toStark

/-- The L34 loss is exactly the actual probe miss. -/
theorem l34_loss_eq (I : PaperResidualFor45 line K ι N χ E D) (n : ℕ) :
    (I.l34.ratedLeaf line).loss n = I.l34.actualMiss n :=
  I.l34.ratedLeaf_loss_eq line n

/-- The L34 loss is nonnegative. -/
theorem l34_loss_nonneg (I : PaperResidualFor45 line K ι N χ E D) (n : ℕ) :
    0 ≤ (I.l34.ratedLeaf line).loss n :=
  I.l34.ratedLeaf_loss_nonneg line n

/-- The L34 loss is genuinely positive whenever the probe stage fails with
positive probability. -/
theorem l34_loss_pos (I : PaperResidualFor45 line K ι N χ E D) {n : ℕ}
    (h : 0 < I.l34.actualMiss n) :
    0 < (I.l34.ratedLeaf line).loss n :=
  I.l34.ratedLeaf_loss_pos line h

/-- **The complete remaining L34 analytic input**: the factorization, the
zero-free strip, the effective Chebotarev residual `cheb`, and the derived `T⁶`
range.  There is no canonical `count` and no `cZ_pos`. -/
theorem l34_remaining (I : PaperResidualFor45 line K ι N χ E D) :
    DedekindZetaFactorsIntoDirichletOffPole K ι N χ ∧
      DedekindZetaStripInput K I.l34.beta0 I.l34.cz I.l34.discLog ∧
      0 < I.l34.cz ∧
      ChebotarevResidualInput I.l34.C I.l34.cZ (cutoff I.l34.T) I.l34.degree
        I.l34.count I.l34.liX I.l34.liBeta0 ∧
      ChebotarevT6RangeInput I.l34.K I.l34.T I.l34.degree I.l34.discLog :=
  ⟨I.l34.factorization, I.l34_zeroStrip, I.l34.cz_pos, I.l34.cheb, I.l34_range⟩

/-! ### L30 and L21: unchanged from Wave 44 -/

/-- **The complete remaining L30 analytic input** is the Buchstab large-prime
estimate together with the odd-half parity fraction. -/
theorem l30_remaining (I : PaperResidualFor45 line K ι N χ E D) :
    BuchstabLargePrimeShortIntervalLower I.l30.counts.c I.l30.counts.p
        I.l30.counts.ε ∧
      CentralOddHalfParity I.l30.counts.θ I.l30.counts.p I.l30.counts.ε :=
  ⟨I.l30.counts.hbuchstab, I.l30.counts.hparity⟩

/-- **The complete remaining L21.2 analytic input** is the Riemann hypothesis
and the central short count. -/
theorem l21_remaining (I : PaperResidualFor45 line K ι N χ E D) :
    RiemannZetaZerosOnLine ∧
      ShortIntervalSmoothCountLower elementaryX elementaryC elementaryX :=
  ⟨I.l21.zetaRH, I.l21.localCount⟩

end PaperResidualFor45

/-! ## 4. Schedule form and the K/E-generic endpoint -/

/-- **The schedule-indexed form of the Wave-45 record.** -/
abbrev PaperResidualFor45Schedule (line : DirichletLZerosOnLine)
    (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i))
    (E : ∀ _s n, 3 ≤ n → HardEpochData n) (D : ℝ)
    (s : BalancedRationalSchedule) :=
  PaperResidualFor45 line K ι N χ (E s) D

/-- **Wave-45 paper endpoint.**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`,
every explicit abelian factorization, and every balanced-schedule epoch family
`E` carrying a `PaperResidualFor45 line K ι N χ (E s) D` record, the kernel
driver outputs a permutation of `n.primeFactorsList` with expected serialized
bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

The record combines the Wave-44 reduced L27 block (Hasse-free, factorial
stage-one scalar, log-free full kill) with the **faithful** Wave-41 L34 block:
the genuine `Wave39L34Inputs` with free `count` and the effective Chebotarev
residual `cheb`.  The canonical-count variant is not used. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave45Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor45 line K ι N χ (E s) D) →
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
    serialized_assembled_balancedEnvelopeInfimum_from_wave41Inputs line
  refine ⟨k, sound, ?_⟩
  intro K instK instNF ι instF instDec N instN χ E hI
  exact hmain K ι N χ E fun s D hvalid =>
    (hI s D hvalid).toPaperResidualFor41

/-! ## 5. Residual accounting -/

/-- The field names of the L27 block: exactly the Wave-44 reduced bundle. -/
def wave45L27FieldNames : List String := wave44L27FieldNames

/-- The L27 block is literally the Wave-44 reduced block. -/
theorem wave45L27FieldNames_eq_wave44 : wave45L27FieldNames = wave44L27FieldNames := rfl

theorem wave45L27FieldNames_length : wave45L27FieldNames.length = 22 :=
  wave44L27FieldNames_length

/-- **Neither `scalarM` nor `scalarCover` is an L27 field.** -/
theorem wave45L27_no_scalar_fields :
    wave45L27FieldNames.all
        (fun s => decide (s ≠ "scalarM" ∧ s ≠ "scalarCover")) = true := by
  rw [wave45L27FieldNames_eq_wave44]
  exact wave44L27_no_scalar_fields

/-- The field names of `PaperResidualFor45`.  The L34 leaf is the genuine
Wave-39 block; there is no `l18_4` field. -/
def wave45FieldNames : List String :=
  ["l19", "l20_2", "l20_4", "l21", "l27_data", "l27_finish",
   "l30", "l34", "p1", "c1", "c2", "c3", "c4", "concrete", "concrete_eq",
   "c5Data", "loss_le"]

theorem wave45FieldNames_length : wave45FieldNames.length = 17 := rfl

/-- The record carries no L18.4 hypothesis; the certificate is constructed from
the GRH input `line`. -/
theorem wave45_no_l18_4 :
    wave45FieldNames.all (fun s => decide (s ≠ "l18_4")) = true := by
  decide

/-- **The exact Wave-45 residual list.**

Relative to Wave 44, the single canonical-count entry `cZ_pos` is replaced by the
genuine `cheb`.  Everything else is unchanged: the Wave-44 reduced kill data, the
fifteen Hurwitz/Waterhouse assembly components, `hasseSupport`, the Wave-31
Buchstab/parity, the Wave-27 `{RH, count}` input, the Wave-35 `factorization`,
the Wave-38 `rangeArithmetic`, the budget arithmetic, and the C1–C5/P1 data. -/
def wave45RemainingFieldNames : List String :=
  ["zetaRH", "localCount", "hbuchstab", "hparity",
   "hurwitz", "L1", "classInput", "l", "l_pos", "l_one_lower", "θ", "θ_pos",
   "kappa_le", "central_trace", "p_prime", "waterhouse_model",
   "orderCount_dominates_raw", "fiber", "p_ge_four",
   "hasseSupport",
   "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
   "budgetArithmetic",
   "factorization", "cheb", "rangeArithmetic",
   "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"]

theorem wave45RemainingFieldNames_exact :
    wave45RemainingFieldNames =
      ["zetaRH", "localCount", "hbuchstab", "hparity",
       "hurwitz", "L1", "classInput", "l", "l_pos", "l_one_lower", "θ", "θ_pos",
       "kappa_le", "central_trace", "p_prime", "waterhouse_model",
       "orderCount_dominates_raw", "fiber", "p_ge_four",
       "hasseSupport",
       "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
       "budgetArithmetic",
       "factorization", "cheb", "rangeArithmetic",
       "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"] :=
  rfl

theorem wave45RemainingFieldNames_length :
    wave45RemainingFieldNames.length = 39 := rfl

/-- **The Wave-45 list is the Wave-44 list with `cZ_pos` replaced by `cheb`.**
Nothing else moves. -/
theorem wave45RemainingFieldNames_eq_wave44_replace :
    wave45RemainingFieldNames =
      wave44RemainingFieldNames.map
        (fun s => if s = "cZ_pos" then "cheb" else s) := by
  decide

/-- **The genuine effective Chebotarev residual `cheb` is in the residual
list.** -/
theorem wave45_cheb_residual :
    wave45RemainingFieldNames.contains "cheb" = true := by
  decide

/-- **The canonical-count positivity constant is not in the residual list.** -/
theorem wave45_no_cZ_pos_residual :
    wave45RemainingFieldNames.all (fun s => decide (s ≠ "cZ_pos")) = true := by
  decide

/-- **The canonical-count trick is not used**: neither the record's L34 field
set nor its residual list contains `cZ_pos`, while both contain `cheb`. -/
theorem wave45_not_canonical_count :
    wave45L34FieldNames.all (fun s => decide (s ≠ "cZ_pos")) = true ∧
      wave45RemainingFieldNames.all (fun s => decide (s ≠ "cZ_pos")) = true ∧
      wave45L34FieldNames.contains "cheb" = true ∧
      wave45RemainingFieldNames.contains "cheb" = true :=
  ⟨wave45_L34_no_cZ_pos, wave45_no_cZ_pos_residual,
    wave45_L34_cheb_field, wave45_cheb_residual⟩

/-- **Every Wave-44 residual entry other than `cZ_pos` remains in the Wave-45
list.** -/
theorem wave45_contains_wave44_except_cZ_pos :
    (wave44RemainingFieldNames.filter (fun s => decide (s ≠ "cZ_pos"))).all
      (fun s => wave45RemainingFieldNames.contains s) = true := by
  decide

/-- **The Wave-45 list is not obtained by leaving the canonical entry in
place.** -/
theorem wave45_removes_exactly :
    wave44RemainingFieldNames.all (fun s => decide (s ≠ "cZ_pos")) =
        false ∧
      wave45RemainingFieldNames.all (fun s => decide (s ≠ "cZ_pos")) = true :=
  ⟨by decide, wave45_no_cZ_pos_residual⟩

/-- All six reduced kill-law entries are present. -/
theorem wave45_kill_law_entries :
    wave45RemainingFieldNames.contains "gcdFailCount" = true ∧
      wave45RemainingFieldNames.contains "noFac" = true ∧
      wave45RemainingFieldNames.contains "noFac_eq" = true ∧
      wave45RemainingFieldNames.contains "bad_le_noFac" = true ∧
      wave45RemainingFieldNames.contains "fullKill" = true ∧
      wave45RemainingFieldNames.contains "cutoff" = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The support replacement is present. -/
theorem wave45_hasseSupport_residual :
    wave45RemainingFieldNames.contains "hasseSupport" = true := by
  decide

/-- The Wave-31 Buchstab/parity and Wave-27 `{RH, count}` entries remain. -/
theorem wave45_l30_l21_residual :
    wave45RemainingFieldNames.contains "hbuchstab" = true ∧
      wave45RemainingFieldNames.contains "hparity" = true ∧
      wave45RemainingFieldNames.contains "zetaRH" = true ∧
      wave45RemainingFieldNames.contains "localCount" = true :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- The Wave-35 factorization, the effective `cheb` and the Wave-38 range
arithmetic remain. -/
theorem wave45_L34_residual :
    wave45RemainingFieldNames.contains "factorization" = true ∧
      wave45RemainingFieldNames.contains "cheb" = true ∧
      wave45RemainingFieldNames.contains "rangeArithmetic" = true :=
  ⟨by decide, by decide, by decide⟩

/-- The budget bundle remains the replacement residual entry. -/
theorem wave45_budgetArithmetic_residual :
    wave45RemainingFieldNames.contains "budgetArithmetic" = true := by
  decide

/-- **None of the derived L27 entries is a block field.** -/
theorem wave45_no_derived_l27_fields :
    wave45L27FieldNames.all (fun s => decide (s ≠ "siegel_lower")) = true ∧
      wave45L27FieldNames.all (fun s => decide (s ≠ "deuringLenstraCounts")) = true ∧
      wave45L27FieldNames.all (fun s => decide (s ≠ "curveBudget")) = true ∧
      wave45L27FieldNames.all (fun s => decide (s ≠ "logFactorSubexp")) = true ∧
      wave45L27FieldNames.all (fun s => decide (s ≠ "stageOneSuccess")) = true ∧
      wave45L27FieldNames.all (fun s => decide (s ≠ "pointKill")) = true ∧
      wave45L27FieldNames.all (fun s => decide (s ≠ "kill_mass")) = true := by
  rw [wave45L27FieldNames_eq_wave44]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## 6. Axiom audit -/

#print axioms wave45_L34_count_field
#print axioms wave45_L34_cheb_field
#print axioms wave45_L34_no_cZ_pos
#print axioms wave45L34FieldNames_eq_wave39
#print axioms wave45Slots
#print axioms wave45Slots_eq_wave41Slots
#print axioms PaperResidualFor45.toPaperResidualFor41
#print axioms PaperResidualFor45.toPaperResidualFor41_l34
#print axioms PaperResidualFor45.toPaperResidualFor41_l27_finish
#print axioms PaperResidualFor45.toFullyDischargedInputs
#print axioms PaperResidualFor45.nonempty_fullyDischargedInputs
#print axioms PaperResidualFor45.l27_gcdFail_eq
#print axioms PaperResidualFor45.l27_noFactorData
#print axioms PaperResidualFor45.l27_fullKill
#print axioms PaperResidualFor45.l27_hasseSupport
#print axioms PaperResidualFor45.l27_reduction
#print axioms PaperResidualFor45.l34_cheb
#print axioms PaperResidualFor45.l34_factorization
#print axioms PaperResidualFor45.l34_beta0_half
#print axioms PaperResidualFor45.l34_range
#print axioms PaperResidualFor45.l34_loss_eq
#print axioms PaperResidualFor45.l34_remaining
#print axioms PaperResidualFor45.l30_remaining
#print axioms PaperResidualFor45.l21_remaining
#print axioms serialized_assembled_balancedEnvelopeInfimum_from_wave45Inputs
#print axioms wave45RemainingFieldNames_exact
#print axioms wave45RemainingFieldNames_eq_wave44_replace
#print axioms wave45_contains_wave44_except_cZ_pos
#print axioms wave45_removes_exactly
#print axioms wave45_kill_law_entries
#print axioms wave45_cheb_residual
#print axioms wave45_no_cZ_pos_residual
#print axioms wave45_not_canonical_count
#print axioms wave45_L34_residual

end Cogentic.RandomizedPaperEndpointWave45
