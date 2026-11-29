import Cogentic.RandomizedL30DeadFields
import Cogentic.RandomizedL27HurwitzDead

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# Wave 55: the combined dead-field removal (L30 and L27 Hurwitz)

This file combines the two independent dead-field audits:

* Wave 52 (`Cogentic.RandomizedL30DeadFields`) removed the entire Wave-31
  `Wave31L30Counts` block, the Buchstab/parity fields `hbuchstab`/`hparity`,
  and the Cantor/H.5 cost data, leaving
  `Wave52L30Inputs = { failure : FailureData }`;
* Wave 54 (`Cogentic.RandomizedL27HurwitzDead`) removed the two L27 Hurwitz
  fields `fiber` and `p_ge_four`, leaving
  `Wave54L27Inputs J` (the Wave-47 block without those two fields).

Both removals are definitional on the ledger loss: the L30 slot is
`failure.toSubexpLeaf` (the actual H.3 failure probability) and the L27 slot is
the literal ECM deficit `J.loss`.  Consequently the combined record
`PaperResidualFor55` below carries

* `l30 : Wave52L30Inputs` — one field only (`failure`);
* `l27_core : Wave54L27Inputs l27_data` — no `fiber`, no `p_ge_four`;
* the Wave-50 L34 block `Wave50L34Inputs`, the honest L21/L18.4 data, and all
  C1–C5 adapters.

We build `PaperResidualFor55 → FullyDischargedInputs` directly, transport the
Wave-52 and Wave-54 records into it (`ofWave52`, `ofWave54`, and their composite
`ofWave50`), and prove the endpoint
`serialized_assembled_balancedEnvelopeInfimum_from_wave55Inputs`.

The reverse maps `PaperResidualFor55 → PaperResidualFor52` and
`PaperResidualFor55 → PaperResidualFor54` do **not** exist as record maps: the
Wave-52 record stores the full Wave-47 block `l27_finish` (including the dead
`fiber` and `p_ge_four`), and the Wave-54 record stores the full Wave-31 block
`l30` (including the dead `hbuchstab`/`hparity`).  Those fields are not
recoverable from the Wave-55 record, precisely because they are dead data.  The
honest direction is therefore Wave 52/54 → Wave 55; at the level the endpoint
actually consumes, both old records reduce to the same Wave-55
`FullyDischargedInputs`, which is what the transport lemmas and the endpoint
below establish.

The residual list is the Wave-52 list with `fiber` and `p_ge_four` removed
(32 entries), i.e. the Wave-50 list with `fiber`, `p_ge_four`, `hbuchstab` and
`hparity` removed.  No `sorry`, `admit`, `axiom`, or `native_decide` is used,
and no loss, probability, count or error is set to zero.
-/

noncomputable section

namespace Cogentic.RandomizedPaperEndpointWave55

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
open Cogentic.RandomizedL34NoZeroFree
open Cogentic.RandomizedL30DeadFields
open Cogentic.RandomizedL27HurwitzDead

universe u v

/-! ## 1. The combined ledger -/

/-- **The Wave-55 ledger.**  It is the fully discharged ledger at the honest
Wave-54 L27 leaf (loss `J.loss`) and the Wave-52 L30 leaf (loss the H.3 failure
probability `failure`).  No slot is dropped or set to zero. -/
noncomputable def wave55Slots {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_core : Wave54L27Inputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave50L34Inputs K ι N χ)
    (p1 : SubexpPrepassInput) : C5LossSlots :=
  fullyDischargedSlots (paperCertificate line) l19.toL19FullCertificate
    (wave14L20_2Leaf l20_2) l20_4.toSubexpLeaf
    (wave14L21_2Leaf l21.toL21_2LeafData)
    l27_core.toRatedLeaf l30.toSubexpLeaf (l34.ratedLeaf line)
    (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget)
    (wave14P1Leaf p1)

/-- **The Wave-55 ledger, term by term.**  The L27 slot is the literal ECM
deficit `J.loss` and the L30 slot is the actual H.3 failure probability; every
other slot is the Wave-50 slot. -/
theorem wave55Slots_total_eq {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_core : Wave54L27Inputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave50L34Inputs K ι N χ)
    (p1 : SubexpPrepassInput) (n : ℕ) :
    (wave55Slots line l19 l20_2 l20_4 l21 l27_data l27_core l30
        l34 p1).total n =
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
  simpa only [wave55Slots] using
    fullyDischargedSlots_total_eq (paperCertificate line)
      l19.toL19FullCertificate (wave14L20_2Leaf l20_2) l20_4.toSubexpLeaf
      (wave14L21_2Leaf l21.toL21_2LeafData) l27_core.toRatedLeaf
      l30.toSubexpLeaf (l34.ratedLeaf line)
      (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget)
      (wave14P1Leaf p1) n

/-- **The Wave-55 L30 slot is exactly the H.3 failure probability.** -/
theorem wave55Slots_l30_loss_eq (l30 : Wave52L30Inputs) (n : ℕ) :
    l30.toSubexpLeaf.loss n = l30.failure.failure n := rfl

/-- **The Wave-55 L27 slot is literally the parent ECM deficit `J.loss`.** -/
theorem wave55Slots_l27_loss_eq {J : L27_1SupportInputs}
    (l27_core : Wave54L27Inputs J) (n : ℕ) :
    l27_core.toRatedLeaf.loss n = J.loss n := rfl

/-! ## 2. The Wave-55 combined residual record -/

/-- **The Wave-55 combined residual record.**

It combines both dead-field removals: `l30` is the one-field
`Wave52L30Inputs` (only the H.3 `failure`), and `l27_core` is the
`Wave54L27Inputs` block without `fiber` and `p_ge_four`.  The L34 block is the
faithful Wave-50 block, and L19/L20.2/L20.4/L21.2/P1/C1–C5 are unchanged. -/
structure PaperResidualFor55 (line : DirichletLZerosOnLine)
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
  /-- **L34 without the dead zero-free/factorization fields.** -/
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
  /-- Adapter: the concrete C5 loss is dominated by the Wave-55 ledger. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave55Slots line l19 l20_2 l20_4 l21 l27_data l27_core
        l30 l34 p1).total n

namespace PaperResidualFor55

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **`PaperResidualFor55 → FullyDischargedInputs` directly.**  The L27 leaf is
the Wave-54 leaf (loss `J.loss`), the L30 leaf is the H.3 failure leaf, and the
L34 leaf is the Wave-50 leaf.  No vacuous parent record is used. -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor55 line K ι N χ E D) : FullyDischargedInputs E D where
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
    simpa only [wave55Slots] using I.loss_le n hN

/-- The direct transport keeps the Wave-54 L27 leaf. -/
theorem toFullyDischargedInputs_l27
    (I : PaperResidualFor55 line K ι N χ E D) :
    I.toFullyDischargedInputs.l27_1 = I.l27_core.toRatedLeaf := rfl

/-- The direct transport keeps the H.3 failure leaf as the L30 slot. -/
theorem toFullyDischargedInputs_l30
    (I : PaperResidualFor55 line K ι N χ E D) :
    I.toFullyDischargedInputs.l30 = I.l30.toSubexpLeaf := rfl

/-- The direct transport keeps the Wave-50 L34 leaf. -/
theorem toFullyDischargedInputs_l34
    (I : PaperResidualFor55 line K ι N χ E D) :
    I.toFullyDischargedInputs.l34 = I.l34.ratedLeaf line := rfl

/-- **The L27 loss of the record is exactly the parent ECM deficit.** -/
theorem l27_loss_eq (I : PaperResidualFor55 line K ι N χ E D) (n : ℕ) :
    I.l27_core.toRatedLeaf.loss n = I.l27_data.loss n := rfl

/-- **The L30 loss of the record is exactly the H.3 failure probability.** -/
theorem l30_loss_eq (I : PaperResidualFor55 line K ι N χ E D) (n : ℕ) :
    I.l30.toSubexpLeaf.loss n = I.l30.failure.failure n := rfl

/-- **The fully discharged L27 loss is the literal ECM deficit.** -/
theorem toFullyDischargedInputs_l27_loss_eq
    (I : PaperResidualFor55 line K ι N χ E D) (n : ℕ) :
    I.toFullyDischargedInputs.l27_1.loss n = I.l27_data.loss n := rfl

/-- **The fully discharged L30 loss is the actual H.3 failure probability.** -/
theorem toFullyDischargedInputs_l30_loss_eq
    (I : PaperResidualFor55 line K ι N χ E D) (n : ℕ) :
    I.toFullyDischargedInputs.l30.loss n = I.l30.failure.failure n := rfl

/-- **A genuine (nonzero) L27 loss wherever the per-curve failure is nonzero**:
the cofactor has `log₂ ≥ 1`, so the deficit is not set to zero. -/
theorem l27_loss_pos (I : PaperResidualFor55 line K ι N χ E D) {n : ℕ}
    (h : 0 < I.l27_data.splitFail n) : 0 < I.l27_core.toRatedLeaf.loss n :=
  I.l27_core.toRatedLeaf_loss_pos h

/-- The L34 loss of the record is exactly the actual probe miss. -/
theorem l34_loss_eq (I : PaperResidualFor55 line K ι N χ E D) (n : ℕ) :
    (I.l34.ratedLeaf line).loss n = I.l34.actualMiss n :=
  I.l34.ratedLeaf_loss_eq line n

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor55 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

/-- The honest class-number residual is still the corrected
`OrderTreeResiduals`. -/
def l27_residuals (I : PaperResidualFor55 line K ι N χ E D) :
    OrderTreeResiduals :=
  I.l27_core.residuals

/-- The conductor residual is still the genuine order-conductor statement. -/
theorem l27_residuals_conductor
    (I : PaperResidualFor55 line K ι N χ E D) :
    ConductorProductResidual I.l27_core.residuals.classNumber
      I.l27_core.residuals.weight I.l27_core.residuals.L1 :=
  I.l27_core.residuals.conductor

/-- Siegel's lower bound, unchanged. -/
def l27_residuals_siegel (I : PaperResidualFor55 line K ι N χ E D) :
    SiegelLowerResidual I.l27_core.residuals.L1 :=
  I.l27_core.residuals.siegel

/-- **The retained effective Chebotarev residual `cheb`.** -/
theorem l34_cheb (I : PaperResidualFor55 line K ι N χ E D) :
    ChebotarevResidualInput 1 I.l34.cZ (cutoff (chosenT I.l34.discLog))
      I.l34.degree I.l34.count I.l34.liX I.l34.liBeta0 :=
  I.l34.cheb

/-- **The retained range data is exactly the three explicit facts.** -/
theorem l34_range_residual (I : PaperResidualFor55 line K ι N χ E D) :
    (∀ n, 0 < I.l34.degree n) ∧
      (∀ n, I.l34.degree n ≤ I.l34.discLog n) ∧
      (∀ n, Real.exp 1 ≤ I.l34.discLog n) :=
  ⟨I.l34.degree_pos, I.l34.rangeData.degree_le_discLog,
    I.l34.rangeData.discLog_ge_exp_one⟩

/-- The `T⁶` range input is derived, not assumed. -/
theorem l34_range (I : PaperResidualFor55 line K ι N χ E D) :
    ChebotarevT6RangeInput 1 (chosenT I.l34.discLog) I.l34.degree I.l34.discLog :=
  I.l34.toRange

end PaperResidualFor55

/-! ## 3. Transport from Waves 52 and 54 -/

/-- **The Wave-55 ledger at the Wave-52 L27 block is the Wave-52 ledger.**  The
Wave-54 forgetful map `ofWave47` changes no loss, so the two totals agree at
every `n`. -/
theorem wave55Slots_total_eq_wave52 {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_finish : Wave47L27DefinedInputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave50L34Inputs K ι N χ)
    (p1 : SubexpPrepassInput) (n : ℕ) :
    (wave55Slots line l19 l20_2 l20_4 l21 l27_data
        (Wave54L27Inputs.ofWave47 l27_finish) l30 l34 p1).total n =
      (Cogentic.RandomizedL30DeadFields.wave52Slots line l19 l20_2 l20_4 l21
        l27_data l27_finish l30 l34 p1).total n := by
  rw [wave55Slots_total_eq,
    Cogentic.RandomizedL30DeadFields.wave52Slots_total_eq]
  rfl

/-- **The Wave-55 ledger at the Wave-54 L30 block is the Wave-54 ledger.**  The
Wave-52 forgetful map `ofWave31` changes no loss, so the two totals agree at
every `n`. -/
theorem wave55Slots_total_eq_wave54 {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_core : Wave54L27Inputs l27_data)
    (l30 : Wave31L30Inputs) (l34 : Wave50L34Inputs K ι N χ)
    (p1 : SubexpPrepassInput) (n : ℕ) :
    (wave55Slots line l19 l20_2 l20_4 l21 l27_data l27_core
        (Wave52L30Inputs.ofWave31 l30) l34 p1).total n =
      (Cogentic.RandomizedL27HurwitzDead.wave54Slots line l19 l20_2 l20_4 l21
        l27_data l27_core l30 l34 p1).total n := by
  rw [wave55Slots_total_eq,
    Cogentic.RandomizedL27HurwitzDead.wave54Slots_total_eq]
  rfl

variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **Every Wave-52 record yields a Wave-55 record.**  The dead `fiber` and
`p_ge_four` fields are forgotten through `Wave54L27Inputs.ofWave47`; the L30
block is already in Wave-52 form. -/
noncomputable def ofWave52
    (I : Cogentic.RandomizedL30DeadFields.PaperResidualFor52 line K ι N χ E D) :
    PaperResidualFor55 line K ι N χ E D where
  l19 := I.l19
  l20_2 := I.l20_2
  l20_4 := I.l20_4
  l21 := I.l21
  l27_data := I.l27_data
  l27_core := Wave54L27Inputs.ofWave47 I.l27_finish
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
    rw [wave55Slots_total_eq_wave52]
    exact I.loss_le n hN

/-- **Every Wave-54 record yields a Wave-55 record.**  The dead
`hbuchstab`/`hparity` fields are forgotten through
`Wave52L30Inputs.ofWave31`; the L27 block is already in Wave-54 form. -/
noncomputable def ofWave54
    (I : Cogentic.RandomizedL27HurwitzDead.PaperResidualFor54 line K ι N χ E D) :
    PaperResidualFor55 line K ι N χ E D where
  l19 := I.l19
  l20_2 := I.l20_2
  l20_4 := I.l20_4
  l21 := I.l21
  l27_data := I.l27_data
  l27_core := I.l27_core
  l30 := Wave52L30Inputs.ofWave31 I.l30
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
    rw [wave55Slots_total_eq_wave54]
    exact I.loss_le n hN

/-- **Every Wave-50 record yields a Wave-55 record** through the two forgetful
maps in sequence. -/
noncomputable def ofWave50
    (I : Cogentic.RandomizedL34NoZeroFree.PaperResidualFor50 line K ι N χ E D) :
    PaperResidualFor55 line K ι N χ E D :=
  ofWave52 (Cogentic.RandomizedL30DeadFields.PaperResidualFor52.ofWave50 I)

/-- The Wave-52 transport keeps the L30 block verbatim. -/
theorem ofWave52_l30
    (I : Cogentic.RandomizedL30DeadFields.PaperResidualFor52 line K ι N χ E D) :
    (ofWave52 I).l30 = I.l30 := rfl

/-- The Wave-52 transport keeps the literal ECM deficit. -/
theorem ofWave52_l27_loss_eq
    (I : Cogentic.RandomizedL30DeadFields.PaperResidualFor52 line K ι N χ E D)
    (n : ℕ) :
    (ofWave52 I).l27_core.toRatedLeaf.loss n = I.l27_data.loss n := rfl

/-- The Wave-54 transport keeps the L27 block verbatim. -/
theorem ofWave54_l27_core
    (I : Cogentic.RandomizedL27HurwitzDead.PaperResidualFor54 line K ι N χ E D) :
    (ofWave54 I).l27_core = I.l27_core := rfl

/-- The Wave-54 transport keeps the actual H.3 failure probability. -/
theorem ofWave54_l30_loss_eq
    (I : Cogentic.RandomizedL27HurwitzDead.PaperResidualFor54 line K ι N χ E D)
    (n : ℕ) :
    (ofWave54 I).l30.toSubexpLeaf.loss n = I.l30.failure.failure n := rfl

/-- **The direct fully discharged L27 loss is the Wave-52 L27 loss.** -/
theorem ofWave52_toFullyDischargedInputs_l27_loss_eq
    (I : Cogentic.RandomizedL30DeadFields.PaperResidualFor52 line K ι N χ E D)
    (n : ℕ) :
    (ofWave52 I).toFullyDischargedInputs.l27_1.loss n =
      I.toFullyDischargedInputs.l27_1.loss n := rfl

/-- **The direct fully discharged L30 leaf is the Wave-54 L30 leaf.** -/
theorem ofWave54_toFullyDischargedInputs_l30_eq
    (I : Cogentic.RandomizedL27HurwitzDead.PaperResidualFor54 line K ι N χ E D) :
    (ofWave54 I).toFullyDischargedInputs.l30 =
      I.toFullyDischargedInputs.l30 := rfl

/-- The Wave-54 transport keeps the Wave-50 L34 leaf. -/
theorem ofWave54_toFullyDischargedInputs_l34_eq
    (I : Cogentic.RandomizedL27HurwitzDead.PaperResidualFor54 line K ι N χ E D) :
    (ofWave54 I).toFullyDischargedInputs.l34 =
      I.toFullyDischargedInputs.l34 := rfl

/-- The Wave-52 transport keeps the Wave-50 L34 leaf. -/
theorem ofWave52_toFullyDischargedInputs_l34_eq
    (I : Cogentic.RandomizedL30DeadFields.PaperResidualFor52 line K ι N χ E D) :
    (ofWave52 I).toFullyDischargedInputs.l34 =
      I.toFullyDischargedInputs.l34 := rfl

/-! ## 4. The Wave-55 endpoint -/

/-- **The schedule-indexed form of the Wave-55 record.** -/
abbrev PaperResidualFor55Schedule (line : DirichletLZerosOnLine)
    (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i))
    (E : ∀ _s n, 3 ≤ n → HardEpochData n) (D : ℝ)
    (s : BalancedRationalSchedule) :=
  PaperResidualFor55 line K ι N χ (E s) D

/-- **Wave-55 paper endpoint.**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`,
every balanced-schedule epoch family `E` carrying a `PaperResidualFor55` record,
the kernel driver outputs a permutation of `n.primeFactorsList` with expected
serialized bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

Both dead-field removals are active: the L30 block stores only the H.3
`failure`, and the L27 block carries neither `fiber` nor `p_ge_four`. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave55Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor55 line K ι N χ (E s) D) →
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

/-! ## 5. Residual accounting -/

/-- The field names of the Wave-52 L30 block after both removals: still exactly
one field. -/
def wave55L30FieldNames : List String := wave52L30FieldNames

theorem wave55L30FieldNames_exact : wave55L30FieldNames = ["failure"] := rfl

theorem wave55L30FieldNames_length : wave55L30FieldNames.length = 1 := rfl

/-- **The combined L30 block has no counting, growth, constant or Cantor field,
and no `hbuchstab`/`hparity`.** -/
theorem wave55_L30_dead_fields_absent :
    wave55L30FieldNames.all
        (fun s => decide (s ≠ "hbuchstab" ∧ s ≠ "hparity" ∧
          s ≠ "short_interval" ∧ s ≠ "growth" ∧ s ≠ "A" ∧ s ≠ "B" ∧
          s ≠ "c" ∧ s ≠ "C" ∧ s ≠ "cantor" ∧ s ≠ "counts")) = true := by
  decide

/-- The field names of the Wave-54 L27 block after both removals. -/
def wave55L27FieldNames : List String := wave54L27FieldNames

theorem wave55L27FieldNames_exact :
    wave55L27FieldNames =
      ["gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
       "residuals", "θ", "θ_pos", "kappa_le", "central_trace", "p_prime",
       "waterhouse_model", "orderCount_dominates_raw", "budget"] := rfl

theorem wave55L27FieldNames_length : wave55L27FieldNames.length = 15 := rfl

/-- **The combined L27 block has neither dead Hurwitz field.** -/
theorem wave55_L27_dead_fields_absent :
    wave55L27FieldNames.all
      (fun s => decide (s ≠ "fiber" ∧ s ≠ "p_ge_four")) = true := by
  decide

/-- **The four dead field names removed by Wave 55 in total.** -/
def wave55DeadFieldNames : List String :=
  ["fiber", "p_ge_four", "hbuchstab", "hparity"]

theorem wave55DeadFieldNames_exact :
    wave55DeadFieldNames = ["fiber", "p_ge_four", "hbuchstab", "hparity"] := rfl

theorem wave55DeadFieldNames_length : wave55DeadFieldNames.length = 4 := rfl

/-- The exact residual list of `PaperResidualFor55`: the Wave-52 list with the
dead `fiber` and `p_ge_four` entries removed (32 entries). -/
def wave55RemainingFieldNames : List String :=
  wave52RemainingFieldNames.filter
    (fun s => decide (s ≠ "fiber" ∧ s ≠ "p_ge_four"))

/-- The residual list literally is the displayed list. -/
theorem wave55RemainingFieldNames_exact :
    wave55RemainingFieldNames =
      ["zetaRH", "localCount",
       "conductorProduct", "siegelLower", "θ", "θ_pos",
       "kappa_le", "central_trace", "p_prime", "waterhouse_model",
       "orderCount_dominates_raw",
       "hasseSupport",
       "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
       "budgetArithmetic",
       "cheb", "degree_pos", "degree_le_discLog", "discLog_ge_exp_one",
       "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"] := by
  rw [wave55RemainingFieldNames, wave52RemainingFieldNames_exact]
  decide

theorem wave55RemainingFieldNames_length :
    wave55RemainingFieldNames.length = 32 := by
  rw [wave55RemainingFieldNames_exact]
  decide

/-- **The Wave-55 list is exactly the Wave-52 list without `fiber` and
`p_ge_four`.** -/
theorem wave55RemainingFieldNames_eq_wave52_filter :
    wave55RemainingFieldNames =
      wave52RemainingFieldNames.filter
        (fun s => decide (s ≠ "fiber" ∧ s ≠ "p_ge_four")) := rfl

/-- **The Wave-55 list is exactly the Wave-50 list with all four dead entries
removed.** -/
theorem wave55RemainingFieldNames_eq_wave50_filter :
    wave55RemainingFieldNames =
      Cogentic.RandomizedL34NoZeroFree.wave50RemainingFieldNames.filter
        (fun s => decide (s ≠ "fiber" ∧ s ≠ "p_ge_four" ∧
          s ≠ "hbuchstab" ∧ s ≠ "hparity")) := by
  rw [wave55RemainingFieldNames_exact,
    Cogentic.RandomizedL34NoZeroFree.wave50RemainingFieldNames_exact]
  decide

/-- **`fiber` is gone from the Wave-55 residual list.** -/
theorem wave55_no_fiber_residual :
    wave55RemainingFieldNames.contains "fiber" = false := by
  rw [wave55RemainingFieldNames_exact]
  decide

/-- **`p_ge_four` is gone from the Wave-55 residual list.** -/
theorem wave55_no_p_ge_four_residual :
    wave55RemainingFieldNames.contains "p_ge_four" = false := by
  rw [wave55RemainingFieldNames_exact]
  decide

/-- **`hbuchstab` is gone from the Wave-55 residual list.** -/
theorem wave55_no_hbuchstab_residual :
    wave55RemainingFieldNames.contains "hbuchstab" = false := by
  rw [wave55RemainingFieldNames_exact]
  decide

/-- **`hparity` is gone from the Wave-55 residual list.** -/
theorem wave55_no_hparity_residual :
    wave55RemainingFieldNames.contains "hparity" = false := by
  rw [wave55RemainingFieldNames_exact]
  decide

/-- **`short_interval` was never a Wave-55 residual entry.** -/
theorem wave55_no_shortInterval_residual :
    wave55RemainingFieldNames.contains "short_interval" = false := by
  rw [wave55RemainingFieldNames_exact]
  decide

/-- **Every Wave-52 residual other than `fiber` and `p_ge_four` survives.** -/
theorem wave55_contains_wave52_except_dead :
    (wave52RemainingFieldNames.filter
        (fun s => decide (s ≠ "fiber" ∧ s ≠ "p_ge_four"))).all
      (fun s => wave55RemainingFieldNames.contains s) = true := by
  rw [wave52RemainingFieldNames_exact]
  decide

/-- **The genuine L34 residuals survive.** -/
theorem wave55_l34_residuals :
    wave55RemainingFieldNames.contains "cheb" = true ∧
      wave55RemainingFieldNames.contains "degree_pos" = true ∧
      wave55RemainingFieldNames.contains "degree_le_discLog" = true ∧
      wave55RemainingFieldNames.contains "discLog_ge_exp_one" = true :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- **The honest L27 side, and its live Hurwitz fields, survive.** -/
theorem wave55_honest_l27_residuals :
    wave55RemainingFieldNames.contains "conductorProduct" = true ∧
      wave55RemainingFieldNames.contains "siegelLower" = true ∧
      wave55RemainingFieldNames.contains "hasseSupport" = true ∧
      wave55RemainingFieldNames.contains "θ" = true ∧
      wave55RemainingFieldNames.contains "kappa_le" = true ∧
      wave55RemainingFieldNames.contains "central_trace" = true ∧
      wave55RemainingFieldNames.contains "p_prime" = true ∧
      wave55RemainingFieldNames.contains "waterhouse_model" = true ∧
      wave55RemainingFieldNames.contains "orderCount_dominates_raw" = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-- **The field names of `PaperResidualFor55` itself.**  The L27 field is the
Wave-54 block and the L30 field is the one-field Wave-52 block. -/
def wave55FieldNames : List String :=
  ["l19", "l20_2", "l20_4", "l21", "l27_data", "l27_core",
   "l30", "l34", "p1", "c1", "c2", "c3", "c4", "concrete", "concrete_eq",
   "c5Data", "loss_le"]

theorem wave55FieldNames_length : wave55FieldNames.length = 17 := rfl

/-- **The record carries no `fiber` field of its own.** -/
theorem wave55_no_fiber_field :
    wave55FieldNames.contains "fiber" = false := by
  decide

/-- **The record carries no `hbuchstab` field of its own.** -/
theorem wave55_no_hbuchstab_field :
    wave55FieldNames.contains "hbuchstab" = false := by
  decide

/-- **The L27 field of the record is the Wave-54 block and the L30 field is the
Wave-52 block.** -/
theorem wave55_dead_blocks :
    wave55FieldNames.contains "l27_core" = true ∧
      wave55FieldNames.contains "l30" = true ∧
      wave55L30FieldNames = ["failure"] ∧
      wave55L27FieldNames.length = 15 :=
  ⟨by decide, by decide, rfl, rfl⟩

end Cogentic.RandomizedPaperEndpointWave55

/-! ## Axiom audit -/

#print axioms Cogentic.RandomizedPaperEndpointWave55.wave55Slots
#print axioms Cogentic.RandomizedPaperEndpointWave55.wave55Slots_total_eq
#print axioms Cogentic.RandomizedPaperEndpointWave55.wave55Slots_l30_loss_eq
#print axioms Cogentic.RandomizedPaperEndpointWave55.wave55Slots_l27_loss_eq
#print axioms Cogentic.RandomizedPaperEndpointWave55.PaperResidualFor55.toFullyDischargedInputs
#print axioms Cogentic.RandomizedPaperEndpointWave55.PaperResidualFor55.toFullyDischargedInputs_l27
#print axioms Cogentic.RandomizedPaperEndpointWave55.PaperResidualFor55.toFullyDischargedInputs_l30
#print axioms Cogentic.RandomizedPaperEndpointWave55.PaperResidualFor55.toFullyDischargedInputs_l34
#print axioms Cogentic.RandomizedPaperEndpointWave55.PaperResidualFor55.l27_loss_eq
#print axioms Cogentic.RandomizedPaperEndpointWave55.PaperResidualFor55.l30_loss_eq
#print axioms Cogentic.RandomizedPaperEndpointWave55.PaperResidualFor55.toFullyDischargedInputs_l27_loss_eq
#print axioms Cogentic.RandomizedPaperEndpointWave55.PaperResidualFor55.toFullyDischargedInputs_l30_loss_eq
#print axioms Cogentic.RandomizedPaperEndpointWave55.PaperResidualFor55.l27_loss_pos
#print axioms Cogentic.RandomizedPaperEndpointWave55.PaperResidualFor55.l34_loss_eq
#print axioms Cogentic.RandomizedPaperEndpointWave55.PaperResidualFor55.nonempty_fullyDischargedInputs
#print axioms Cogentic.RandomizedPaperEndpointWave55.PaperResidualFor55.l27_residuals_conductor
#print axioms Cogentic.RandomizedPaperEndpointWave55.PaperResidualFor55.l34_cheb
#print axioms Cogentic.RandomizedPaperEndpointWave55.PaperResidualFor55.l34_range_residual
#print axioms Cogentic.RandomizedPaperEndpointWave55.PaperResidualFor55.l34_range
#print axioms Cogentic.RandomizedPaperEndpointWave55.wave55Slots_total_eq_wave52
#print axioms Cogentic.RandomizedPaperEndpointWave55.wave55Slots_total_eq_wave54
#print axioms Cogentic.RandomizedPaperEndpointWave55.ofWave52
#print axioms Cogentic.RandomizedPaperEndpointWave55.ofWave54
#print axioms Cogentic.RandomizedPaperEndpointWave55.ofWave50
#print axioms Cogentic.RandomizedPaperEndpointWave55.ofWave52_toFullyDischargedInputs_l27_loss_eq
#print axioms Cogentic.RandomizedPaperEndpointWave55.ofWave54_toFullyDischargedInputs_l30_eq
#print axioms Cogentic.RandomizedPaperEndpointWave55.serialized_assembled_balancedEnvelopeInfimum_from_wave55Inputs
#print axioms Cogentic.RandomizedPaperEndpointWave55.wave55_L30_dead_fields_absent
#print axioms Cogentic.RandomizedPaperEndpointWave55.wave55_L27_dead_fields_absent
#print axioms Cogentic.RandomizedPaperEndpointWave55.wave55RemainingFieldNames_exact
#print axioms Cogentic.RandomizedPaperEndpointWave55.wave55RemainingFieldNames_length
#print axioms Cogentic.RandomizedPaperEndpointWave55.wave55RemainingFieldNames_eq_wave50_filter
#print axioms Cogentic.RandomizedPaperEndpointWave55.wave55_no_fiber_residual
#print axioms Cogentic.RandomizedPaperEndpointWave55.wave55_no_p_ge_four_residual
#print axioms Cogentic.RandomizedPaperEndpointWave55.wave55_no_hbuchstab_residual
#print axioms Cogentic.RandomizedPaperEndpointWave55.wave55_no_hparity_residual
#print axioms Cogentic.RandomizedPaperEndpointWave55.wave55_no_shortInterval_residual
#print axioms Cogentic.RandomizedPaperEndpointWave55.wave55_contains_wave52_except_dead
#print axioms Cogentic.RandomizedPaperEndpointWave55.wave55_l34_residuals
#print axioms Cogentic.RandomizedPaperEndpointWave55.wave55_honest_l27_residuals
#print axioms Cogentic.RandomizedPaperEndpointWave55.wave55FieldNames_length
#print axioms Cogentic.RandomizedPaperEndpointWave55.wave55_no_fiber_field
#print axioms Cogentic.RandomizedPaperEndpointWave55.wave55_no_hbuchstab_field
#print axioms Cogentic.RandomizedPaperEndpointWave55.wave55_dead_blocks
