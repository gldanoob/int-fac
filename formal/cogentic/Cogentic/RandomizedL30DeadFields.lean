import Cogentic.RandomizedL34NoZeroFree

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# Wave 52: the L30 counting fields are dead in the ledger and endpoint

The Wave-31 L30 block is

```
Wave31L30Inputs = { counts : Wave31L30Counts, cantor : CantorCostInputs,
                    failure : FailureData }.
```

The counts contain the Buchstab estimate `hbuchstab`, the parity fraction
`hparity`, the prime/error data, the constants `A`, `B`, `c`, `C`, the paper
parity fraction `θ`, the density growth `growth`, and the arithmetic side
conditions.  None of them reaches the ledger or the endpoint:

* `Wave31L30Inputs.toSubexpLeaf` is literally
  `I.failure.toSubexpLeaf`; the counts and the Cantor cost data are not
  projections of the leaf;
* `FailureData.toSubexpLeaf` stores `loss := F.loss`, and
  `FailureData.loss` is literally `F.failure`;
* the Wave-50 ledger `wave50Slots` reads the L30 block only through
  `l30.toWave26L30Inputs.toSubexpLeaf`, which is definitionally
  `l30.failure.toSubexpLeaf`;
* `PaperResidualFor50.toFullyDischargedInputs` reads the same L30 leaf and
  no other L30 field;
* the endpoint only consumes `toFullyDischargedInputs`.

Thus the entire `Wave31L30Counts` block, including `hbuchstab`, `hparity`,
`short_interval` (which is derived rather than stored), `growth`, `A`, `B`,
`c`, `C`, `θ`, and all their side conditions, is decoration as far as the
loss/ledger/endpoint are concerned.  The Cantor/H.5 cost data `cantor` is
likewise only stored and transported, and is not read by the leaf.

This file defines the Wave-52 L30 block `Wave52L30Inputs` with only the H.3
`failure : FailureData`, proves the leaf loss is unchanged (`failure`), builds
`PaperResidualFor52` directly from `PaperResidualFor50` by dropping the dead
count/cost fields, gives a direct `PaperResidualFor52 → FullyDischargedInputs`
construction, and proves the endpoint
`serialized_assembled_balancedEnvelopeInfimum_from_wave52Inputs`.

The residual list is the Wave-50 list with `hbuchstab` and `hparity` removed.
`short_interval` was already a theorem, not a field.  No `sorry`, `admit`,
`axiom`, or `native_decide` is used, and no loss, probability, count or error
is set to zero.
-/

noncomputable section

namespace Cogentic.RandomizedL30DeadFields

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

universe u v

/-! ## 1. The Wave-52 L30 block: only the H.3 failure data -/

/-- **The Wave-52 L30 block.**  It contains exactly the H.3 failure data whose
`SubexpLeaf` is the L30 ledger slot.  The Wave-31 counting block (and its
`hbuchstab`/`hparity`/`growth`/`A`/`B`/`c`/`C` fields) and the Cantor/H.5 cost
data are not read by the loss, the ledger, or the endpoint, so they are
omitted. -/
structure Wave52L30Inputs where
  /-- The H.3 failure data, including the useful-prime split bound. -/
  failure : FailureData

namespace Wave52L30Inputs

/-- The L30 ledger leaf: the actual H.3 failure probability. -/
noncomputable def toSubexpLeaf (I : Wave52L30Inputs) : SubexpLeaf :=
  I.failure.toSubexpLeaf

/-- **The L30 loss is the actual H.3 failure probability.** -/
theorem loss_eq (I : Wave52L30Inputs) (n : ℕ) :
    I.toSubexpLeaf.loss n = I.failure.failure n := rfl

/-- The leaf is literally the `FailureData` leaf, so no counting field is
read. -/
theorem toSubexpLeaf_eq_failure_leaf (I : Wave52L30Inputs) :
    I.toSubexpLeaf = I.failure.toSubexpLeaf := rfl

/-- **Forget the dead Wave-31 counting and Cantor data.**  Only the H.3
`failure` field survives. -/
noncomputable def ofWave31 (I : Wave31L30Inputs) : Wave52L30Inputs where
  failure := I.failure

/-- The forgetful map keeps the H.3 failure data. -/
theorem ofWave31_failure (I : Wave31L30Inputs) :
    (ofWave31 I).failure = I.failure := rfl

/-- **The Wave-31 leaf and the Wave-52 leaf are the same leaf.**  The
transport reads only `failure`; `counts` and `cantor` are dead. -/
theorem ofWave31_toSubexpLeaf (I : Wave31L30Inputs) :
    (ofWave31 I).toSubexpLeaf = I.toWave26L30Inputs.toSubexpLeaf := rfl

/-- **The leaf loss is unchanged by dropping the dead fields.** -/
theorem ofWave31_loss_eq (I : Wave31L30Inputs) (n : ℕ) :
    (ofWave31 I).toSubexpLeaf.loss n = I.failure.failure n := rfl

/-- The Wave-31 loss written through its own leaf. -/
theorem ofWave31_loss_eq_wave31 (I : Wave31L30Inputs) (n : ℕ) :
    (ofWave31 I).toSubexpLeaf.loss n =
      I.toWave26L30Inputs.toSubexpLeaf.loss n := rfl

end Wave52L30Inputs

/-! ## 2. The Wave-52 ledger -/

/-- **The Wave-52 ledger.**  It is the Wave-50 ledger with the L30 leaf taken
directly from `Wave52L30Inputs.toSubexpLeaf`; this is definitionally the same
leaf as `Wave31L30Inputs.toWave26L30Inputs.toSubexpLeaf`. -/
noncomputable def wave52Slots {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_finish : Wave47L27DefinedInputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave50L34Inputs K ι N χ)
    (p1 : SubexpPrepassInput) : C5LossSlots :=
  fullyDischargedSlots (paperCertificate line) l19.toL19FullCertificate
    (wave14L20_2Leaf l20_2) l20_4.toSubexpLeaf
    (wave14L21_2Leaf l21.toL21_2LeafData)
    (l27_finish.toWave45L27DefinedInputs.toWave41L27Inputs.toRatedLeaf)
    l30.toSubexpLeaf (l34.ratedLeaf line)
    (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget)
    (wave14P1Leaf p1)

/-- **The Wave-52 ledger is definitionally the Wave-50 ledger after the
forgetful L30 map.**  Only the dead fields are dropped. -/
theorem wave52Slots_ofWave31 {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_finish : Wave47L27DefinedInputs l27_data)
    (l30 : Wave31L30Inputs) (l34 : Wave50L34Inputs K ι N χ)
    (p1 : SubexpPrepassInput) :
    wave52Slots line l19 l20_2 l20_4 l21 l27_data l27_finish
        (Wave52L30Inputs.ofWave31 l30) l34 p1 =
      wave50Slots line l19 l20_2 l20_4 l21 l27_data l27_finish
        l30 l34 p1 := rfl

/-- The Wave-52 ledger, term by term.  The L30 term is the actual H.3 failure
probability. -/
theorem wave52Slots_total_eq {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_finish : Wave47L27DefinedInputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave50L34Inputs K ι N χ)
    (p1 : SubexpPrepassInput) (n : ℕ) :
    (wave52Slots line l19 l20_2 l20_4 l21 l27_data l27_finish
        l30 l34 p1).total n =
      (paperCertificate line).toInputs.loss n +
        (l19.toL19FullCertificate).toL19Inputs.poisson.loss n +
        (l19.toL19FullCertificate).toL19Inputs.zeroMode.loss n +
        (l19.toL19FullCertificate).toL19Inputs.thin.loss n +
        (wave14L20_2Leaf l20_2).loss n + l20_4.toSubexpLeaf.loss n +
        (wave14L21_2Leaf l21.toL21_2LeafData).loss n +
        (l27_finish.toWave45L27DefinedInputs.toWave41L27Inputs.toRatedLeaf).loss n +
        l30.toSubexpLeaf.loss n + (l34.ratedLeaf line).loss n +
        (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget).loss n +
        (wave14P1Leaf p1).loss n := by
  simpa only [wave52Slots] using
    fullyDischargedSlots_total_eq (paperCertificate line)
      l19.toL19FullCertificate (wave14L20_2Leaf l20_2) l20_4.toSubexpLeaf
      (wave14L21_2Leaf l21.toL21_2LeafData)
      (l27_finish.toWave45L27DefinedInputs.toWave41L27Inputs.toRatedLeaf)
      l30.toSubexpLeaf (l34.ratedLeaf line)
      (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget)
      (wave14P1Leaf p1) n

/-- **The Wave-52 L30 slot is exactly the H.3 failure probability.** -/
theorem wave52Slots_l30_loss_eq
    (l30 : Wave52L30Inputs) (n : ℕ) :
    l30.toSubexpLeaf.loss n = l30.failure.failure n := rfl

/-! ## 3. The Wave-52 combined residual record -/

/-- **The Wave-52 combined residual record.**

It is the Wave-50 record with the dead Wave-31 L30 counting/cost block replaced
by `Wave52L30Inputs`, which stores only the H.3 failure data.  The L34 block is
the faithful Wave-50 block (no `factorization`, `zeroFree`, `zeroStrip`,
`stark` or `cz`), and the L27 block remains the honest Wave-47 order-conductor
record. -/
structure PaperResidualFor52 (line : DirichletLZerosOnLine)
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
  /-- The honest Wave-47 corrected L27 block. -/
  l27_finish : Wave47L27DefinedInputs l27_data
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
  /-- Adapter: the concrete C5 loss is dominated by the Wave-52 ledger. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave52Slots line l19 l20_2 l20_4 l21 l27_data l27_finish
        l30 l34 p1).total n

namespace PaperResidualFor52

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **`PaperResidualFor50 → PaperResidualFor52`.**  Only the L30 block changes:
the dead Wave-31 counts and Cantor data are forgotten.  Every other field is
copied verbatim, and the ledger equality `wave52Slots_ofWave31` is `rfl`. -/
noncomputable def ofWave50 (I : PaperResidualFor50 line K ι N χ E D) :
    PaperResidualFor52 line K ι N χ E D where
  l19 := I.l19
  l20_2 := I.l20_2
  l20_4 := I.l20_4
  l21 := I.l21
  l27_data := I.l27_data
  l27_finish := I.l27_finish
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
    simpa only [wave52Slots_ofWave31] using I.loss_le n hN

/-- The transport changes only the L30 block. -/
theorem ofWave50_l30 (I : PaperResidualFor50 line K ι N χ E D) :
    (ofWave50 I).l30 = Wave52L30Inputs.ofWave31 I.l30 := rfl

/-- **The L30 leaf is unchanged by the transport.**  Both sides are
`I.l30.failure.toSubexpLeaf`. -/
theorem ofWave50_l30_leaf_eq (I : PaperResidualFor50 line K ι N χ E D) :
    (ofWave50 I).l30.toSubexpLeaf = I.l30.toWave26L30Inputs.toSubexpLeaf := rfl

/-- **The L30 loss is unchanged: it is still exactly `failure`.** -/
theorem ofWave50_l30_loss_eq (I : PaperResidualFor50 line K ι N χ E D) (n : ℕ) :
    (ofWave50 I).l30.toSubexpLeaf.loss n = I.l30.failure.failure n := rfl

/-- **`PaperResidualFor52 → FullyDischargedInputs` directly.**  The L30 leaf is
the H.3 failure leaf; the L27 and L34 leaves are the honest Wave-50 leaves.  No
vacuous parent record is used. -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor52 line K ι N χ E D) : FullyDischargedInputs E D where
  l18_4 := paperCertificate line
  l19 := I.l19.toL19FullCertificate
  l20_2 := wave14L20_2Leaf I.l20_2
  l20_4 := I.l20_4.toSubexpLeaf
  l21_2 := wave14L21_2Leaf I.l21.toL21_2LeafData
  l27_1 := I.l27_finish.toWave45L27DefinedInputs.toWave41L27Inputs.toRatedLeaf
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
    simpa only [wave52Slots] using I.loss_le n hN

/-- The direct transport keeps the H.3 failure leaf as the L30 slot. -/
theorem toFullyDischargedInputs_l30
    (I : PaperResidualFor52 line K ι N χ E D) :
    I.toFullyDischargedInputs.l30 = I.l30.toSubexpLeaf := rfl

/-- **The L30 slot of the fully discharged inputs is exactly `failure`.** -/
theorem toFullyDischargedInputs_l30_loss_eq
    (I : PaperResidualFor52 line K ι N χ E D) (n : ℕ) :
    I.toFullyDischargedInputs.l30.loss n = I.l30.failure.failure n := rfl

/-- **The Wave-50 and Wave-52 fully discharged L30 leaves coincide.** -/
theorem ofWave50_toFullyDischargedInputs_l30_eq
    (I : PaperResidualFor50 line K ι N χ E D) :
    (ofWave50 I).toFullyDischargedInputs.l30 = I.toFullyDischargedInputs.l30 := rfl

/-- The direct transport keeps the Wave-50 L34 leaf. -/
theorem toFullyDischargedInputs_l34
    (I : PaperResidualFor52 line K ι N χ E D) :
    I.toFullyDischargedInputs.l34 = I.l34.ratedLeaf line := rfl

/-- The direct transport keeps the honest Wave-47 L27 leaf. -/
theorem toFullyDischargedInputs_l27
    (I : PaperResidualFor52 line K ι N χ E D) :
    I.toFullyDischargedInputs.l27_1 =
      I.l27_finish.toWave45L27DefinedInputs.toWave41L27Inputs.toRatedLeaf := rfl

/-- The L34 loss of the record is exactly the actual probe miss. -/
theorem l34_loss_eq (I : PaperResidualFor52 line K ι N χ E D) (n : ℕ) :
    (I.l34.ratedLeaf line).loss n = I.l34.actualMiss n :=
  I.l34.ratedLeaf_loss_eq line n

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor52 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

/-- The honest class-number residual is still the corrected
`OrderTreeResiduals`. -/
def l27_residuals (I : PaperResidualFor52 line K ι N χ E D) :
    OrderTreeResiduals :=
  I.l27_finish.residuals

/-- The conductor residual is still the genuine order-conductor statement. -/
theorem l27_residuals_conductor
    (I : PaperResidualFor52 line K ι N χ E D) :
    ConductorProductResidual I.l27_finish.residuals.classNumber
      I.l27_finish.residuals.weight I.l27_finish.residuals.L1 :=
  I.l27_finish.residuals.conductor

/-- Siegel's lower bound, unchanged. -/
def l27_residuals_siegel (I : PaperResidualFor52 line K ι N χ E D) :
    SiegelLowerResidual I.l27_finish.residuals.L1 :=
  I.l27_finish.residuals.siegel

/-- **The retained effective Chebotarev residual `cheb`.** -/
theorem l34_cheb (I : PaperResidualFor52 line K ι N χ E D) :
    ChebotarevResidualInput 1 I.l34.cZ (cutoff (chosenT I.l34.discLog))
      I.l34.degree I.l34.count I.l34.liX I.l34.liBeta0 :=
  I.l34.cheb

/-- **The retained range data is exactly the three explicit facts.** -/
theorem l34_range_residual (I : PaperResidualFor52 line K ι N χ E D) :
    (∀ n, 0 < I.l34.degree n) ∧
      (∀ n, I.l34.degree n ≤ I.l34.discLog n) ∧
      (∀ n, Real.exp 1 ≤ I.l34.discLog n) :=
  ⟨I.l34.degree_pos, I.l34.rangeData.degree_le_discLog,
    I.l34.rangeData.discLog_ge_exp_one⟩

/-- The `T⁶` range input is derived, not assumed. -/
theorem l34_range (I : PaperResidualFor52 line K ι N χ E D) :
    ChebotarevT6RangeInput 1 (chosenT I.l34.discLog) I.l34.degree I.l34.discLog :=
  I.l34.toRange

end PaperResidualFor52

/-! ## 4. The Wave-52 endpoint -/

/-- **The schedule-indexed form of the Wave-52 record.** -/
abbrev PaperResidualFor52Schedule (line : DirichletLZerosOnLine)
    (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i))
    (E : ∀ _s n, 3 ≤ n → HardEpochData n) (D : ℝ)
    (s : BalancedRationalSchedule) :=
  PaperResidualFor52 line K ι N χ (E s) D

/-- **Wave-52 paper endpoint.**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`,
every balanced-schedule epoch family `E` carrying a `PaperResidualFor52` record,
the kernel driver outputs a permutation of `n.primeFactorsList` with expected
serialized bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

The record is built directly from `FullyDischargedInputs`; it does not pass
through the Wave-49 record (whose `factorization` field is false) or through
the Wave-31 L30 counting block (whose analytic fields are dead). -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave52Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor52 line K ι N χ (E s) D) →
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

/-- The field names of the Wave-52 L30 block.  There is exactly one field. -/
def wave52L30FieldNames : List String :=
  ["failure"]

theorem wave52L30FieldNames_length : wave52L30FieldNames.length = 1 := rfl

/-- **The Wave-52 L30 block has no counting, growth, constant or Cantor
field.** -/
theorem wave52_L30_dead_fields_absent :
    wave52L30FieldNames.all
        (fun s => decide (s ≠ "hbuchstab" ∧ s ≠ "hparity" ∧
          s ≠ "short_interval" ∧ s ≠ "growth" ∧ s ≠ "A" ∧ s ≠ "B" ∧
          s ≠ "c" ∧ s ≠ "C" ∧ s ≠ "cantor" ∧ s ≠ "counts")) = true := by
  decide

/-- **The Wave-52 L30 block stores exactly the H.3 failure data.** -/
theorem wave52_L30_only_failure :
    wave52L30FieldNames = ["failure"] := rfl

/-- The exact residual list of `PaperResidualFor52`: the Wave-50 list with the
dead `hbuchstab` and `hparity` entries removed.  `short_interval` was already a
theorem of the Wave-31 record, not a residual field. -/
def wave52RemainingFieldNames : List String :=
  ["zetaRH", "localCount",
   "conductorProduct", "siegelLower", "θ", "θ_pos",
   "kappa_le", "central_trace", "p_prime", "waterhouse_model",
   "orderCount_dominates_raw", "fiber", "p_ge_four",
   "hasseSupport",
   "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
   "budgetArithmetic",
   "cheb", "degree_pos", "degree_le_discLog", "discLog_ge_exp_one",
   "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"]

/-- The exact list, displayed. -/
theorem wave52RemainingFieldNames_exact :
    wave52RemainingFieldNames =
      ["zetaRH", "localCount",
       "conductorProduct", "siegelLower", "θ", "θ_pos",
       "kappa_le", "central_trace", "p_prime", "waterhouse_model",
       "orderCount_dominates_raw", "fiber", "p_ge_four",
       "hasseSupport",
       "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
       "budgetArithmetic",
       "cheb", "degree_pos", "degree_le_discLog", "discLog_ge_exp_one",
       "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"] :=
  rfl

theorem wave52RemainingFieldNames_length : wave52RemainingFieldNames.length = 34 :=
  rfl

/-- **The Wave-52 list is exactly the Wave-50 list with the two dead L30
analytic entries removed.** -/
theorem wave52RemainingFieldNames_eq_wave50_filter :
    wave52RemainingFieldNames =
      Cogentic.RandomizedL34NoZeroFree.wave50RemainingFieldNames.filter
        (fun s => decide (s ≠ "hbuchstab" ∧ s ≠ "hparity")) := by
  rw [Cogentic.RandomizedL34NoZeroFree.wave50RemainingFieldNames_exact]
  rfl

/-- **`hbuchstab` is gone from the Wave-52 residual list.** -/
theorem wave52_no_hbuchstab_residual :
    wave52RemainingFieldNames.contains "hbuchstab" = false := by
  decide

/-- **`hparity` is gone from the Wave-52 residual list.** -/
theorem wave52_no_hparity_residual :
    wave52RemainingFieldNames.contains "hparity" = false := by
  decide

/-- **`short_interval` was never a Wave-52 residual entry.** -/
theorem wave52_no_shortInterval_residual :
    wave52RemainingFieldNames.contains "short_interval" = false := by
  decide

/-- **None of the dead counting fields survives in the residual list.** -/
theorem wave52_no_dead_counting_residuals :
    wave52RemainingFieldNames.contains "growth" = false ∧
      wave52RemainingFieldNames.contains "A" = false ∧
      wave52RemainingFieldNames.contains "B" = false ∧
      wave52RemainingFieldNames.contains "c" = false ∧
      wave52RemainingFieldNames.contains "C" = false :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **The genuine L30 content is exactly the H.3 failure.** -/
theorem wave52_l30_residual :
    wave52RemainingFieldNames.all
        (fun s => decide (s ≠ "hbuchstab" ∧ s ≠ "hparity" ∧
          s ≠ "short_interval")) = true := by
  decide

/-- **The L34 residuals survive.** -/
theorem wave52_l34_residuals :
    wave52RemainingFieldNames.contains "cheb" = true ∧
      wave52RemainingFieldNames.contains "degree_pos" = true ∧
      wave52RemainingFieldNames.contains "degree_le_discLog" = true ∧
      wave52RemainingFieldNames.contains "discLog_ge_exp_one" = true :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- **The honest L27 side is unchanged.** -/
theorem wave52_honest_l27_residuals :
    wave52RemainingFieldNames.contains "conductorProduct" = true ∧
      wave52RemainingFieldNames.contains "siegelLower" = true ∧
      wave52RemainingFieldNames.contains "hasseSupport" = true :=
  ⟨by decide, by decide, by decide⟩

/-- **Every Wave-50 residual other than `hbuchstab` and `hparity` survives.** -/
theorem wave52_contains_wave50_except_l30_counts :
    (Cogentic.RandomizedL34NoZeroFree.wave50RemainingFieldNames.filter
        (fun s => decide (s ≠ "hbuchstab" ∧ s ≠ "hparity"))).all
      (fun s => wave52RemainingFieldNames.contains s) = true := by
  rw [Cogentic.RandomizedL34NoZeroFree.wave50RemainingFieldNames_exact]
  decide

/-- The field names of `PaperResidualFor52` itself.  The L30 field remains, but
it is the one-field Wave-52 block. -/
def wave52FieldNames : List String :=
  ["l19", "l20_2", "l20_4", "l21", "l27_data", "l27_finish",
   "l30", "l34", "p1", "c1", "c2", "c3", "c4", "concrete", "concrete_eq",
   "c5Data", "loss_le"]

theorem wave52FieldNames_length : wave52FieldNames.length = 17 := rfl

/-- **The L30 field of the record carries only failure.** -/
theorem wave52_l30_field_is_failure :
    wave52FieldNames.contains "l30" = true ∧
      wave52L30FieldNames = ["failure"] :=
  ⟨by decide, rfl⟩

end Cogentic.RandomizedL30DeadFields

/-! ## Axiom audit -/

#print axioms Cogentic.RandomizedL30DeadFields.Wave52L30Inputs.toSubexpLeaf
#print axioms Cogentic.RandomizedL30DeadFields.Wave52L30Inputs.loss_eq
#print axioms Cogentic.RandomizedL30DeadFields.Wave52L30Inputs.ofWave31
#print axioms Cogentic.RandomizedL30DeadFields.Wave52L30Inputs.ofWave31_toSubexpLeaf
#print axioms Cogentic.RandomizedL30DeadFields.Wave52L30Inputs.ofWave31_loss_eq
#print axioms Cogentic.RandomizedL30DeadFields.wave52Slots
#print axioms Cogentic.RandomizedL30DeadFields.wave52Slots_ofWave31
#print axioms Cogentic.RandomizedL30DeadFields.wave52Slots_total_eq
#print axioms Cogentic.RandomizedL30DeadFields.wave52Slots_l30_loss_eq
#print axioms Cogentic.RandomizedL30DeadFields.PaperResidualFor52.ofWave50
#print axioms Cogentic.RandomizedL30DeadFields.PaperResidualFor52.ofWave50_l30
#print axioms Cogentic.RandomizedL30DeadFields.PaperResidualFor52.ofWave50_l30_leaf_eq
#print axioms Cogentic.RandomizedL30DeadFields.PaperResidualFor52.ofWave50_l30_loss_eq
#print axioms Cogentic.RandomizedL30DeadFields.PaperResidualFor52.toFullyDischargedInputs
#print axioms Cogentic.RandomizedL30DeadFields.PaperResidualFor52.toFullyDischargedInputs_l30
#print axioms Cogentic.RandomizedL30DeadFields.PaperResidualFor52.toFullyDischargedInputs_l30_loss_eq
#print axioms Cogentic.RandomizedL30DeadFields.PaperResidualFor52.ofWave50_toFullyDischargedInputs_l30_eq
#print axioms Cogentic.RandomizedL30DeadFields.PaperResidualFor52.toFullyDischargedInputs_l34
#print axioms Cogentic.RandomizedL30DeadFields.PaperResidualFor52.toFullyDischargedInputs_l27
#print axioms Cogentic.RandomizedL30DeadFields.PaperResidualFor52.l34_loss_eq
#print axioms Cogentic.RandomizedL30DeadFields.PaperResidualFor52.nonempty_fullyDischargedInputs
#print axioms Cogentic.RandomizedL30DeadFields.PaperResidualFor52.l34_cheb
#print axioms Cogentic.RandomizedL30DeadFields.PaperResidualFor52.l34_range_residual
#print axioms Cogentic.RandomizedL30DeadFields.PaperResidualFor52.l34_range
#print axioms Cogentic.RandomizedL30DeadFields.serialized_assembled_balancedEnvelopeInfimum_from_wave52Inputs
#print axioms Cogentic.RandomizedL30DeadFields.wave52L30FieldNames_length
#print axioms Cogentic.RandomizedL30DeadFields.wave52_L30_dead_fields_absent
#print axioms Cogentic.RandomizedL30DeadFields.wave52_L30_only_failure
#print axioms Cogentic.RandomizedL30DeadFields.wave52RemainingFieldNames_exact
#print axioms Cogentic.RandomizedL30DeadFields.wave52RemainingFieldNames_length
#print axioms Cogentic.RandomizedL30DeadFields.wave52RemainingFieldNames_eq_wave50_filter
#print axioms Cogentic.RandomizedL30DeadFields.wave52_no_hbuchstab_residual
#print axioms Cogentic.RandomizedL30DeadFields.wave52_no_hparity_residual
#print axioms Cogentic.RandomizedL30DeadFields.wave52_no_shortInterval_residual
#print axioms Cogentic.RandomizedL30DeadFields.wave52_no_dead_counting_residuals
#print axioms Cogentic.RandomizedL30DeadFields.wave52_l30_residual
#print axioms Cogentic.RandomizedL30DeadFields.wave52_l34_residuals
#print axioms Cogentic.RandomizedL30DeadFields.wave52_honest_l27_residuals
#print axioms Cogentic.RandomizedL30DeadFields.wave52_contains_wave50_except_l30_counts
#print axioms Cogentic.RandomizedL30DeadFields.wave52FieldNames_length
#print axioms Cogentic.RandomizedL30DeadFields.wave52_l30_field_is_failure
