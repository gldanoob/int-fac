import Cogentic.RandomizedPaperEndpointWave58
import Cogentic.RandomizedL19L20Dead
import Cogentic.RandomizedL19L20FromEpoch
import Cogentic.RandomizedL19ConcreteAssembly
import Cogentic.RandomizedL20_2SourceWitness
import Cogentic.RandomizedL20_4SourceWitness

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# Wave 63: can the L19 / L20.2 / L20.4 leaves be *derived* from the epoch?

The Wave-58 record `PaperResidualFor58` stores three analytic bundles

```
l19   : Wave15L19Inputs           -- Poisson/energy, zero mode, thin lattice
l20_2 : SaddleConcentrationSource  -- finite-cell concentration
l20_4 : Wave14L20_4Source          -- child-root-conditioned two-point data
```

which the ledger reads as **five live leaves**

```
l19_4 l19_5 l19_6 : SubexpLeaf   (from l19.toL19FullCertificate.toL19Inputs.leaves)
l20_2             : ConcentrationLeaf (wave14L20_2Leaf)
l20_4             : SubexpLeaf   (l20_4.toSubexpLeaf)
```

through `wave58Slots` / `fullyDischargedSlots`, and the endpoint reads their
`paper` fields through `PaperAnalyticAssumptions` and
`epochAnalyticInputs_of_paperAssumptions`.

## Verdict

The five leaves are **not functions of the concrete epoch**.  The epoch record
`ConcreteEpochData` carries public coins, the hidden label type, the ideal and
actual sample laws, the solver, the finite public-output universe and the ten
stage costs `S0`–`S9`; it contains no Poisson lattice, no smooth-number cell and
no two-point pool.  `RandomizedL19L20FromEpoch` proves the stronger statement
that the epoch projection has non-trivial fibres in each bundle coordinate.  We
transport that to the *leaves*: on the fibre over any epoch there are two
epoch/analytic bundles whose five-leaf tuple differs (§4,
`leafTuple_not_epoch_determined`), hence no function of the epoch reproduces the
leaves (`no_uniform_leaf_derivation`).

The exact use sites are:

* `PaperAnalyticAssumptions.l19_4`, `.l19_5`, `.l19_6`, `.l20_2`, `.l20_4`,
  consumed by `PaperAnalyticAssumptions.slots` and `toC5Inputs`, i.e. by
  `epochAnalyticInputs_of_paperAssumptions`;
* the record fields `PaperResidualFor58.l19 / .l20_2 / .l20_4` and their leaf
  projections inside `wave58Slots`.

The smallest missing data are exactly the three bundles, packaged as
`RandomizedL19L20FromEpoch.AnalyticResidual`: one `Wave15L19Inputs`, one
`SaddleConcentrationSource`, one `Wave14L20_4Source`.  The tree *does* contain
concrete inhabitants of the first two (`wave15L19Concrete`, `source`) and of the
third once one `L21_2Inputs` is supplied (`l20_4OfElliptic`); but those
inhabitants are independent of the epoch and do not reproduce its data.

## What this file proves

Because the leaves cannot be derived, we build the Wave-63 record at the leaf
level (`PaperResidualFor63`), exactly as Wave 56 did for Wave 55, and prove that
the reduction is loss-preserving:

* `wave63Slots` and `wave63Slots_total_eq`: the twelve-slot ledger;
* `wave63Slots_ofWave58`: the Wave-63 ledger at `ofWave58 I` **is** the Wave-58
  ledger (definitional, `fullyDischargedSlots_eq_leafSlots`);
* `toPaperAnalyticAssumptions` / `toPaperEndpointInputs`: the endpoint record;
* `toFullyDischargedInputs` (given the L19 certificate whose leaves are the
  record's) and `ofWave58_toFullyDischargedInputs` (where the three leaf
  identifications are `rfl`);
* `serialized_assembled_balancedEnvelopeInfimum_from_wave63Inputs` and
  `wave58_endpoint_via_wave63`;
* `wave63RemainingFieldNames`: the Wave-58 list with `l19` split into
  `l19_4`, `l19_5`, `l19_6` (31 entries).

No `sorry`, `admit`, `axiom`, or `native_decide` is used, and no loss, mass,
probability or error is set to zero.
-/

noncomputable section

namespace Cogentic.RandomizedL19L20Derived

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
open Cogentic.RandomizedL19SecondMoment
open Cogentic.RandomizedL19Poisson
open Cogentic.RandomizedL19ConcreteAssembly
open Cogentic.RandomizedL19ZeroModeConcrete
open Cogentic.RandomizedL20_2
open Cogentic.RandomizedL20_2Sub
open Cogentic.RandomizedL20_2ConcentrationLeaf
open Cogentic.RandomizedL20_2SourceWitness
open Cogentic.RandomizedL20_4PairAlt
open Cogentic.RandomizedL20_4LeafAssembly
open Cogentic.RandomizedL20_4SourceWitness
open Cogentic.RandomizedL21_2
open Cogentic.RandomizedL30DeadFields
open Cogentic.RandomizedL30
open Cogentic.RandomizedL34
open Cogentic.RandomizedOneThirdAsymptotic
open Cogentic.RandomizedP1Prepass
open Cogentic.RandomizedPaperEndpoint
open Cogentic.RandomizedPaperEndpointDischarged
open Cogentic.RandomizedPaperEndpointFullyDischarged
open Cogentic.RandomizedPaperEndpointWave14
open Cogentic.RandomizedPaperEndpointWave15
open Cogentic.RandomizedPaperEndpointWave24
open Cogentic.RandomizedPaperEndpointWave27
open Cogentic.RandomizedPaperEndpointWave41
open Cogentic.RandomizedPaperEndpointWave55
open Cogentic.RandomizedPaperEndpointWave57
open Cogentic.RandomizedPaperEndpointWave58
open Cogentic.RandomizedPaperLeafStatements
open Cogentic.RandomizedPaperL18_4
open Cogentic.RandomizedPreprocessing
open Cogentic.RandomizedSerializedDriver
open Cogentic.RandomizedUniversalSchedule
open Cogentic.RandomizedL19L20Dead
open Cogentic.RandomizedL19L20FromEpoch

universe u v

/-! ## 1. The leaf projections

The five live leaves of a Wave-58 record are the projections below.  The L19
bundle contributes three `SubexpLeaf`s, the L20.2 source one `ConcentrationLeaf`,
the L20.4 source one `SubexpLeaf`. -/

/-- The L19.4 leaf of an L19 bundle. -/
noncomputable def leaf4Of (C : Wave15L19Inputs) : SubexpLeaf :=
  C.toL19FullCertificate.toL19Inputs.leaves.l19_4

/-- The L19.5 leaf of an L19 bundle. -/
noncomputable def leaf5Of (C : Wave15L19Inputs) : SubexpLeaf :=
  C.toL19FullCertificate.toL19Inputs.leaves.l19_5

/-- The L19.6 leaf of an L19 bundle. -/
noncomputable def leaf6Of (C : Wave15L19Inputs) : SubexpLeaf :=
  C.toL19FullCertificate.toL19Inputs.leaves.l19_6

/-- The L20.2 leaf of a concentration source. -/
noncomputable def leaf20_2Of (S : SaddleConcentrationSource) : ConcentrationLeaf :=
  wave14L20_2Leaf S

/-- The L20.4 leaf of a two-point source. -/
noncomputable def leaf20_4Of (S : Wave14L20_4Source) : SubexpLeaf :=
  S.toSubexpLeaf

/-- The five-leaf tuple of the Wave-58 record. -/
abbrev LeafTuple : Type :=
  SubexpLeaf × SubexpLeaf × SubexpLeaf × ConcentrationLeaf × SubexpLeaf

/-- The five leaves of an epoch/analytic bundle. -/
noncomputable def leafTuple (A : EpochAnalytic) : LeafTuple :=
  (leaf4Of A.l19, leaf5Of A.l19, leaf6Of A.l19,
    leaf20_2Of A.l20_2, leaf20_4Of A.l20_4)

/-! ## 2. The Wave-63 record at the five leaves -/

/-- **The Wave-63 ledger.**  It is `leafSlots` at the Wave-58 record's five
leaves and the eight unchanged leaves.  No certificate field is read. -/
noncomputable def wave63Slots (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19_4 l19_5 l19_6 : SubexpLeaf) (l20_2 : ConcentrationLeaf)
    (l20_4 : SubexpLeaf) (l21 : Wave27L21Inputs)
    (l27_data : L27_1SupportInputs) (l27_core : Wave58L27Inputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) : C5LossSlots :=
  leafSlots (paperCertificate line).toInputs.toSubexpLeaf l19_4 l19_5 l19_6
    l20_2 l20_4 (wave14L21_2Leaf l21.toL21_2LeafData) l27_core.toRatedLeaf
    l30.toSubexpLeaf (l34.ratedLeaf line)
    (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget) (wave14P1Leaf p1)

/-- **The Wave-63 ledger, term by term.**  Every one of the five replaced slots
is literally the stored leaf loss. -/
theorem wave63Slots_total_eq (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19_4 l19_5 l19_6 : SubexpLeaf) (l20_2 : ConcentrationLeaf)
    (l20_4 : SubexpLeaf) (l21 : Wave27L21Inputs)
    (l27_data : L27_1SupportInputs) (l27_core : Wave58L27Inputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) (n : ℕ) :
    (wave63Slots line l19_4 l19_5 l19_6 l20_2 l20_4 l21 l27_data l27_core
        l30 l34 p1).total n =
      (paperCertificate line).toInputs.loss n +
        l19_4.loss n + l19_5.loss n + l19_6.loss n +
        l20_2.loss n + l20_4.loss n +
        (wave14L21_2Leaf l21.toL21_2LeafData).loss n +
        l27_core.toRatedLeaf.loss n + l30.toSubexpLeaf.loss n +
        (l34.ratedLeaf line).loss n +
        (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget).loss n +
        (wave14P1Leaf p1).loss n := by
  rw [wave63Slots, leafSlots_total_eq]
  rfl

/-- **The Wave-63 residual record.**

The three bundles of `PaperResidualFor58` are replaced by their five live
leaves; every other field (`l21`, `l27_data`, `l27_core`, `l30`, `l34`, `p1`,
C1–C4, `concrete`, `concrete_eq`, `c5Data`, `loss_le`) is kept verbatim. -/
structure PaperResidualFor63 (line : DirichletLZerosOnLine)
    (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i))
    (E : ∀ n, 3 ≤ n → HardEpochData n) (D : ℝ) where
  /-- L19.4: the Poisson quotient leaf. -/
  l19_4 : SubexpLeaf
  /-- L19.5: the ideal zero-mode leaf. -/
  l19_5 : SubexpLeaf
  /-- L19.6: the thin-pair leaf. -/
  l19_6 : SubexpLeaf
  /-- L20.2: interior concentration, as its `ConcentrationLeaf`. -/
  l20_2 : ConcentrationLeaf
  /-- L20.4: the child-root-conditioned two-point leaf. -/
  l20_4 : SubexpLeaf
  /-- The L21.2 analytic input. -/
  l21 : Wave27L21Inputs
  /-- The parent L27.1 ECM data. -/
  l27_data : L27_1SupportInputs
  /-- L27 with the conductor residual decomposed into order Picard data. -/
  l27_core : Wave58L27Inputs l27_data
  /-- L30 with only the H.3 failure data. -/
  l30 : Wave52L30Inputs
  /-- L34 specialised to the conductor-3 case. -/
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
  /-- Adapter: the concrete C5 loss is dominated by the Wave-63 leaf ledger. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave63Slots line l19_4 l19_5 l19_6 l20_2 l20_4 l21 l27_data
        l27_core l30 l34 p1).total n

namespace PaperResidualFor63

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **The twelve-leaf paper record of a Wave-63 record.** -/
noncomputable def toPaperAnalyticAssumptions
    (I : PaperResidualFor63 line K ι N χ E D) : PaperAnalyticAssumptions E D where
  l18_4 := (paperCertificate line).toInputs.toSubexpLeaf
  l19_4 := I.l19_4
  l19_5 := I.l19_5
  l19_6 := I.l19_6
  l20_2 := I.l20_2
  l20_4 := I.l20_4
  l21_2 := wave14L21_2Leaf I.l21.toL21_2LeafData
  l27_1 := I.l27_core.toRatedLeaf
  l30 := I.l30.toSubexpLeaf
  l34 := I.l34.ratedLeaf line
  l4_l25_l36 := wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget
  p1 := wave14P1Leaf I.p1

/-- **The paper ledger is the Wave-63 ledger.** -/
theorem toPaperAnalyticAssumptions_slots
    (I : PaperResidualFor63 line K ι N χ E D) :
    I.toPaperAnalyticAssumptions.slots =
      wave63Slots line I.l19_4 I.l19_5 I.l19_6 I.l20_2 I.l20_4 I.l21
        I.l27_data I.l27_core I.l30 I.l34 I.p1 := by
  funext k n
  cases k <;> rfl

/-- **The `hitMass` bridge, proved from the C5 certificate and `loss_le`.** -/
theorem hitMass_of_inputs (I : PaperResidualFor63 line K ι N χ E D) :
    ∀ n (hN : 3 ≤ n), HardInput n →
      (1 / 4 : ℝ) - I.toPaperAnalyticAssumptions.slots.total n ≤
        ((E n hN).ideal.toOuterMeasure
          {x | observe (E n hN).trace x ∈ (E n hN).good}).toReal := by
  intro n hN _
  have hledger :
      c5TotalLoss hN (I.concrete n hN) (I.c5Data.toC5 n hN) ≤
        I.toPaperAnalyticAssumptions.slots.total n := by
    rw [I.toPaperAnalyticAssumptions_slots]
    exact I.loss_le n hN
  have hquarter : (1 / 4 : ℝ) - I.toPaperAnalyticAssumptions.slots.total n ≤
      (1 / 4 : ℝ) - c5TotalLoss hN (I.concrete n hN) (I.c5Data.toC5 n hN) := by
    linarith only [hledger]
  have hc5 := @C5FullInputs.hitMass_of_inputs n (I.concrete n hN)
    (sampleFintype hN (I.concrete n hN)) (I.c5Data.toC5 n hN)
  rw [I.concrete_eq n hN]
  exact hquarter.trans hc5

/-- **`PaperEndpointInputs` from the Wave-63 record directly.** -/
noncomputable def toPaperEndpointInputs
    (I : PaperResidualFor63 line K ι N χ E D) : PaperEndpointInputs E D where
  paper := I.toPaperAnalyticAssumptions
  c1 := I.c1
  c2 := I.c2
  c3 := I.c3
  c4 := I.c4
  hitMass := I.hitMass_of_inputs

/-- The paper record of the endpoint is the twelve-leaf record. -/
theorem toPaperEndpointInputs_paper_slots
    (I : PaperResidualFor63 line K ι N χ E D) :
    I.toPaperEndpointInputs.paper.slots =
      wave63Slots line I.l19_4 I.l19_5 I.l19_6 I.l20_2 I.l20_4 I.l21
        I.l27_data I.l27_core I.l30 I.l34 I.p1 :=
  I.toPaperAnalyticAssumptions_slots

/-- The record is nonempty as a `PaperEndpointInputs`. -/
theorem nonempty_paperEndpointInputs
    (I : PaperResidualFor63 line K ι N χ E D) :
    Nonempty (PaperEndpointInputs E D) :=
  ⟨I.toPaperEndpointInputs⟩

/-- The Wave-63 paper ledger's L19.4 slot is the stored leaf loss. -/
theorem slots_l19_4_eq (I : PaperResidualFor63 line K ι N χ E D) (n : ℕ) :
    I.toPaperAnalyticAssumptions.slots .poissonQuotient n = I.l19_4.loss n := rfl

/-- The Wave-63 paper ledger's L19.5 slot is the stored leaf loss. -/
theorem slots_l19_5_eq (I : PaperResidualFor63 line K ι N χ E D) (n : ℕ) :
    I.toPaperAnalyticAssumptions.slots .idealZeroMode n = I.l19_5.loss n := rfl

/-- The Wave-63 paper ledger's L19.6 slot is the stored leaf loss. -/
theorem slots_l19_6_eq (I : PaperResidualFor63 line K ι N χ E D) (n : ℕ) :
    I.toPaperAnalyticAssumptions.slots .thinPairs n = I.l19_6.loss n := rfl

/-- The Wave-63 paper ledger's L20.2 slot is the stored leaf loss. -/
theorem slots_l20_2_eq (I : PaperResidualFor63 line K ι N χ E D) (n : ℕ) :
    I.toPaperAnalyticAssumptions.slots .interiorConcentration n = I.l20_2.loss n :=
  rfl

/-- The Wave-63 paper ledger's L20.4 slot is the stored leaf loss. -/
theorem slots_l20_4_eq (I : PaperResidualFor63 line K ι N χ E D) (n : ℕ) :
    I.toPaperAnalyticAssumptions.slots .topChildLaw n = I.l20_4.loss n := rfl

/-- **The live C5 bounds of the five leaves**, each closed by the leaf's `paper`
field (`SubexpLeaf.slot` / `ConcentrationLeaf.slot`). -/
theorem live_slot_bounds (I : PaperResidualFor63 line K ι N χ E D) :
    (∀ᶠ n : ℕ in atTop,
        I.toPaperAnalyticAssumptions.slots .poissonQuotient n ≤
          exp (-(2 : ℝ) * scale n)) ∧
      (∀ᶠ n : ℕ in atTop,
        I.toPaperAnalyticAssumptions.slots .idealZeroMode n ≤
          exp (-(2 : ℝ) * scale n)) ∧
      (∀ᶠ n : ℕ in atTop,
        I.toPaperAnalyticAssumptions.slots .thinPairs n ≤
          exp (-(2 : ℝ) * scale n)) ∧
      (∀ᶠ n : ℕ in atTop,
        I.toPaperAnalyticAssumptions.slots .interiorConcentration n ≤
          exp (-(2 : ℝ) * scale n)) ∧
      (∀ᶠ n : ℕ in atTop,
        I.toPaperAnalyticAssumptions.slots .topChildLaw n ≤
          exp (-(2 : ℝ) * scale n)) :=
  ⟨I.toPaperAnalyticAssumptions.slot_le .poissonQuotient,
    I.toPaperAnalyticAssumptions.slot_le .idealZeroMode,
    I.toPaperAnalyticAssumptions.slot_le .thinPairs,
    I.toPaperAnalyticAssumptions.slot_le .interiorConcentration,
    I.toPaperAnalyticAssumptions.slot_le .topChildLaw⟩

end PaperResidualFor63

/-! ## 3. Transport from Wave 58: the ledger is unchanged -/

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **The Wave-63 ledger at the five leaves of a Wave-58 record is the Wave-58
ledger.**  This is `fullyDischargedSlots_eq_leafSlots` at the Wave-58 data. -/
theorem wave63Slots_at_leaves_eq
    (I : PaperResidualFor58 line K ι N χ E D) :
    wave63Slots line (leaf4Of I.l19) (leaf5Of I.l19) (leaf6Of I.l19)
        (leaf20_2Of I.l20_2) (leaf20_4Of I.l20_4) I.l21
        I.l27_data I.l27_core I.l30 I.l34 I.p1 =
      wave58Slots line I.l19 I.l20_2 I.l20_4 I.l21 I.l27_data I.l27_core
        I.l30 I.l34 I.p1 := by
  have h := fullyDischargedSlots_eq_leafSlots (paperCertificate line)
    I.l19.toL19FullCertificate (wave14L20_2Leaf I.l20_2) I.l20_4.toSubexpLeaf
    (wave14L21_2Leaf I.l21.toL21_2LeafData) I.l27_core.toRatedLeaf
    I.l30.toSubexpLeaf (I.l34.ratedLeaf line)
    (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget) (wave14P1Leaf I.p1)
  simpa only [wave63Slots, wave58Slots, leaf4Of, leaf5Of, leaf6Of,
    leaf20_2Of, leaf20_4Of] using h.symm

/-- **Every Wave-58 record yields a Wave-63 record.**  The three bundles are
replaced by their five leaves; no loss changes. -/
noncomputable def ofWave58
    (I : PaperResidualFor58 line K ι N χ E D) :
    PaperResidualFor63 line K ι N χ E D where
  l19_4 := leaf4Of I.l19
  l19_5 := leaf5Of I.l19
  l19_6 := leaf6Of I.l19
  l20_2 := leaf20_2Of I.l20_2
  l20_4 := leaf20_4Of I.l20_4
  l21 := I.l21
  l27_data := I.l27_data
  l27_core := I.l27_core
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
    rw [wave63Slots_at_leaves_eq I]
    exact I.loss_le n hN

/-- The Wave-63 L19.4 leaf is the Wave-58 L19.4 leaf. -/
theorem ofWave58_l19_4
    (I : PaperResidualFor58 line K ι N χ E D) :
    (ofWave58 I).l19_4 = leaf4Of I.l19 := rfl

/-- The Wave-63 L19.5 leaf is the Wave-58 L19.5 leaf. -/
theorem ofWave58_l19_5
    (I : PaperResidualFor58 line K ι N χ E D) :
    (ofWave58 I).l19_5 = leaf5Of I.l19 := rfl

/-- The Wave-63 L19.6 leaf is the Wave-58 L19.6 leaf. -/
theorem ofWave58_l19_6
    (I : PaperResidualFor58 line K ι N χ E D) :
    (ofWave58 I).l19_6 = leaf6Of I.l19 := rfl

/-- The Wave-63 L20.2 leaf is the Wave-58 L20.2 leaf. -/
theorem ofWave58_l20_2
    (I : PaperResidualFor58 line K ι N χ E D) :
    (ofWave58 I).l20_2 = leaf20_2Of I.l20_2 := rfl

/-- The Wave-63 L20.4 leaf is the Wave-58 L20.4 leaf. -/
theorem ofWave58_l20_4
    (I : PaperResidualFor58 line K ι N χ E D) :
    (ofWave58 I).l20_4 = leaf20_4Of I.l20_4 := rfl

/-- **The Wave-63 ledger at `ofWave58 I` is the Wave-58 ledger.**  This is the
precise "ledger unchanged" statement. -/
theorem wave63Slots_ofWave58
    (I : PaperResidualFor58 line K ι N χ E D) :
    wave63Slots line (ofWave58 I).l19_4 (ofWave58 I).l19_5 (ofWave58 I).l19_6
        (ofWave58 I).l20_2 (ofWave58 I).l20_4 (ofWave58 I).l21
        (ofWave58 I).l27_data (ofWave58 I).l27_core (ofWave58 I).l30
        (ofWave58 I).l34 (ofWave58 I).p1 =
      wave58Slots line I.l19 I.l20_2 I.l20_4 I.l21 I.l27_data I.l27_core
        I.l30 I.l34 I.p1 := by
  simpa only [ofWave58_l19_4, ofWave58_l19_5, ofWave58_l19_6,
    ofWave58_l20_2, ofWave58_l20_4, ofWave58] using wave63Slots_at_leaves_eq I

/-- **The endpoint paper record is unchanged by the transport.** -/
theorem ofWave58_toPaperAnalyticAssumptions
    (I : PaperResidualFor58 line K ι N χ E D) :
    (ofWave58 I).toPaperAnalyticAssumptions =
      I.toFullyDischargedInputs.toPaperAnalyticAssumptions := rfl

/-- **The endpoint's paper record is definitionally unchanged.** -/
theorem ofWave58_toPaperEndpointInputs_paper
    (I : PaperResidualFor58 line K ι N χ E D) :
    (ofWave58 I).toPaperEndpointInputs.paper =
      I.toFullyDischargedInputs.toPaperEndpointInputs.paper := rfl

/-! ### 3b. Recovering literal `FullyDischargedInputs`

A `FullyDischargedInputs` stores a full `L19FullCertificate`; a Wave-63 record
stores only its leaves.  The literal map therefore takes the certificate as an
explicit argument together with the proof that its leaves are the record's
leaves.  At the Wave-58 transport those proofs are `rfl`. -/

/-- **`PaperResidualFor63 → FullyDischargedInputs`**, given the L19 certificate
whose leaves are the record's leaves. -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor63 line K ι N χ E D) (C : L19FullCertificate)
    (h4 : C.toL19Inputs.leaves.l19_4 = I.l19_4)
    (h5 : C.toL19Inputs.leaves.l19_5 = I.l19_5)
    (h6 : C.toL19Inputs.leaves.l19_6 = I.l19_6) :
    FullyDischargedInputs E D where
  l18_4 := paperCertificate line
  l19 := C
  l20_2 := I.l20_2
  l20_4 := I.l20_4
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
    rw [fullyDischargedSlots_eq_leafSlots, h4, h5, h6]
    simpa only [wave63Slots] using I.loss_le n hN

/-- **The Wave-63 → fully discharged map is loss-preserving.** -/
theorem toFullyDischargedInputs_paper
    (I : PaperResidualFor63 line K ι N χ E D) (C : L19FullCertificate)
    (h4 : C.toL19Inputs.leaves.l19_4 = I.l19_4)
    (h5 : C.toL19Inputs.leaves.l19_5 = I.l19_5)
    (h6 : C.toL19Inputs.leaves.l19_6 = I.l19_6) :
    (toFullyDischargedInputs I C h4 h5 h6).toPaperAnalyticAssumptions =
      I.toPaperAnalyticAssumptions := by
  simp only [toFullyDischargedInputs,
    FullyDischargedInputs.toPaperAnalyticAssumptions,
    FullyDischargedInputs.toDischargedInputs,
    DischargedPaperEndpointInputs.toPaperAnalyticAssumptions,
    PaperResidualFor63.toPaperAnalyticAssumptions,
    paperAssumptions_of_L18_4Inputs,
    PaperAnalyticAssumptionsWithoutL18_4.toPaper, h4, h5, h6]

/-- **The literal Wave-58 → `FullyDischargedInputs` map through Wave 63.**  The
certificate is the one the Wave-58 record already stored; the three leaf
identifications are `rfl`. -/
noncomputable def ofWave58_toFullyDischargedInputs
    (I : PaperResidualFor58 line K ι N χ E D) :
    FullyDischargedInputs E D :=
  toFullyDischargedInputs (ofWave58 I) I.l19.toL19FullCertificate rfl rfl rfl

/-- **The endpoint output of the Wave-63 route is definitionally the Wave-58
fully discharged paper record.** -/
theorem ofWave58_toFullyDischargedInputs_paper_eq
    (I : PaperResidualFor58 line K ι N χ E D) :
    (ofWave58_toFullyDischargedInputs I).toPaperAnalyticAssumptions =
      I.toFullyDischargedInputs.toPaperAnalyticAssumptions := rfl

/-! ## 4. The derivation verdict: the leaves are not functions of the epoch

`RandomizedL19L20FromEpoch` shows that the epoch does not determine any of the
three bundles.  The leaf tuple, however, is not injective in the bundle.  We
therefore prove the leaf-level statement directly, using two explicit L19
bundles whose L19.4 losses differ at index `0`:

* `wave15L19Concrete`, the concrete assembly (`nu 0 = 1/2`);
* `shiftedL19 = wave15L19WithShiftedNu wave15L19Concrete` (`nu 0 = 1/4`).

Both have the same `E` and `A`, so the Poisson losses at `0` are
`|E - nu * A| / (1 + A)` and differ by `A / 4`.  Since the leaf's `loss` is a
field, the two leaves differ.  Any epoch family can be used for the remaining
coordinates, so the fibre over every epoch carries two different five-leaf
tuples. -/

/-- The L19 bundle with the concrete ideal mass at `0` halved (and `actual`
recomputed by the Poisson quotient identity). -/
noncomputable def shiftedL19 : Wave15L19Inputs :=
  wave15L19WithShiftedNu wave15L19Concrete

theorem commonW_zero : commonW 0 = 3 := by
  rw [commonW_eq_concreteW_add_two, concreteW_zero]
  norm_num

theorem concrete_nu_zero : wave15L19Concrete.I.nu 0 = (1 / 2 : ℝ) := rfl

theorem concrete_E_zero : wave15L19Concrete.I.E 0 = Real.exp (-12) := by
  change Real.exp (-(4 * commonW 0)) = Real.exp (-12)
  norm_num [commonW_zero]

theorem concrete_A_zero : wave15L19Concrete.I.A 0 = Real.exp (-3) := by
  change Real.exp (-(commonW 0)) = Real.exp (-3)
  norm_num [commonW_zero]

theorem concrete_actual_zero :
    wave15L19Concrete.I.actual 0 =
      (1 / 2 + Real.exp (-12)) / (1 + Real.exp (-3)) := by
  change (wave15L19Concrete.I.nu 0 + wave15L19Concrete.I.E 0) /
      (1 + wave15L19Concrete.I.A 0) = _
  rw [concrete_nu_zero, concrete_E_zero, concrete_A_zero]

theorem shifted_nu_zero : shiftedL19.I.nu 0 = (1 / 4 : ℝ) := by
  change shiftedNu wave15L19Concrete.I.nu 0 = (1 / 4 : ℝ)
  rw [shiftedNu_zero, concrete_nu_zero]
  norm_num

theorem shifted_actual_zero :
    shiftedL19.I.actual 0 =
      (1 / 4 + Real.exp (-12)) / (1 + Real.exp (-3)) := by
  change (shiftedL19.I.nu 0 + wave15L19Concrete.I.E 0) /
      (1 + wave15L19Concrete.I.A 0) = _
  rw [shifted_nu_zero, concrete_E_zero, concrete_A_zero]

/-- **The concrete L19.4 loss at `0`.** -/
theorem concrete_leaf4_loss_zero :
    (leaf4Of wave15L19Concrete).loss 0 =
      |Real.exp (-12) - (1 / 2) * Real.exp (-3)| / (1 + Real.exp (-3)) := by
  change |wave15L19Concrete.I.actual 0 - wave15L19Concrete.I.nu 0| = _
  rw [concrete_actual_zero, concrete_nu_zero]
  rw [show (1 / 2 + Real.exp (-12)) / (1 + Real.exp (-3)) - 1 / 2 =
      (Real.exp (-12) - (1 / 2) * Real.exp (-3)) / (1 + Real.exp (-3)) by
    have hden : (1 + Real.exp (-3)) ≠ 0 := by positivity
    field_simp [hden]
    ring]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + Real.exp (-3))]

/-- **The shifted L19.4 loss at `0`.** -/
theorem shifted_leaf4_loss_zero :
    (leaf4Of shiftedL19).loss 0 =
      |Real.exp (-12) - (1 / 4) * Real.exp (-3)| / (1 + Real.exp (-3)) := by
  change |shiftedL19.I.actual 0 - shiftedL19.I.nu 0| = _
  rw [shifted_actual_zero, shifted_nu_zero]
  rw [show (1 / 4 + Real.exp (-12)) / (1 + Real.exp (-3)) - 1 / 4 =
      (Real.exp (-12) - (1 / 4) * Real.exp (-3)) / (1 + Real.exp (-3)) by
    have hden : (1 + Real.exp (-3)) ≠ 0 := by positivity
    field_simp [hden]
    ring]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + Real.exp (-3))]

/-- The two concrete L19.4 losses differ at index `0`. -/
theorem concrete_leaf4_loss_ne_shifted :
    (leaf4Of wave15L19Concrete).loss 0 ≠ (leaf4Of shiftedL19).loss 0 := by
  rw [concrete_leaf4_loss_zero, shifted_leaf4_loss_zero]
  have hA : (0 : ℝ) < Real.exp (-3) := Real.exp_pos _
  have hquarter : Real.exp (-12) < (1 / 4) * Real.exp (-3) := by
    have hlog4 : Real.log 4 < 9 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      linarith
    calc
      Real.exp (-12) < Real.exp (Real.log (1 / 4) - 3) := by
        apply Real.exp_lt_exp.mpr
        rw [show Real.log (1 / 4) = -Real.log 4 by
          rw [one_div, Real.log_inv]]
        linarith
      _ = (1 / 4) * Real.exp (-3) := by
        rw [show Real.log (1 / 4) - 3 = Real.log (1 / 4) + (-3) by ring,
          Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 4)]
  have hhalf : Real.exp (-12) < (1 / 2) * Real.exp (-3) := by
    nlinarith
  rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
  have hden : (0 : ℝ) < 1 + Real.exp (-3) := by positivity
  intro h
  rw [div_eq_div_iff hden.ne' hden.ne'] at h
  have hc : -(Real.exp (-12) - (1 / 2) * Real.exp (-3)) =
      -(Real.exp (-12) - (1 / 4) * Real.exp (-3)) :=
    mul_right_cancel₀ hden.ne' h
  nlinarith

/-- **The two concrete L19.4 leaves differ.** -/
theorem leaf4_concrete_ne_shifted :
    leaf4Of wave15L19Concrete ≠ leaf4Of shiftedL19 := by
  intro h
  exact concrete_leaf4_loss_ne_shifted
    (congrFun (congrArg SubexpLeaf.loss h) 0)

/-- **The five-leaf tuple is not determined by the epoch.**  Over any
epoch/analytic bundle there are two bundles with the same epoch and different
five-leaf tuples. -/
theorem leafTuple_not_epoch_determined (A : EpochAnalytic) :
    ∃ B C : EpochAnalytic,
      B.epoch = A.epoch ∧ C.epoch = A.epoch ∧ leafTuple B ≠ leafTuple C := by
  refine ⟨{ A with l19 := wave15L19Concrete },
    { A with l19 := shiftedL19 }, rfl, rfl, ?_⟩
  intro h
  have h1 : (leafTuple { A with l19 := wave15L19Concrete }).1 =
      (leafTuple { A with l19 := shiftedL19 }).1 := congrArg Prod.fst h
  exact leaf4_concrete_ne_shifted h1

/-- **No uniform derivation of the five leaves from the epoch.**  On the fibre
over `A.epoch` there is no function of the epoch that reproduces the five leaves
of every bundle. -/
theorem no_uniform_leaf_derivation (A : EpochAnalytic) :
    ¬ ∃ F : EpochFamily → LeafTuple,
        ∀ B : EpochAnalytic, B.epoch = A.epoch → F B.epoch = leafTuple B := by
  rintro ⟨F, hF⟩
  obtain ⟨B, C, hB, hC, hBC⟩ := leafTuple_not_epoch_determined A
  have h1 : F A.epoch = leafTuple B := by
    rw [← hB]
    exact hF B hB
  have h2 : F A.epoch = leafTuple C := by
    rw [← hC]
    exact hF C hC
  exact hBC (h1.symm.trans h2)

/-- **The epoch and the other two bundle coordinates do not determine `l19`**
(re-exported from `RandomizedL19L20FromEpoch` at this file's namespace). -/
theorem epoch_does_not_determine_l19 (A : EpochAnalytic) :
    ∃ B : EpochAnalytic,
      B.epoch = A.epoch ∧ B.l19 ≠ A.l19 ∧
        B.l20_2 = A.l20_2 ∧ B.l20_4 = A.l20_4 :=
  Cogentic.RandomizedL19L20FromEpoch.epoch_does_not_determine_l19 A

/-- **The epoch and the other two bundle coordinates do not determine
`l20_2`.** -/
theorem epoch_does_not_determine_l20_2 (A : EpochAnalytic) :
    ∃ B : EpochAnalytic,
      B.epoch = A.epoch ∧ B.l19 = A.l19 ∧
        B.l20_2 ≠ A.l20_2 ∧ B.l20_4 = A.l20_4 :=
  Cogentic.RandomizedL19L20FromEpoch.epoch_does_not_determine_l20_2 A

/-- **The epoch and the other two bundle coordinates do not determine
`l20_4`.** -/
theorem epoch_does_not_determine_l20_4 (A : EpochAnalytic) :
    ∃ B : EpochAnalytic,
      B.epoch = A.epoch ∧ B.l19 = A.l19 ∧
        B.l20_2 = A.l20_2 ∧ B.l20_4 ≠ A.l20_4 :=
  Cogentic.RandomizedL19L20FromEpoch.epoch_does_not_determine_l20_4 A

/-! ## 5. The exact use sites and the smallest missing inputs

The endpoint consumes the five leaves at two places, both definitional:

* `PaperAnalyticAssumptions.slots` (the C5 ledger), and
* `PaperResidualFor63.toPaperAnalyticAssumptions` / `wave63Slots`.

The smallest missing data are the three bundles of
`RandomizedL19L20FromEpoch.AnalyticResidual`.  We record the exact inhabitants
available in the tree: an L19 bundle and an L20.2 source unconditionally, and an
L20.4 source from one elliptic `L21_2Inputs`. -/

/-- The residual bundle of `RandomizedL19L20FromEpoch` is exactly the three
missing bundles. -/
abbrev Wave63Residual := AnalyticResidual

/-- The exact residual list of the derivation question. -/
def derivationResiduals : List String :=
  ["l19 : Wave15L19Inputs",
   "l20_2 : SaddleConcentrationSource",
   "l20_4 : Wave14L20_4Source"]

theorem derivationResiduals_length : derivationResiduals.length = 3 := rfl

theorem derivationResiduals_exact :
    derivationResiduals =
      ["l19 : Wave15L19Inputs",
       "l20_2 : SaddleConcentrationSource",
       "l20_4 : Wave14L20_4Source"] := rfl

theorem derivationResiduals_nonempty : derivationResiduals ≠ [] := by
  simp [derivationResiduals]

/-- **The three bundles are inhabited from the concrete modules.**  The L19
bundle and the L20.2 source are unconditional; the L20.4 source needs one
`L21_2Inputs` (`RandomizedL20_4SourceWitness`'s unique residual field). -/
theorem concrete_bundles_inhabited (E21 : Cogentic.RandomizedL21_2.L21_2Inputs) :
    Nonempty Wave15L19Inputs ∧ Nonempty SaddleConcentrationSource ∧
      Nonempty Wave14L20_4Source.{0} :=
  ⟨⟨wave15L19Concrete⟩, ⟨source⟩, ⟨l20_4OfElliptic E21⟩⟩

/-- **The L19 residual is exactly a full `Wave15L19Inputs`.** -/
theorem l19_residual_exact :
    Nonempty (Wave15L19Inputs) ↔ Nonempty L19AdditionalData :=
  Iff.rfl

/-- **The L20.2 residual is exactly a full `SaddleConcentrationSource`.** -/
theorem l20_2_residual_exact :
    Nonempty (SaddleConcentrationSource) ↔ Nonempty L20_2AdditionalData :=
  Iff.rfl

/-- **The L20.4 residual is exactly a full `Wave14L20_4Source`.** -/
theorem l20_4_residual_exact :
    Nonempty (Wave14L20_4Source.{0}) ↔ Nonempty L20_4AdditionalData :=
  Iff.rfl

/-- **The `epochAnalyticInputs_of_paperAssumptions` slot is the leaf loss.**
This is the exact use site: the endpoint's C5 ledger reads `P.l19_4.loss`, not
anything computed from the epoch. -/
theorem epochAnalyticInputs_slot_l19_4
    (E : ∀ n, 3 ≤ n → HardEpochData n) (C : ℝ)
    (P : PaperAnalyticAssumptions E C)
    (c1 : C1Inputs E) (c2 : C2Inputs E) (c3 : C3Inputs E) (c4 : C4Inputs E C)
    (hitMass : ∀ n (hN : 3 ≤ n), HardInput n →
      (1 / 4 : ℝ) - P.slots.total n ≤
        ((E n hN).ideal.toOuterMeasure
          {x | observe (E n hN).trace x ∈ (E n hN).good}).toReal) :
    ((epochAnalyticInputs_of_paperAssumptions E C P c1 c2 c3 c4 hitMass).c5.slots
        .poissonQuotient) = P.l19_4.loss := rfl

/-- The analogous L20.2 use site: the endpoint's interior-concentration slot is
`P.l20_2.loss`. -/
theorem epochAnalyticInputs_slot_l20_2
    (E : ∀ n, 3 ≤ n → HardEpochData n) (C : ℝ)
    (P : PaperAnalyticAssumptions E C)
    (c1 : C1Inputs E) (c2 : C2Inputs E) (c3 : C3Inputs E) (c4 : C4Inputs E C)
    (hitMass : ∀ n (hN : 3 ≤ n), HardInput n →
      (1 / 4 : ℝ) - P.slots.total n ≤
        ((E n hN).ideal.toOuterMeasure
          {x | observe (E n hN).trace x ∈ (E n hN).good}).toReal) :
    ((epochAnalyticInputs_of_paperAssumptions E C P c1 c2 c3 c4 hitMass).c5.slots
        .interiorConcentration) = P.l20_2.loss := rfl

/-! ## 6. The Wave-63 endpoint -/

/-- **The schedule-indexed form of the Wave-63 record.** -/
abbrev PaperResidualFor63Schedule (line : DirichletLZerosOnLine)
    (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i))
    (E : ∀ _s n, 3 ≤ n → HardEpochData n) (D : ℝ)
    (s : BalancedRationalSchedule) :=
  PaperResidualFor63 line K ι N χ (E s) D

/-- **Wave-63 paper endpoint.**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`,
every balanced-schedule epoch family `E` carrying a `PaperResidualFor63` record,
the kernel driver outputs a permutation of `n.primeFactorsList` with expected
serialized bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

The record stores the five leaves, not the three certificates. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave63Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor63 line K ι N χ (E s) D) →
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
    serialized_assembled_balancedEnvelopeInfimum_from_paperAssumptions line
  refine ⟨k, sound, ?_⟩
  intro K instK instNF ι instF instDec N instN χ E hI
  exact hmain E fun s D hvalid => (hI s D hvalid).toPaperEndpointInputs

/-- **The Wave-58 endpoint factors through the Wave-63 endpoint.**  The Wave-58
construction and the Wave-63 transport give the same endpoint input record. -/
theorem wave58_endpoint_via_wave63
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor58 line K ι N χ (E s) D) →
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
    serialized_assembled_balancedEnvelopeInfimum_from_wave63Inputs line
  refine ⟨k, sound, ?_⟩
  intro K instK instNF ι instF instDec N instN χ E hI
  exact hmain K ι N χ E fun s D hvalid => ofWave58 (hI s D hvalid)

/-! ## 7. Residual accounting -/

/-- The Wave-63 residual list: the Wave-58 list with `l19` split into
`l19_4`, `l19_5`, `l19_6`. -/
def wave63RemainingFieldNames : List String :=
  wave58RemainingFieldNames.flatMap
    (fun s => if s = "l19" then ["l19_4", "l19_5", "l19_6"] else [s])

/-- The residual list literally is the displayed list. -/
theorem wave63RemainingFieldNames_exact :
    wave63RemainingFieldNames =
      ["zetaRH", "localCount",
       "orderPicSurjective", "orderRelativePicIndex", "siegelLower", "θ", "θ_pos",
       "kappa_le", "central_trace", "p_prime", "waterhouse_model",
       "orderCount_dominates_raw",
       "hasseSupport",
       "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
       "budgetArithmetic",
       "l19_4", "l19_5", "l19_6", "l20_2", "l20_4",
       "c1", "c2", "c3", "c4", "concrete", "p1"] := by
  rw [wave63RemainingFieldNames, wave58RemainingFieldNames_exact]
  decide

theorem wave63RemainingFieldNames_length :
    wave63RemainingFieldNames.length = 31 := by
  rw [wave63RemainingFieldNames_exact]
  decide

/-- **The `l19` bundle name is gone from the Wave-63 residual list.** -/
theorem wave63_no_l19_bundle_residual :
    wave63RemainingFieldNames.contains "l19" = false := by
  rw [wave63RemainingFieldNames_exact]
  decide

/-- **All three L19 leaves are present.** -/
theorem wave63_l19_leaves_residual :
    wave63RemainingFieldNames.contains "l19_4" = true ∧
      wave63RemainingFieldNames.contains "l19_5" = true ∧
      wave63RemainingFieldNames.contains "l19_6" = true :=
  ⟨by decide, by decide, by decide⟩

/-- **The L20.2 and L20.4 residuals survive (at the leaf level).** -/
theorem wave63_l20_residuals :
    wave63RemainingFieldNames.contains "l20_2" = true ∧
      wave63RemainingFieldNames.contains "l20_4" = true :=
  ⟨by decide, by decide⟩

/-- **Every Wave-58 residual other than `l19` survives.** -/
theorem wave63_contains_wave58_except_l19 :
    (wave58RemainingFieldNames.filter (fun s => decide (s ≠ "l19"))).all
      (fun s => wave63RemainingFieldNames.contains s) = true := by
  rw [wave58RemainingFieldNames_exact]
  decide

/-- The field names of `PaperResidualFor63` itself. -/
def wave63FieldNames : List String :=
  ["l19_4", "l19_5", "l19_6", "l20_2", "l20_4", "l21", "l27_data", "l27_core",
   "l30", "l34", "p1", "c1", "c2", "c3", "c4", "concrete", "concrete_eq",
   "c5Data", "loss_le"]

theorem wave63FieldNames_length : wave63FieldNames.length = 19 := rfl

/-- **The record carries no single `l19` bundle field.** -/
theorem wave63_no_l19_field :
    wave63FieldNames.contains "l19" = false := by
  decide

/-- **The record carries the three L19 leaves.** -/
theorem wave63_l19_leaf_fields :
    wave63FieldNames.contains "l19_4" = true ∧
      wave63FieldNames.contains "l19_5" = true ∧
      wave63FieldNames.contains "l19_6" = true :=
  ⟨by decide, by decide, by decide⟩

end Cogentic.RandomizedL19L20Derived

/-! ## Axiom audit -/

#print axioms Cogentic.RandomizedL19L20Derived.wave63Slots_total_eq
#print axioms Cogentic.RandomizedL19L20Derived.PaperResidualFor63.toPaperAnalyticAssumptions
#print axioms Cogentic.RandomizedL19L20Derived.PaperResidualFor63.toPaperAnalyticAssumptions_slots
#print axioms Cogentic.RandomizedL19L20Derived.PaperResidualFor63.hitMass_of_inputs
#print axioms Cogentic.RandomizedL19L20Derived.PaperResidualFor63.toPaperEndpointInputs
#print axioms Cogentic.RandomizedL19L20Derived.ofWave58
#print axioms Cogentic.RandomizedL19L20Derived.wave63Slots_ofWave58
#print axioms Cogentic.RandomizedL19L20Derived.ofWave58_toPaperAnalyticAssumptions
#print axioms Cogentic.RandomizedL19L20Derived.ofWave58_toPaperEndpointInputs_paper
#print axioms Cogentic.RandomizedL19L20Derived.toFullyDischargedInputs
#print axioms Cogentic.RandomizedL19L20Derived.toFullyDischargedInputs_paper
#print axioms Cogentic.RandomizedL19L20Derived.ofWave58_toFullyDischargedInputs
#print axioms Cogentic.RandomizedL19L20Derived.ofWave58_toFullyDischargedInputs_paper_eq
#print axioms Cogentic.RandomizedL19L20Derived.concrete_leaf4_loss_ne_shifted
#print axioms Cogentic.RandomizedL19L20Derived.leaf4_concrete_ne_shifted
#print axioms Cogentic.RandomizedL19L20Derived.leafTuple_not_epoch_determined
#print axioms Cogentic.RandomizedL19L20Derived.no_uniform_leaf_derivation
#print axioms Cogentic.RandomizedL19L20Derived.concrete_bundles_inhabited
#print axioms Cogentic.RandomizedL19L20Derived.serialized_assembled_balancedEnvelopeInfimum_from_wave63Inputs
#print axioms Cogentic.RandomizedL19L20Derived.wave58_endpoint_via_wave63
#print axioms Cogentic.RandomizedL19L20Derived.wave63RemainingFieldNames_exact
#print axioms Cogentic.RandomizedL19L20Derived.wave63RemainingFieldNames_length
#print axioms Cogentic.RandomizedL19L20Derived.PaperResidualFor63.live_slot_bounds
