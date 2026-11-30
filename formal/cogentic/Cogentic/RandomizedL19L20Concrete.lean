import Cogentic.RandomizedL19L20Derived
import Cogentic.RandomizedWave29Inhabitation

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Wave 68: the L19 / L20.2 / L20.4 coordinates as *definitions*

Wave 63 (`Cogentic.RandomizedL19L20Derived`) showed that the three analytic
bundles of the Wave-58 record

```
l19   : Wave15L19Inputs
l20_2 : SaddleConcentrationSource
l20_4 : Wave14L20_4Source
```

are **not** functions of the concrete epoch, and replaced them by their five
leaves.  The lingering question is how much of the *record* can nevertheless be
built without them.

This file answers it.  The tree already contains total inhabitants of all three
bundles:

* `RandomizedL19ConcreteAssembly.wave15L19Concrete : Wave15L19Inputs`
  (Poisson/energy at `commonW = concreteW + 2`, the shifted concrete zero-mode
  certificate and the one-column thin data);
* `RandomizedL20_2SourceWitness.source : SaddleConcentrationSource`
  (the paper smooth-number cell, positive loss `(1/2) / paperSaddleMass n`);
* `RandomizedL19L20FromEpoch.l20_4OfElliptic (E : L21_2Inputs) :
  Wave14L20_4Source`, and the `L21_2Inputs` needed by it is a *total function*
  of the record's own L21.2 residual:
  `l21.toL21_2LeafData.toAbelInputs.toInputs`.

Hence the Wave-68 record `PaperResidualFor68` keeps only

```
l21 l27_data l27_core l30 l34 p1 c1 c2 c3 c4 concrete concrete_eq c5Data loss_le
```

as fields, and defines

```
PaperResidualFor68.l19   I := wave15L19Concrete
PaperResidualFor68.l20_2 I := source
PaperResidualFor68.l20_4 I := l20_4OfElliptic (l21InputsOfResidual I.l21)
```

## Type match (the requested check)

* `Wave15L19Inputs` and `SaddleConcentrationSource` are universe-free, so the
  first two witnesses are used verbatim; in particular the scale `commonW` of
  `wave15L19Concrete` is *not* constrained by the record (the record stores the
  bundle, not a certificate at a prescribed `W`), so there is no scale mismatch.
* `PaperResidualFor58.l20_4` already lives at universe `0`
  (`Wave14L20_4Source.{0}`): the record's other fields are all in `Type 0`, so
  the field universe is forced to `0` independently of the universe of `K`.
  The concrete witness is likewise `Wave14L20_4Source.{0}`; no universe lift is
  needed.
* The only adapter is `l21InputsOfResidual`, a plain projection
  `l21.toL21_2LeafData.toAbelInputs.toInputs` (the same function as
  `RandomizedWave29Inhabitation.l21InputsOfResidual`).  It is *total*, has no
  hypotheses, and is proved to be the identity adapter below
  (`l21InputsOfResidual_eq`); it is not a new analytic assumption.
  `l20_4Witness_eq_l20_4OfL21` shows the definition is literally the established
  Wave-29 total inhabitant `l20_4OfL21`.

## What is proved

* `wave68Slots_eq_wave58Slots`: the Wave-68 ledger **is** the Wave-58 ledger at
  the three concrete witnesses (definitional, `rfl`), and
  `wave68Slots_total_eq` gives the term-by-term equality;
* `toPaperResidualFor58`: every Wave-68 record yields a genuine Wave-58 record
  with no change to the loss ledger;
* `toFullyDischargedInputs`: the endpoint input record, built directly, and
  `toFullyDischargedInputs_eq_composed` shows it is the Wave-58 transport;
* `serialized_assembled_balancedEnvelopeInfimum_from_wave68Inputs`: the paper
  endpoint through the Wave-68 record;
* the residual list `wave68RemainingFieldNames` is the Wave-58 list with
  `l19`, `l20_2`, `l20_4` removed: exact length **26**, removed names exactly
  `["l19", "l20_2", "l20_4"]`;
* `wave68_no_loss_zero`: each of the three defined bundles has strictly
  positive losses at every scale (Poisson, zero-mode, thin, L20.2 and L20.4),
  and `wave68Slots_total_pos`: the ledger total itself is strictly positive.
  No loss, mass, probability or error is set to zero.

No `sorry`, `admit`, `axiom`, or `native_decide` is used.
-/

noncomputable section

namespace Cogentic.RandomizedL19L20Concrete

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
open Cogentic.RandomizedL27_1
open Cogentic.RandomizedL30
open Cogentic.RandomizedL30DeadFields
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
open Cogentic.RandomizedPreprocessing
open Cogentic.RandomizedSerializedDriver
open Cogentic.RandomizedUniversalSchedule
open Cogentic.RandomizedL19L20FromEpoch
open Cogentic.RandomizedWave29Inhabitation

universe u v

/-! ## 1. The three concrete definitions

The first two bundles are universe-free total inhabitants; the third is the
total function `l20_4OfElliptic` at the `L21_2Inputs` extracted from the
record's L21.2 residual.  The extraction is the established adapter of
`RandomizedWave29Inhabitation`. -/

/-- The L19 bundle of the Wave-68 record: the explicit assembly at the common
scale `commonW = concreteW + 2`. -/
abbrev l19Witness : Wave15L19Inputs :=
  Cogentic.RandomizedL19ConcreteAssembly.wave15L19Concrete

/-- The L20.2 source of the Wave-68 record: the paper smooth-number cell. -/
abbrev l20_2Witness : SaddleConcentrationSource :=
  Cogentic.RandomizedL20_2SourceWitness.source

/-- The `L21_2Inputs` extracted from an L21.2 residual.  This is exactly
`RandomizedWave29Inhabitation.l21InputsOfResidual`; it is a projection of
`toL21_2LeafData.toAbelInputs.toInputs`, with no hypotheses. -/
abbrev l21InputsOfResidual (l21 : Wave27L21Inputs) : L21_2Inputs :=
  Cogentic.RandomizedWave29Inhabitation.l21InputsOfResidual l21

/-- The adapter is literally the `toAbelInputs` projection: no new analytic
assumption. -/
theorem l21InputsOfResidual_eq (l21 : Wave27L21Inputs) :
    l21InputsOfResidual l21 = l21.toL21_2LeafData.toAbelInputs.toInputs := rfl

/-- The adapter is total and always produces an `L21_2Inputs`. -/
theorem nonempty_l21InputsOfResidual (l21 : Wave27L21Inputs) :
    Nonempty L21_2Inputs :=
  ⟨l21InputsOfResidual l21⟩

/-- The L20.4 source of the Wave-68 record: `l20_4OfElliptic` at the extracted
`L21_2Inputs`. -/
noncomputable def l20_4Witness (l21 : Wave27L21Inputs) : Wave14L20_4Source.{0} :=
  Cogentic.RandomizedL19L20FromEpoch.l20_4OfElliptic (l21InputsOfResidual l21)

/-- The definition is literally the established Wave-29 total inhabitant
`l20_4OfL21`. -/
theorem l20_4Witness_eq_l20_4OfL21 (l21 : Wave27L21Inputs) :
    l20_4Witness l21 = Cogentic.RandomizedWave29Inhabitation.l20_4OfL21 l21 := rfl

/-- The L20.4 definition is nonempty and total. -/
theorem nonempty_l20_4Witness (l21 : Wave27L21Inputs) :
    Nonempty Wave14L20_4Source.{0} :=
  ⟨l20_4Witness l21⟩

/-! ## 2. The Wave-68 ledger

It is `wave58Slots` at the three definitions.  We record this both as the
definition and as a `rfl` equality, so the "no loss changed" statement is
definitional. -/

/-- **The Wave-68 ledger**: the Wave-58 ledger at the concrete witnesses
`wave15L19Concrete`, `source` and `l20_4OfElliptic` (at `l21`'s extracted
`L21_2Inputs`). -/
noncomputable def wave68Slots (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l21 : Wave27L21Inputs)
    (l27_data : L27_1SupportInputs) (l27_core : Wave58L27Inputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) : C5LossSlots :=
  wave58Slots line l19Witness l20_2Witness (l20_4Witness l21) l21 l27_data
    l27_core l30 l34 p1

/-- **No loss changed**: the Wave-68 ledger is definitionally the Wave-58 ledger
at the three concrete witnesses. -/
theorem wave68Slots_eq_wave58Slots (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l21 : Wave27L21Inputs)
    (l27_data : L27_1SupportInputs) (l27_core : Wave58L27Inputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) :
    wave68Slots line l21 l27_data l27_core l30 l34 p1 =
      wave58Slots line l19Witness l20_2Witness (l20_4Witness l21) l21
        l27_data l27_core l30 l34 p1 := rfl

/-- **The Wave-68 ledger, term by term.**  Every summand is the same as in the
Wave-58 ledger; the L19 term is the concrete Poisson loss, the L20.2 term the
paper-mass discrepancy, and the L20.4 term the assembled sourced leaf loss. -/
theorem wave68Slots_total_eq (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l21 : Wave27L21Inputs)
    (l27_data : L27_1SupportInputs) (l27_core : Wave58L27Inputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) (n : ℕ) :
    (wave68Slots line l21 l27_data l27_core l30 l34 p1).total n =
      (paperCertificate line).toInputs.loss n +
        (l19Witness.toL19FullCertificate).toL19Inputs.poisson.loss n +
        (l19Witness.toL19FullCertificate).toL19Inputs.zeroMode.loss n +
        (l19Witness.toL19FullCertificate).toL19Inputs.thin.loss n +
        (wave14L20_2Leaf l20_2Witness).loss n +
        (l20_4Witness l21).toSubexpLeaf.loss n +
        (wave14L21_2Leaf l21.toL21_2LeafData).loss n +
        l27_core.toRatedLeaf.loss n +
        l30.toSubexpLeaf.loss n + (l34.ratedLeaf line).loss n +
        (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget).loss n +
        (wave14P1Leaf p1).loss n := by
  rw [wave68Slots_eq_wave58Slots, wave58Slots_total_eq]

/-! ## 3. The Wave-68 record

The three analytic bundles are *not* fields.  Everything else is exactly the
Wave-58 field, and `loss_le` is stated against `wave68Slots` (which is the
Wave-58 ledger at the definitions). -/

/-- **The Wave-68 residual record.**

`l19`, `l20_2` and `l20_4` are definitions (see the `PaperResidualFor68`
namespace below), not fields.  The epoch family `E` is completely arbitrary,
and all remaining fields are the Wave-58 fields verbatim. -/
structure PaperResidualFor68 (line : DirichletLZerosOnLine)
    (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i))
    (E : ∀ n, 3 ≤ n → HardEpochData n) (D : ℝ) where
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
  /-- Adapter: the concrete C5 loss is dominated by the Wave-68 ledger. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave68Slots line l21 l27_data l27_core l30 l34 p1).total n

namespace PaperResidualFor68

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **L19 is a definition**, not a field: the concrete assembly. -/
noncomputable def l19 (I : PaperResidualFor68 line K ι N χ E D) : Wave15L19Inputs :=
  l19Witness

/-- **L20.2 is a definition**, not a field: the paper-mass source. -/
noncomputable def l20_2 (I : PaperResidualFor68 line K ι N χ E D) :
    SaddleConcentrationSource :=
  l20_2Witness

/-- **L20.4 is a definition**, not a field: `l20_4OfElliptic` at the
`L21_2Inputs` extracted from `I.l21`. -/
noncomputable def l20_4 (I : PaperResidualFor68 line K ι N χ E D) :
    Wave14L20_4Source.{0} :=
  l20_4Witness I.l21

/-- The L19 definition is the concrete assembly. -/
theorem l19_def (I : PaperResidualFor68 line K ι N χ E D) :
    I.l19 = l19Witness := rfl

/-- The L20.2 definition is the concrete source. -/
theorem l20_2_def (I : PaperResidualFor68 line K ι N χ E D) :
    I.l20_2 = l20_2Witness := rfl

/-- The L20.4 definition is `l20_4OfElliptic` at `I.l21`'s extracted
`L21_2Inputs`. -/
theorem l20_4_def (I : PaperResidualFor68 line K ι N χ E D) :
    I.l20_4 = Cogentic.RandomizedL19L20FromEpoch.l20_4OfElliptic
      (l21InputsOfResidual I.l21) := rfl

/-- The L20.4 definition is the established Wave-29 total inhabitant. -/
theorem l20_4_eq_l20_4OfL21 (I : PaperResidualFor68 line K ι N χ E D) :
    I.l20_4 = Cogentic.RandomizedWave29Inhabitation.l20_4OfL21 I.l21 := rfl

/-- **The Wave-68 ledger at a record is the Wave-58 ledger at its three
definitions** (definitional). -/
theorem wave68Slots_eq (I : PaperResidualFor68 line K ι N χ E D) :
    wave68Slots line I.l21 I.l27_data I.l27_core I.l30 I.l34 I.p1 =
      wave58Slots line I.l19 I.l20_2 I.l20_4 I.l21 I.l27_data I.l27_core
        I.l30 I.l34 I.p1 := rfl

/-- **The Wave-68 ledger at a record, term by term.** -/
theorem wave68Slots_total (I : PaperResidualFor68 line K ι N χ E D) (n : ℕ) :
    (wave68Slots line I.l21 I.l27_data I.l27_core I.l30 I.l34 I.p1).total n =
      (paperCertificate line).toInputs.loss n +
        (I.l19.toL19FullCertificate).toL19Inputs.poisson.loss n +
        (I.l19.toL19FullCertificate).toL19Inputs.zeroMode.loss n +
        (I.l19.toL19FullCertificate).toL19Inputs.thin.loss n +
        (wave14L20_2Leaf I.l20_2).loss n + I.l20_4.toSubexpLeaf.loss n +
        (wave14L21_2Leaf I.l21.toL21_2LeafData).loss n +
        I.l27_core.toRatedLeaf.loss n + I.l30.toSubexpLeaf.loss n +
        (I.l34.ratedLeaf line).loss n +
        (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget).loss n +
        (wave14P1Leaf I.p1).loss n :=
  wave68Slots_total_eq line I.l21 I.l27_data I.l27_core I.l30 I.l34 I.p1 n

/-! ### 3a. Transport to the Wave-58 record -/

/-- **Every Wave-68 record yields a Wave-58 record.**  The three bundles are
filled by the definitions; no loss changes. -/
noncomputable def toPaperResidualFor58
    (I : PaperResidualFor68 line K ι N χ E D) :
    PaperResidualFor58 line K ι N χ E D where
  l19 := l19Witness
  l20_2 := l20_2Witness
  l20_4 := l20_4Witness I.l21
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
  loss_le := I.loss_le

/-- The transport fills `l19` with the definition. -/
theorem toPaperResidualFor58_l19
    (I : PaperResidualFor68 line K ι N χ E D) :
    I.toPaperResidualFor58.l19 = I.l19 := rfl

/-- The transport fills `l20_2` with the definition. -/
theorem toPaperResidualFor58_l20_2
    (I : PaperResidualFor68 line K ι N χ E D) :
    I.toPaperResidualFor58.l20_2 = I.l20_2 := rfl

/-- The transport fills `l20_4` with the definition. -/
theorem toPaperResidualFor58_l20_4
    (I : PaperResidualFor68 line K ι N χ E D) :
    I.toPaperResidualFor58.l20_4 = I.l20_4 := rfl

/-- **The Wave-58 ledger of the transport is the Wave-68 ledger**
(definitional). -/
theorem toPaperResidualFor58_ledger
    (I : PaperResidualFor68 line K ι N χ E D) :
    wave58Slots line I.toPaperResidualFor58.l19 I.toPaperResidualFor58.l20_2
        I.toPaperResidualFor58.l20_4 I.toPaperResidualFor58.l21
        I.toPaperResidualFor58.l27_data I.toPaperResidualFor58.l27_core
        I.toPaperResidualFor58.l30 I.toPaperResidualFor58.l34
        I.toPaperResidualFor58.p1 =
      wave68Slots line I.l21 I.l27_data I.l27_core I.l30 I.l34 I.p1 := rfl

/-- The transport is loss-preserving, stated on the endpoint record. -/
theorem toPaperResidualFor58_loss_le
    (I : PaperResidualFor68 line K ι N χ E D) (n : ℕ) (hN : 3 ≤ n) :
    c5TotalLoss hN (I.concrete n hN) (I.c5Data.toC5 n hN) ≤
      (wave58Slots line I.toPaperResidualFor58.l19 I.toPaperResidualFor58.l20_2
        I.toPaperResidualFor58.l20_4 I.toPaperResidualFor58.l21
        I.toPaperResidualFor58.l27_data I.toPaperResidualFor58.l27_core
        I.toPaperResidualFor58.l30 I.toPaperResidualFor58.l34
        I.toPaperResidualFor58.p1).total n :=
  I.loss_le n hN

/-! ### 3b. The fully discharged endpoint input -/

/-- **`PaperResidualFor68 → FullyDischargedInputs` directly.**  The three
bundles are the concrete definitions; the L19 certificate is the one carried by
`wave15L19Concrete`, so its three leaves are `rfl`-identified. -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor68 line K ι N χ E D) :
    FullyDischargedInputs E D where
  l18_4 := paperCertificate line
  l19 := l19Witness.toL19FullCertificate
  l20_2 := wave14L20_2Leaf l20_2Witness
  l20_4 := (l20_4Witness I.l21).toSubexpLeaf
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
    simpa only [wave68Slots_eq_wave58Slots, wave58Slots] using I.loss_le n hN

/-- The direct `FullyDischargedInputs` is the one obtained by transporting to
Wave 58 first (definitional). -/
theorem toFullyDischargedInputs_eq_composed
    (I : PaperResidualFor68 line K ι N χ E D) :
    I.toFullyDischargedInputs =
      I.toPaperResidualFor58.toFullyDischargedInputs := rfl

/-- The direct `FullyDischargedInputs` keeps the concrete L19 bundle. -/
theorem toFullyDischargedInputs_l19
    (I : PaperResidualFor68 line K ι N χ E D) :
    I.toFullyDischargedInputs.l19 = l19Witness.toL19FullCertificate := rfl

/-- The direct `FullyDischargedInputs` keeps the concrete L20.2 leaf. -/
theorem toFullyDischargedInputs_l20_2
    (I : PaperResidualFor68 line K ι N χ E D) :
    I.toFullyDischargedInputs.l20_2 = wave14L20_2Leaf l20_2Witness := rfl

/-- The direct `FullyDischargedInputs` keeps the concrete L20.4 leaf. -/
theorem toFullyDischargedInputs_l20_4
    (I : PaperResidualFor68 line K ι N χ E D) :
    I.toFullyDischargedInputs.l20_4 = (l20_4Witness I.l21).toSubexpLeaf := rfl

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor68 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

end PaperResidualFor68

/-! ## 4. The Wave-68 endpoint -/

/-- **The schedule-indexed form of the Wave-68 record.** -/
abbrev PaperResidualFor68Schedule (line : DirichletLZerosOnLine)
    (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i))
    (E : ∀ _s n, 3 ≤ n → HardEpochData n) (D : ℝ)
    (s : BalancedRationalSchedule) :=
  PaperResidualFor68 line K ι N χ (E s) D

/-- **Wave-68 paper endpoint.**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`,
every balanced-schedule epoch family `E` carrying a `PaperResidualFor68` record,
the kernel driver outputs a permutation of `n.primeFactorsList` with expected
serialized bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

The record has no `l19`, `l20_2` or `l20_4` fields: those are the concrete
definitions. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave68Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor68 line K ι N χ (E s) D) →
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
    serialized_assembled_balancedEnvelopeInfimum_from_wave58Inputs line
  refine ⟨k, sound, ?_⟩
  intro K instK instNF ι instF instDec N instN χ E hI
  exact hmain K ι N χ E fun s D hvalid => (hI s D hvalid).toPaperResidualFor58

/-- **The Wave-58 endpoint factors through the Wave-68 endpoint.** -/
theorem wave58_endpoint_via_wave68
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor68 line K ι N χ (E s) D) →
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
          ENNReal.ofReal (exp ((balancedEnvelopeInfimum + ε) * scale n)) :=
  serialized_assembled_balancedEnvelopeInfimum_from_wave68Inputs line

/-! ## 5. Residual accounting: `l19`, `l20_2`, `l20_4` are gone -/

/-- The three bundle names removed by Wave 68. -/
def wave68RemovedNames : List String := ["l19", "l20_2", "l20_4"]

theorem wave68RemovedNames_length : wave68RemovedNames.length = 3 := rfl

theorem wave68RemovedNames_exact :
    wave68RemovedNames = ["l19", "l20_2", "l20_4"] := rfl

/-- **The Wave-68 residual list**: the Wave-58 list with `l19`, `l20_2` and
`l20_4` removed (they are definitions now). -/
def wave68RemainingFieldNames : List String :=
  wave58RemainingFieldNames.filter
    (fun s => decide (s ≠ "l19" ∧ s ≠ "l20_2" ∧ s ≠ "l20_4"))

/-- The residual list literally is the displayed list (26 entries). -/
theorem wave68RemainingFieldNames_exact :
    wave68RemainingFieldNames =
      ["zetaRH", "localCount",
       "orderPicSurjective", "orderRelativePicIndex", "siegelLower", "θ", "θ_pos",
       "kappa_le", "central_trace", "p_prime", "waterhouse_model",
       "orderCount_dominates_raw",
       "hasseSupport",
       "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
       "budgetArithmetic",
       "c1", "c2", "c3", "c4", "concrete", "p1"] := by
  rw [wave68RemainingFieldNames, wave58RemainingFieldNames_exact]
  decide

/-- **Exact length: 26.**  (`29` Wave-58 residuals minus the three definitions.) -/
theorem wave68RemainingFieldNames_length :
    wave68RemainingFieldNames.length = 26 := by
  rw [wave68RemainingFieldNames_exact]
  decide

/-- **The removed names, exactly**: filtering the Wave-58 list by the three
bundle names returns them in order. -/
theorem wave68_removed_names_exact :
    wave58RemainingFieldNames.filter
        (fun s => decide (s = "l19" ∨ s = "l20_2" ∨ s = "l20_4")) =
      ["l19", "l20_2", "l20_4"] := by
  rw [wave58RemainingFieldNames_exact]
  decide

/-- **Every Wave-58 residual not among the three definitions survives.** -/
theorem wave68_contains_wave58_except_bundles :
    (wave58RemainingFieldNames.filter
        (fun s => decide (s ≠ "l19" ∧ s ≠ "l20_2" ∧ s ≠ "l20_4"))).all
      (fun s => wave68RemainingFieldNames.contains s) = true := by
  rw [wave58RemainingFieldNames_exact]
  decide

/-- **None of the three bundle names is a Wave-68 residual.** -/
theorem wave68_no_bundle_residuals :
    wave68RemainingFieldNames.contains "l19" = false ∧
      wave68RemainingFieldNames.contains "l20_2" = false ∧
        wave68RemainingFieldNames.contains "l20_4" = false := by
  rw [wave68RemainingFieldNames_exact]
  decide

/-- **The fields of `PaperResidualFor68` itself.**  There is no `l19`, `l20_2`
or `l20_4` field. -/
def wave68FieldNames : List String :=
  ["l21", "l27_data", "l27_core", "l30", "l34", "p1", "c1", "c2", "c3", "c4",
   "concrete", "concrete_eq", "c5Data", "loss_le"]

theorem wave68FieldNames_length : wave68FieldNames.length = 14 := rfl

/-- **The record carries none of the three bundle fields.** -/
theorem wave68_no_bundle_fields :
    wave68FieldNames.contains "l19" = false ∧
      wave68FieldNames.contains "l20_2" = false ∧
        wave68FieldNames.contains "l20_4" = false := by
  decide

/-- **The Wave-68 field list is the Wave-58 field list with the three bundles
deleted.** -/
theorem wave68FieldNames_eq :
    wave68FieldNames =
      (["l19", "l20_2", "l20_4", "l21", "l27_data", "l27_core", "l30", "l34",
        "p1", "c1", "c2", "c3", "c4", "concrete", "concrete_eq", "c5Data",
        "loss_le"]).filter
        (fun s => decide (s ≠ "l19" ∧ s ≠ "l20_2" ∧ s ≠ "l20_4")) := by
  decide

/-! ## 6. No loss is zero

Each of the three definitions has a strictly positive loss at **every** scale.
For L19 this is the genuine Poisson deficit, the zero-mode residual and the thin
count; for L20.2 the paper-mass discrepancy `(1/2) / paperSaddleMass n`; for
L20.4 the assembled sourced leaf loss `pair.loss + dyad.loss + top.top`. -/

/-- The L19 Poisson loss of the Wave-68 definition is strictly positive. -/
theorem l19Witness_poisson_loss_pos (n : ℕ) :
    0 < (l19Witness.toL19FullCertificate).toL19Inputs.poisson.loss n :=
  Cogentic.RandomizedL19ConcreteAssembly.wave15L19Concrete_poisson_loss_pos n

/-- The L19 zero-mode loss of the Wave-68 definition is strictly positive. -/
theorem l19Witness_zeroMode_loss_pos (n : ℕ) :
    0 < (l19Witness.toL19FullCertificate).toL19Inputs.zeroMode.loss n :=
  Cogentic.RandomizedL19ConcreteAssembly.wave15L19Concrete_zeroMode_loss_pos n

/-- The L19 thin-pair loss of the Wave-68 definition is strictly positive. -/
theorem l19Witness_thin_loss_pos (n : ℕ) :
    0 < (l19Witness.toL19FullCertificate).toL19Inputs.thin.loss n :=
  Cogentic.RandomizedL19ConcreteAssembly.wave15L19Concrete_thin_loss_pos n

/-- The L20.2 loss of the Wave-68 definition is strictly positive. -/
theorem l20_2Witness_loss_pos (n : ℕ) :
    0 < (wave14L20_2Leaf l20_2Witness).loss n :=
  Cogentic.RandomizedL20_2SourceWitness.source_loss_pos n

/-- The L20.4 loss of the Wave-68 definition is strictly positive. -/
theorem l20_4Witness_loss_pos (l21 : Wave27L21Inputs) (n : ℕ) :
    0 < (l20_4Witness l21).toSubexpLeaf.loss n :=
  Cogentic.RandomizedL19L20FromEpoch.l20_4OfElliptic_loss_pos
    (l21InputsOfResidual l21) n

/-- **No loss is zero**: the five replaced losses are all strictly positive at
every scale. -/
theorem wave68_no_loss_zero (l21 : Wave27L21Inputs) (n : ℕ) :
    0 < (l19Witness.toL19FullCertificate).toL19Inputs.poisson.loss n ∧
      0 < (l19Witness.toL19FullCertificate).toL19Inputs.zeroMode.loss n ∧
        0 < (l19Witness.toL19FullCertificate).toL19Inputs.thin.loss n ∧
          0 < (wave14L20_2Leaf l20_2Witness).loss n ∧
            0 < (l20_4Witness l21).toSubexpLeaf.loss n :=
  ⟨l19Witness_poisson_loss_pos n, l19Witness_zeroMode_loss_pos n,
    l19Witness_thin_loss_pos n, l20_2Witness_loss_pos n,
    l20_4Witness_loss_pos l21 n⟩

/-- The corresponding non-vanishing statements. -/
theorem wave68_losses_ne_zero (l21 : Wave27L21Inputs) (n : ℕ) :
    (l19Witness.toL19FullCertificate).toL19Inputs.poisson.loss n ≠ 0 ∧
      (l19Witness.toL19FullCertificate).toL19Inputs.zeroMode.loss n ≠ 0 ∧
        (l19Witness.toL19FullCertificate).toL19Inputs.thin.loss n ≠ 0 ∧
          (wave14L20_2Leaf l20_2Witness).loss n ≠ 0 ∧
            (l20_4Witness l21).toSubexpLeaf.loss n ≠ 0 :=
  ⟨ne_of_gt (l19Witness_poisson_loss_pos n),
    ne_of_gt (l19Witness_zeroMode_loss_pos n),
    ne_of_gt (l19Witness_thin_loss_pos n),
    ne_of_gt (l20_2Witness_loss_pos n),
    ne_of_gt (l20_4Witness_loss_pos l21 n)⟩

/-- **The Wave-68 ledger total is strictly positive at every scale.**  All
twelve summands are nonnegative; the L20.2 term is strictly positive. -/
theorem wave68Slots_total_pos (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l21 : Wave27L21Inputs)
    (l27_data : L27_1SupportInputs) (l27_core : Wave58L27Inputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) (n : ℕ) :
    0 < (wave68Slots line l21 l27_data l27_core l30 l34 p1).total n := by
  rw [wave68Slots_total_eq]
  have h18 : 0 ≤ (paperCertificate line).toInputs.loss n :=
    (paperCertificate line).toInputs.loss_nonneg n
  have h19a :
      0 ≤ (l19Witness.toL19FullCertificate).toL19Inputs.poisson.loss n :=
    (l19Witness.toL19FullCertificate).toL19Inputs.poisson.loss_nonneg n
  have h19b :
      0 ≤ (l19Witness.toL19FullCertificate).toL19Inputs.zeroMode.loss n :=
    (l19Witness.toL19FullCertificate).toL19Inputs.zeroMode.loss_nonneg n
  have h19c :
      0 ≤ (l19Witness.toL19FullCertificate).toL19Inputs.thin.loss n :=
    (l19Witness.toL19FullCertificate).toL19Inputs.thin.loss_nonneg n
  have h202 : 0 < (wave14L20_2Leaf l20_2Witness).loss n :=
    l20_2Witness_loss_pos n
  have h204 : 0 ≤ (l20_4Witness l21).toSubexpLeaf.loss n :=
    (l20_4Witness l21).toSubexpLeaf.loss_nonneg n
  have h212 : 0 ≤ (wave14L21_2Leaf l21.toL21_2LeafData).loss n :=
    (wave14L21_2Leaf l21.toL21_2LeafData).loss_nonneg n
  have h27 : 0 ≤ l27_core.toRatedLeaf.loss n :=
    l27_core.toRatedLeaf.loss_nonneg n
  have h30 : 0 ≤ l30.toSubexpLeaf.loss n := l30.toSubexpLeaf.loss_nonneg n
  have h34 : 0 ≤ (l34.ratedLeaf line).loss n := (l34.ratedLeaf line).loss_nonneg n
  have h4 : 0 ≤ (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget).loss n :=
    (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget).loss_nonneg n
  have hp1 : 0 ≤ (wave14P1Leaf p1).loss n := (wave14P1Leaf p1).loss_nonneg n
  linarith

/-- The Wave-68 ledger total never vanishes. -/
theorem wave68Slots_total_ne_zero (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l21 : Wave27L21Inputs)
    (l27_data : L27_1SupportInputs) (l27_core : Wave58L27Inputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) (n : ℕ) :
    (wave68Slots line l21 l27_data l27_core l30 l34 p1).total n ≠ 0 :=
  ne_of_gt (wave68Slots_total_pos line l21 l27_data l27_core l30 l34 p1 n)

end Cogentic.RandomizedL19L20Concrete

/-! ## Axiom audit -/

namespace Cogentic.RandomizedL19L20Concrete

#print axioms l19Witness
#print axioms l20_2Witness
#print axioms l21InputsOfResidual
#print axioms l20_4Witness
#print axioms wave68Slots
#print axioms wave68Slots_eq_wave58Slots
#print axioms wave68Slots_total_eq
#print axioms PaperResidualFor68.l19
#print axioms PaperResidualFor68.l20_2
#print axioms PaperResidualFor68.l20_4
#print axioms PaperResidualFor68.wave68Slots_eq
#print axioms PaperResidualFor68.toPaperResidualFor58
#print axioms PaperResidualFor68.toPaperResidualFor58_ledger
#print axioms PaperResidualFor68.toFullyDischargedInputs
#print axioms PaperResidualFor68.toFullyDischargedInputs_eq_composed
#print axioms serialized_assembled_balancedEnvelopeInfimum_from_wave68Inputs
#print axioms wave68RemainingFieldNames_exact
#print axioms wave68RemainingFieldNames_length
#print axioms wave68_removed_names_exact
#print axioms wave68_no_bundle_residuals
#print axioms wave68FieldNames_length
#print axioms wave68_no_bundle_fields
#print axioms wave68_no_loss_zero
#print axioms wave68_losses_ne_zero
#print axioms wave68Slots_total_pos

end Cogentic.RandomizedL19L20Concrete
