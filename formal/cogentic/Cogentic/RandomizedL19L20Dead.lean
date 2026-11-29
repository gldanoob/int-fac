import Cogentic.RandomizedPaperEndpointWave55

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# Wave 56: the L19 / L20.2 / L20.4 certificate bundles are dead beyond their leaves

Wave 55 (`Cogentic.RandomizedPaperEndpointWave55`) still stores three full
*certificate bundles* in its residual record:

```
l19   : Wave15L19Inputs          -- Poisson/energy, zero mode, thin lattice data
l20_2 : SaddleConcentrationSource -- finite-cell concentration source
l20_4 : Wave14L20_4Source         -- child-root-conditioned two-point source
```

The ledger `wave55Slots` reads them as

```
l19.toL19FullCertificate  -> l19.toL19Inputs.poisson / zeroMode / thin  -> .loss
wave14L20_2Leaf l20_2                                               -> .loss
l20_4.toSubexpLeaf                                                  -> .loss
```

and the endpoint consumes the `FullyDischargedInputs` produced by
`PaperResidualFor55.toFullyDischargedInputs`.

## 1. The ledger trace: only the three L19 losses, and two leaf losses

`fullyDischargedSlots` is `dischargedSlots` at `l19.toL19Inputs`, and
`dischargedSlots` is a twelve-way case split whose L19 branches are literally
`l19.poisson.loss`, `l19.zeroMode.loss`, `l19.thin.loss`; the L20.2 and L20.4
branches are `l20_2.loss` and `l20_4.loss`.  **No other certificate field is
read.**  `leafSlots` below makes the twelve projections explicit at the leaf
level and `fullyDischargedSlots_eq_leafSlots` proves the ledger is
definitionally `leafSlots` at the three L19 leaves.

## 2. The endpoint trace: the `paper` fields are live

The endpoint does **not** see the raw certificates as data: `FullyDischargedInputs`
→ `toDischargedInputs` → `toPaperAnalyticAssumptions` projects

* `l19.toL19Inputs.leaves.l19_4/l19_5/l19_6` (`SubexpLeaf`),
* `l20_2` (`ConcentrationLeaf`),
* `l20_4` (`SubexpLeaf`),

and then `PaperEndpointInputs.toEpochAnalyticInputs` → `toC5Inputs` →
`PaperAnalyticAssumptions.slot_le` closes each C5 slot by the leaf's own
`slot`:

```
SubexpLeaf.slot h      = h.paper 2 _                 -- L19.4, L19.5, L19.6, L20.4
ConcentrationLeaf.slot = h.paper (with a, a_pos)     -- L20.2
```

So the *losses alone* are not enough at the endpoint: the `paper` proof field of
each leaf is read (`C.poisson.subexpLoss`, `C.zeroModeInputs.subexpLoss`,
`C.thinInputs.subexpLoss` for L19; `S.paper_bound` for L20.2).  That proof is
supported by the certificate's non-loss fields (`M₁`, `M₂`, `Dnum`, `Dden`, the
adapters, `cell`, `one_point`, `two_point`, ...).  The exact live chain is
recorded in §6 (`l19_4_paper_eq`, `l19_5_paper_eq`, `l19_6_paper_eq`, and the
`*_slot_le` theorems).

### Field-level accounting inside the L19 bundle

* **Live through the loss function.**  `I.actual` and `I.nu` determine the
  L19.4 loss `|actual - nu|`; `zeroMode`, `mu`, `cz`, `cq` determine the L19.5
  loss `max 0 (zeroMode/mu² - exp ((cz+2cq) log D))`; `thinData.thin` and
  `thinData.smallDet` determine the L19.6 loss `thin + smallDet`.
* **Live through `paper` only.**  The marginal certificates `M₁`, `M₂` and the
  adapters `hc₁, hη₁, hE₁, hc₂, hη₂, hE₂`, the numerator/denominator
  certificates `Dnum`, `Dden`, and the remaining proof fields of `I`, `zeroMode`
  and `thinData` support `poisson.subexpLoss` / `zeroModeInputs.subexpLoss` /
  `thinInputs.subexpLoss`; they do not change any loss
  (`L19FullCertificate.poisson_loss_eq` and `l19_4_loss_eq_I_loss` below).
* **Dead at the endpoint once the leaf is stored.**  Once the three
  `SubexpLeaf`s (loss + `loss_nonneg` + `paper`) are stored, no field of the
  bundle is read again; `loss_nonneg` itself is not read by the C5 ledger or the
  endpoint.

## 3. The Wave-56 record

Since the live endpoint data is precisely the leaf (loss + nonnegativity +
`paper`) and for L20.2 the `ConcentrationLeaf` (which additionally carries
`a`, `a_pos`), the three bundles can be replaced by

* `l19_4 l19_5 l19_6 : SubexpLeaf`,
* `l20_2 : ConcentrationLeaf`,
* `l20_4 : SubexpLeaf`.

`PaperResidualFor56` does exactly this; `wave56Slots` is the twelve-slot ledger
at those leaves, and `wave56Slots_certificate_eq` proves that, at a certificate
bundle, it *is* the Wave-55 ledger (`rfl`).  Every other field of
`PaperResidualFor55` (`l21`, `l27_data`, `l27_core`, `l30`, `l34`, `p1`,
C1–C4, `concrete`, `concrete_eq`, `c5Data`, `loss_le`) is kept verbatim.

The endpoint `PaperResidualFor56 → PaperEndpointInputs` is built directly
(`toPaperEndpointInputs`), and the Wave-56 endpoint
`serialized_assembled_balancedEnvelopeInfimum_from_wave56Inputs` is proved.

## 4. Why not a literal `PaperResidualFor56 → FullyDischargedInputs`?

`FullyDischargedInputs.l19` is a *full* `L19FullCertificate`; its losses are
computed from the certificate's numeric fields (`loss = |actual - nu|`,
`max 0 (zeroMode / mu² - K)`, `thin + smallDet`).  A leaf stores only the loss
function, so no total map can rebuild a certificate from it.  What is true, and
is what the endpoint uses, is that `FullyDischargedInputs` reaches the endpoint
only through the leaf image.  We therefore provide the literal map

```
toFullyDischargedInputs (I : PaperResidualFor56 ...)
    (C : L19FullCertificate)
    (h4 : C.toL19Inputs.leaves.l19_4 = I.l19_4) ...
    : FullyDischargedInputs E D
```

(the certificate is exactly the datum the Wave-56 record no longer stores), and
its instantiation at the Wave-55 transport,
`ofWave55_toFullyDischargedInputs`, for which `h4, h5, h6` are `rfl`.  The
paper record it produces is definitionally the Wave-55 fully discharged paper
record (`ofWave55_toFullyDischargedInputs_paper_eq`), which is the precise
statement that the endpoint is unchanged.

## 5. Residual list

`wave56RemainingFieldNames` is the Wave-55 list with `l19` replaced by its three
leaves `l19_4`, `l19_5`, `l19_6`: 34 entries.  No `sorry`, `admit`, `axiom`, or
`native_decide` is used, and no loss, probability, count or error is set to
zero.
-/

noncomputable section

namespace Cogentic.RandomizedL19L20Dead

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
open Cogentic.RandomizedPaperL18_4
open Cogentic.RandomizedPaperLeafStatements
open Cogentic.RandomizedPreprocessing
open Cogentic.RandomizedSerializedDriver
open Cogentic.RandomizedUniversalSchedule
open Cogentic.RandomizedWave17Audit
open Cogentic.RandomizedL34NoZeroFree
open Cogentic.RandomizedL30DeadFields
open Cogentic.RandomizedL27HurwitzDead
open Cogentic.RandomizedPaperEndpointWave55

universe u v

/-! ## 1. The ledger at the leaf level -/

/-- The C5 loss ledger with the L19.4, L19.5, L19.6, L20.2 and L20.4 slots read
from their `SubexpLeaf`/`ConcentrationLeaf` records.  Every one of the five
slots is literally the leaf's `loss`; no other field of a leaf or of a
certificate behind it is read. -/
noncomputable def leafSlots
    (l18_4 : SubexpLeaf) (l19_4 l19_5 l19_6 : SubexpLeaf)
    (l20_2 : ConcentrationLeaf) (l20_4 : SubexpLeaf)
    (l21_2 : RatedLeaf) (l27_1 : RatedLeaf) (l30 : SubexpLeaf)
    (l34 : RatedLeaf) (l4_l25_l36 : AlgebraicLeaf) (p1 : P1Leaf) :
    C5LossSlots
  | .rationalGoodEnvironments => l18_4.loss
  | .poissonQuotient => l19_4.loss
  | .idealZeroMode => l19_5.loss
  | .thinPairs => l19_6.loss
  | .interiorConcentration => l20_2.loss
  | .topChildLaw => l20_4.loss
  | .ellipticExceptional => l21_2.loss
  | .ecmRecognition => l27_1.loss
  | .genusTwoPartialFactorer => l30.loss
  | .characterSeparation => l34.loss
  | .classGroupGenus => l4_l25_l36.loss
  | .prepass => p1.loss

/-- The leaf-level ledger, term by term. -/
theorem leafSlots_total_eq
    (l18_4 : SubexpLeaf) (l19_4 l19_5 l19_6 : SubexpLeaf)
    (l20_2 : ConcentrationLeaf) (l20_4 : SubexpLeaf)
    (l21_2 : RatedLeaf) (l27_1 : RatedLeaf) (l30 : SubexpLeaf)
    (l34 : RatedLeaf) (l4_l25_l36 : AlgebraicLeaf) (p1 : P1Leaf) (n : ℕ) :
    (leafSlots l18_4 l19_4 l19_5 l19_6 l20_2 l20_4 l21_2 l27_1 l30 l34
        l4_l25_l36 p1).total n =
      l18_4.loss n + l19_4.loss n + l19_5.loss n + l19_6.loss n +
        l20_2.loss n + l20_4.loss n + l21_2.loss n + l27_1.loss n +
        l30.loss n + l34.loss n + l4_l25_l36.loss n + p1.loss n := by
  simp (config := { decide := true }) [C5LossSlots.total, allC5Leaves, leafSlots]
  ring

/-- **The ledger is definitionally the leaf ledger.**  Reading the three L19
losses through `l19.toL19Inputs.leaves` changes nothing: the extra certificate
fields of `L19FullCertificate` are dead at the ledger. -/
theorem fullyDischargedSlots_eq_leafSlots
    (l18_4 : L18_4Certificate) (l19 : L19FullCertificate)
    (l20_2 : ConcentrationLeaf) (l20_4 : SubexpLeaf)
    (l21_2 : RatedLeaf) (l27_1 : RatedLeaf) (l30 : SubexpLeaf)
    (l34 : RatedLeaf) (l4_l25_l36 : AlgebraicLeaf) (p1 : P1Leaf) :
    fullyDischargedSlots l18_4 l19 l20_2 l20_4 l21_2 l27_1 l30 l34
        l4_l25_l36 p1 =
      leafSlots l18_4.toInputs.toSubexpLeaf
        l19.toL19Inputs.leaves.l19_4 l19.toL19Inputs.leaves.l19_5
        l19.toL19Inputs.leaves.l19_6 l20_2 l20_4 l21_2 l27_1 l30 l34
        l4_l25_l36 p1 := by
  funext k n
  cases k <;> rfl

/-! ## 2. The Wave-56 ledger -/

/-- **The Wave-56 ledger.**  It is `leafSlots` at the L18.4 paper certificate
and the leaves `l19_4/l19_5/l19_6`, `l20_2`, `l20_4`. -/
noncomputable def wave56Slots {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine)
    (l19_4 l19_5 l19_6 : SubexpLeaf) (l20_2 : ConcentrationLeaf)
    (l20_4 : SubexpLeaf) (l21 : Wave27L21Inputs)
    (l27_data : L27_1SupportInputs) (l27_core : Wave54L27Inputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave50L34Inputs K ι N χ)
    (p1 : SubexpPrepassInput) : C5LossSlots :=
  leafSlots (paperCertificate line).toInputs.toSubexpLeaf l19_4 l19_5 l19_6
    l20_2 l20_4 (wave14L21_2Leaf l21.toL21_2LeafData) l27_core.toRatedLeaf
    l30.toSubexpLeaf (l34.ratedLeaf line)
    (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget) (wave14P1Leaf p1)

/-- **The Wave-56 ledger, term by term.**  The three L19 terms are exactly the
three `SubexpLeaf` losses; the L20.2 and L20.4 terms are their leaf losses. -/
theorem wave56Slots_total_eq {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine)
    (l19_4 l19_5 l19_6 : SubexpLeaf) (l20_2 : ConcentrationLeaf)
    (l20_4 : SubexpLeaf) (l21 : Wave27L21Inputs)
    (l27_data : L27_1SupportInputs) (l27_core : Wave54L27Inputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave50L34Inputs K ι N χ)
    (p1 : SubexpPrepassInput) (n : ℕ) :
    (wave56Slots line l19_4 l19_5 l19_6 l20_2 l20_4 l21 l27_data l27_core
        l30 l34 p1).total n =
      (paperCertificate line).toInputs.loss n +
        l19_4.loss n + l19_5.loss n + l19_6.loss n +
        l20_2.loss n + l20_4.loss n +
        (wave14L21_2Leaf l21.toL21_2LeafData).loss n +
        l27_core.toRatedLeaf.loss n +
        l30.toSubexpLeaf.loss n + (l34.ratedLeaf line).loss n +
        (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget).loss n +
        (wave14P1Leaf p1).loss n := by
  rw [wave56Slots]
  rw [leafSlots_total_eq]
  rfl

/-- **The Wave-56 ledger at a certificate bundle is the Wave-55 ledger.**  Every
certificate field other than the three L19 losses is invisible: the two sides
are definitionally equal. -/
theorem wave56Slots_certificate_eq {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_core : Wave54L27Inputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave50L34Inputs K ι N χ)
    (p1 : SubexpPrepassInput) :
    wave56Slots line
        l19.toL19FullCertificate.toL19Inputs.leaves.l19_4
        l19.toL19FullCertificate.toL19Inputs.leaves.l19_5
        l19.toL19FullCertificate.toL19Inputs.leaves.l19_6
        (wave14L20_2Leaf l20_2) l20_4.toSubexpLeaf l21 l27_data l27_core
        l30 l34 p1 =
      wave55Slots line l19 l20_2 l20_4 l21 l27_data l27_core l30 l34 p1 := by
  funext k n
  cases k <;> rfl

/-- The L19.4 loss is exactly `|actual - nu|` of the Poisson certificate. -/
theorem wave56Slots_l19_4_loss_eq (l19 : L19FullCertificate) (n : ℕ) :
    l19.toL19Inputs.leaves.l19_4.loss n = |l19.poisson.actual n - l19.poisson.nu n| :=
  rfl

/-- The L19.5 loss is exactly the zero-mode excess `max 0 (zeroMode/mu² - K)`. -/
theorem wave56Slots_l19_5_loss_eq (l19 : L19FullCertificate) (n : ℕ) :
    l19.toL19Inputs.leaves.l19_5.loss n =
      max 0 (l19.zeroModeInputs.zeroMode n / l19.zeroModeInputs.mu n ^ 2 -
        l19.zeroModeInputs.K n) :=
  rfl

/-- The L19.6 loss is exactly `thin + smallDet`. -/
theorem wave56Slots_l19_6_loss_eq (l19 : L19FullCertificate) (n : ℕ) :
    l19.toL19Inputs.leaves.l19_6.loss n =
      l19.thinInputs.thin n + l19.thinInputs.smallDet n :=
  rfl

/-! ## 3. The Wave-56 residual record -/

/-- **The Wave-56 residual record.**

The three certificate bundles of `PaperResidualFor55` are replaced by their
leaf data:

* `l19 : Wave15L19Inputs` becomes `l19_4 l19_5 l19_6 : SubexpLeaf`
  (the three `toSubexpLeaf`s of `l19.toL19FullCertificate.toL19Inputs`);
* `l20_2 : SaddleConcentrationSource` becomes `l20_2 : ConcentrationLeaf`
  (`wave14L20_2Leaf`);
* `l20_4 : Wave14L20_4Source` becomes `l20_4 : SubexpLeaf`
  (`l20_4.toSubexpLeaf`).

Everything else is the Wave-55 field verbatim. -/
structure PaperResidualFor56 (line : DirichletLZerosOnLine)
    (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i))
    (E : ∀ n, 3 ≤ n → HardEpochData n) (D : ℝ) where
  /-- L19.4: the Poisson quotient leaf (loss `|actual - nu|`). -/
  l19_4 : SubexpLeaf
  /-- L19.5: the ideal zero-mode leaf (loss `max 0 (zeroMode/mu² - K)`). -/
  l19_5 : SubexpLeaf
  /-- L19.6: the thin-pair leaf (loss `thin + smallDet`). -/
  l19_6 : SubexpLeaf
  /-- L20.2: interior concentration, as its `ConcentrationLeaf`. -/
  l20_2 : ConcentrationLeaf
  /-- L20.4: the child-root-conditioned two-point leaf. -/
  l20_4 : SubexpLeaf
  /-- The L21.2 analytic input. -/
  l21 : Wave27L21Inputs
  /-- The parent L27.1 ECM data without Hasse. -/
  l27_data : L27_1SupportInputs
  /-- L27 without `fiber` / `p_ge_four`. -/
  l27_core : Wave54L27Inputs l27_data
  /-- L30 with only the H.3 failure data. -/
  l30 : Wave52L30Inputs
  /-- L34 without the dead zero-free/factorization fields. -/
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
  /-- Adapter: the concrete C5 loss is dominated by the Wave-56 ledger. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave56Slots line l19_4 l19_5 l19_6 l20_2 l20_4 l21 l27_data
        l27_core l30 l34 p1).total n

namespace PaperResidualFor56

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **The twelve-leaf paper record of a Wave-56 record.**  It is built from the
three L19 leaves, the L20.2 `ConcentrationLeaf`, the L20.4 leaf and the eight
remaining leaves; the L18.4 leaf is the paper certificate's. -/
noncomputable def toPaperAnalyticAssumptions
    (I : PaperResidualFor56 line K ι N χ E D) : PaperAnalyticAssumptions E D where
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

/-- **The paper ledger is the Wave-56 ledger.** -/
theorem toPaperAnalyticAssumptions_slots
    (I : PaperResidualFor56 line K ι N χ E D) :
    I.toPaperAnalyticAssumptions.slots =
      wave56Slots line I.l19_4 I.l19_5 I.l19_6 I.l20_2 I.l20_4 I.l21
        I.l27_data I.l27_core I.l30 I.l34 I.p1 := by
  funext k n
  cases k <;> rfl

/-- **The `hitMass` bridge, proved from the C5 certificate and `loss_le`.** -/
theorem hitMass_of_inputs (I : PaperResidualFor56 line K ι N χ E D) :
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

/-- **`PaperEndpointInputs` from the Wave-56 record directly.** -/
noncomputable def toPaperEndpointInputs
    (I : PaperResidualFor56 line K ι N χ E D) : PaperEndpointInputs E D where
  paper := I.toPaperAnalyticAssumptions
  c1 := I.c1
  c2 := I.c2
  c3 := I.c3
  c4 := I.c4
  hitMass := I.hitMass_of_inputs

/-- The paper record of the endpoint is the twelve-leaf record. -/
theorem toPaperEndpointInputs_paper_slots
    (I : PaperResidualFor56 line K ι N χ E D) :
    I.toPaperEndpointInputs.paper.slots =
      wave56Slots line I.l19_4 I.l19_5 I.l19_6 I.l20_2 I.l20_4 I.l21
        I.l27_data I.l27_core I.l30 I.l34 I.p1 :=
  I.toPaperAnalyticAssumptions_slots

/-- The record is nonempty as a `PaperEndpointInputs`. -/
theorem nonempty_paperEndpointInputs
    (I : PaperResidualFor56 line K ι N χ E D) :
    Nonempty (PaperEndpointInputs E D) :=
  ⟨I.toPaperEndpointInputs⟩

/-- **The L27 loss of the record is exactly the parent ECM deficit.** -/
theorem l27_loss_eq (I : PaperResidualFor56 line K ι N χ E D) (n : ℕ) :
    I.l27_core.toRatedLeaf.loss n = I.l27_data.loss n := rfl

/-- **The L30 loss of the record is exactly the H.3 failure probability.** -/
theorem l30_loss_eq (I : PaperResidualFor56 line K ι N χ E D) (n : ℕ) :
    I.l30.toSubexpLeaf.loss n = I.l30.failure.failure n := rfl

/-- **The L34 loss of the record is exactly the actual probe miss.** -/
theorem l34_loss_eq (I : PaperResidualFor56 line K ι N χ E D) (n : ℕ) :
    (I.l34.ratedLeaf line).loss n = I.l34.actualMiss n :=
  I.l34.ratedLeaf_loss_eq line n

/-- **A genuine (nonzero) L27 loss wherever the per-curve failure is nonzero.** -/
theorem l27_loss_pos (I : PaperResidualFor56 line K ι N χ E D) {n : ℕ}
    (h : 0 < I.l27_data.splitFail n) : 0 < I.l27_core.toRatedLeaf.loss n :=
  I.l27_core.toRatedLeaf_loss_pos h

/-- The honest class-number residual is still the corrected
`OrderTreeResiduals`. -/
def l27_residuals (I : PaperResidualFor56 line K ι N χ E D) :
    OrderTreeResiduals :=
  I.l27_core.residuals

/-- The conductor residual is still the genuine order-conductor statement. -/
theorem l27_residuals_conductor (I : PaperResidualFor56 line K ι N χ E D) :
    ConductorProductResidual I.l27_core.residuals.classNumber
      I.l27_core.residuals.weight I.l27_core.residuals.L1 :=
  I.l27_core.residuals.conductor

/-- Siegel's lower bound, unchanged. -/
def l27_residuals_siegel (I : PaperResidualFor56 line K ι N χ E D) :
    SiegelLowerResidual I.l27_core.residuals.L1 :=
  I.l27_core.residuals.siegel

/-- **The retained effective Chebotarev residual `cheb`.** -/
theorem l34_cheb (I : PaperResidualFor56 line K ι N χ E D) :
    ChebotarevResidualInput 1 I.l34.cZ (cutoff (chosenT I.l34.discLog))
      I.l34.degree I.l34.count I.l34.liX I.l34.liBeta0 :=
  I.l34.cheb

/-- **The retained range data is exactly the three explicit facts.** -/
theorem l34_range_residual (I : PaperResidualFor56 line K ι N χ E D) :
    (∀ n, 0 < I.l34.degree n) ∧
      (∀ n, I.l34.degree n ≤ I.l34.discLog n) ∧
      (∀ n, Real.exp 1 ≤ I.l34.discLog n) :=
  ⟨I.l34.degree_pos, I.l34.rangeData.degree_le_discLog,
    I.l34.rangeData.discLog_ge_exp_one⟩

/-- The `T⁶` range input is derived, not assumed. -/
theorem l34_range (I : PaperResidualFor56 line K ι N χ E D) :
    ChebotarevT6RangeInput 1 (chosenT I.l34.discLog) I.l34.degree I.l34.discLog :=
  I.l34.toRange

end PaperResidualFor56

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-! ## 4. Transport from Wave 55 -/

/-- **Every Wave-55 record yields a Wave-56 record.**  The three certificate
bundles are replaced by their leaves; no loss changes. -/
noncomputable def ofWave55
    (I : PaperResidualFor55 line K ι N χ E D) :
    PaperResidualFor56 line K ι N χ E D where
  l19_4 := I.l19.toL19FullCertificate.toL19Inputs.leaves.l19_4
  l19_5 := I.l19.toL19FullCertificate.toL19Inputs.leaves.l19_5
  l19_6 := I.l19.toL19FullCertificate.toL19Inputs.leaves.l19_6
  l20_2 := wave14L20_2Leaf I.l20_2
  l20_4 := I.l20_4.toSubexpLeaf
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
    rw [wave56Slots_certificate_eq line I.l19 I.l20_2 I.l20_4 I.l21
      I.l27_data I.l27_core I.l30 I.l34 I.p1]
    exact I.loss_le n hN

/-- The Wave-56 L19.4 leaf is the Wave-55 L19.4 leaf. -/
theorem ofWave55_l19_4
    (I : PaperResidualFor55 line K ι N χ E D) :
    (ofWave55 I).l19_4 =
      I.l19.toL19FullCertificate.toL19Inputs.leaves.l19_4 := rfl

/-- The Wave-56 L19.5 leaf is the Wave-55 L19.5 leaf. -/
theorem ofWave55_l19_5
    (I : PaperResidualFor55 line K ι N χ E D) :
    (ofWave55 I).l19_5 =
      I.l19.toL19FullCertificate.toL19Inputs.leaves.l19_5 := rfl

/-- The Wave-56 L19.6 leaf is the Wave-55 L19.6 leaf. -/
theorem ofWave55_l19_6
    (I : PaperResidualFor55 line K ι N χ E D) :
    (ofWave55 I).l19_6 =
      I.l19.toL19FullCertificate.toL19Inputs.leaves.l19_6 := rfl

/-- The Wave-56 L20.2 leaf is the Wave-55 L20.2 leaf. -/
theorem ofWave55_l20_2
    (I : PaperResidualFor55 line K ι N χ E D) :
    (ofWave55 I).l20_2 = wave14L20_2Leaf I.l20_2 := rfl

/-- The Wave-56 L20.4 leaf is the Wave-55 L20.4 leaf. -/
theorem ofWave55_l20_4
    (I : PaperResidualFor55 line K ι N χ E D) :
    (ofWave55 I).l20_4 = I.l20_4.toSubexpLeaf := rfl

/-- **The ledger is unchanged by the transport** (definitionally). -/
theorem wave56Slots_ofWave55
    (I : PaperResidualFor55 line K ι N χ E D) :
    wave56Slots line (ofWave55 I).l19_4 (ofWave55 I).l19_5 (ofWave55 I).l19_6
        (ofWave55 I).l20_2 (ofWave55 I).l20_4 (ofWave55 I).l21
        (ofWave55 I).l27_data (ofWave55 I).l27_core (ofWave55 I).l30
        (ofWave55 I).l34 (ofWave55 I).p1 =
      wave55Slots line I.l19 I.l20_2 I.l20_4 I.l21 I.l27_data I.l27_core
        I.l30 I.l34 I.p1 :=
  wave56Slots_certificate_eq line I.l19 I.l20_2 I.l20_4 I.l21 I.l27_data
    I.l27_core I.l30 I.l34 I.p1

/-- **The endpoint is unchanged by the transport**: the twelve-leaf paper record
of the Wave-56 transport is definitionally the fully discharged paper record of
the Wave-55 input. -/
theorem ofWave55_toPaperAnalyticAssumptions
    (I : PaperResidualFor55 line K ι N χ E D) :
    (ofWave55 I).toPaperAnalyticAssumptions =
      I.toFullyDischargedInputs.toPaperAnalyticAssumptions := rfl

/-- The endpoint's paper record is definitionally unchanged. -/
theorem ofWave55_toPaperEndpointInputs_paper
    (I : PaperResidualFor55 line K ι N χ E D) :
    (ofWave55 I).toPaperEndpointInputs.paper =
      I.toFullyDischargedInputs.toPaperEndpointInputs.paper := rfl

/-! ### 4b. Recovering literal `FullyDischargedInputs`

A `FullyDischargedInputs` stores a full `L19FullCertificate`; a Wave-56 record
stores only its three leaves.  The certificate cannot be rebuilt from a loss
function, so the literal map takes the certificate as an explicit argument
together with the proof that its leaves are the record's leaves.  At the Wave-55
transport those proofs are `rfl`, giving `ofWave55_toFullyDischargedInputs`. -/

/-- **`PaperResidualFor56 → FullyDischargedInputs`**, given the L19 certificate
whose leaves are the record's leaves. -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor56 line K ι N χ E D) (C : L19FullCertificate)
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
    simpa only [wave56Slots] using I.loss_le n hN

/-- **The Wave-56 → fully discharged map is loss-preserving.**  Its paper record
is exactly the Wave-56 paper record. -/
theorem toFullyDischargedInputs_paper
    (I : PaperResidualFor56 line K ι N χ E D) (C : L19FullCertificate)
    (h4 : C.toL19Inputs.leaves.l19_4 = I.l19_4)
    (h5 : C.toL19Inputs.leaves.l19_5 = I.l19_5)
    (h6 : C.toL19Inputs.leaves.l19_6 = I.l19_6) :
    (toFullyDischargedInputs I C h4 h5 h6).toPaperAnalyticAssumptions =
      I.toPaperAnalyticAssumptions := by
  simp only [toFullyDischargedInputs,
    FullyDischargedInputs.toPaperAnalyticAssumptions,
    FullyDischargedInputs.toDischargedInputs,
    DischargedPaperEndpointInputs.toPaperAnalyticAssumptions,
    PaperResidualFor56.toPaperAnalyticAssumptions,
    paperAssumptions_of_L18_4Inputs,
    PaperAnalyticAssumptionsWithoutL18_4.toPaper, h4, h5, h6]

/-- **The literal Wave-55 → `FullyDischargedInputs` map through Wave 56.**  The
certificate is the one the Wave-55 record already stored; the three leaf
identifications are `rfl`. -/
noncomputable def ofWave55_toFullyDischargedInputs
    (I : PaperResidualFor55 line K ι N χ E D) :
    FullyDischargedInputs E D :=
  toFullyDischargedInputs (ofWave55 I) I.l19.toL19FullCertificate rfl rfl rfl

/-- **The endpoint output of the Wave-56 route is definitionally the Wave-55
fully discharged paper record.** -/
theorem ofWave55_toFullyDischargedInputs_paper_eq
    (I : PaperResidualFor55 line K ι N χ E D) :
    (ofWave55_toFullyDischargedInputs I).toPaperAnalyticAssumptions =
      I.toFullyDischargedInputs.toPaperAnalyticAssumptions := rfl

/-! ## 5. The Wave-56 endpoint -/

/-- **The schedule-indexed form of the Wave-56 record.** -/
abbrev PaperResidualFor56Schedule (line : DirichletLZerosOnLine)
    (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i))
    (E : ∀ _s n, 3 ≤ n → HardEpochData n) (D : ℝ)
    (s : BalancedRationalSchedule) :=
  PaperResidualFor56 line K ι N χ (E s) D

/-- **Wave-56 paper endpoint.**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`,
every balanced-schedule epoch family `E` carrying a `PaperResidualFor56` record,
the kernel driver outputs a permutation of `n.primeFactorsList` with expected
serialized bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

The three certificate bundles are absent: the record stores only the three L19
leaves, the L20.2 concentration leaf, and the L20.4 leaf. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave56Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor56 line K ι N χ (E s) D) →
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

/-- **The Wave-55 endpoint factors through the Wave-56 endpoint.**  The Wave-55
construction and the Wave-56 transport give the same endpoint input record. -/
theorem wave55_endpoint_via_wave56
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
    serialized_assembled_balancedEnvelopeInfimum_from_wave56Inputs line
  refine ⟨k, sound, ?_⟩
  intro K instK instNF ι instF instDec N instN χ E hI
  exact hmain K ι N χ E fun s D hvalid => ofWave55 (hI s D hvalid)

/-! ## 6. Dead versus live certificate fields -/

/-! ### 6a. The live chain

The endpoint's C5 slot bounds are exactly the leaves' `paper` fields.  For
L19.4/L19.5/L19.6 these are the certificate's `subexpLoss` proofs; the
certificate's remaining fields are only their proof support, and none of them
moves the loss. -/

/-- **L19.4 is live only through `subexpLoss`.** -/
theorem l19_4_paper_eq (C : L19FullCertificate) :
    C.toL19Inputs.leaves.l19_4.paper = C.poisson.subexpLoss := rfl

/-- **L19.5 is live only through `subexpLoss`.** -/
theorem l19_5_paper_eq (C : L19FullCertificate) :
    C.toL19Inputs.leaves.l19_5.paper = C.zeroModeInputs.subexpLoss := rfl

/-- **L19.6 is live only through `subexpLoss`.** -/
theorem l19_6_paper_eq (C : L19FullCertificate) :
    C.toL19Inputs.leaves.l19_6.paper = C.thinInputs.subexpLoss := rfl

/-- The L19.4 loss is the assembled Poisson loss. -/
theorem l19_4_loss_eq_poisson_loss (C : L19FullCertificate) :
    C.toL19Inputs.leaves.l19_4.loss = C.poisson.loss := rfl

/-- **The L19.4 loss is the literal Poisson loss `|actual - nu|` of `C.I`.**  The
marginal, numerator and denominator certificates do not move it. -/
theorem l19_4_loss_eq_I_loss (C : L19FullCertificate) :
    C.toL19Inputs.leaves.l19_4.loss = C.I.loss := rfl

/-- **The L19.6 loss of the Wave-15 bundle is read from `thinData`.** -/
theorem l19_6_loss_eq_thinData (C : Wave15L19Inputs) (n : ℕ) :
    C.toL19FullCertificate.toL19Inputs.leaves.l19_6.loss n =
      C.thinData.thin n + C.thinData.smallDet n :=
  C.thin_loss_eq n

/-- **The L20.2 loss is the genuine normalized cell discrepancy.** -/
theorem l20_2_loss_eq (S : SaddleConcentrationSource) (n : ℕ) :
    (wave14L20_2Leaf S).loss n =
      |(S.cell n).mean (S.cell n).f - (S.cell n).mean (S.cell n).proxy| /
        paperSaddleMass n :=
  S.loss_eq n

/-- **The L20.4 loss is the assembled genuine deficit of the sourced data.** -/
theorem l20_4_loss_eq (S : Wave14L20_4Source) (n : ℕ) :
    S.toSubexpLeaf.loss n =
      @L20_4SourcedLeafInputs.loss S.Ω S.P S.instΩ S.instP S.data n :=
  S.loss_eq n

/-- The Wave-56 paper ledger's L19.4 slot is the stored `SubexpLeaf.loss`. -/
theorem slots_l19_4_eq (I : PaperResidualFor56 line K ι N χ E D) (n : ℕ) :
    I.toPaperAnalyticAssumptions.slots .poissonQuotient n = I.l19_4.loss n := rfl

/-- The Wave-56 paper ledger's L19.5 slot is the stored `SubexpLeaf.loss`. -/
theorem slots_l19_5_eq (I : PaperResidualFor56 line K ι N χ E D) (n : ℕ) :
    I.toPaperAnalyticAssumptions.slots .idealZeroMode n = I.l19_5.loss n := rfl

/-- The Wave-56 paper ledger's L19.6 slot is the stored `SubexpLeaf.loss`. -/
theorem slots_l19_6_eq (I : PaperResidualFor56 line K ι N χ E D) (n : ℕ) :
    I.toPaperAnalyticAssumptions.slots .thinPairs n = I.l19_6.loss n := rfl

/-- The Wave-56 paper ledger's L20.2 slot is the stored `ConcentrationLeaf.loss`. -/
theorem slots_l20_2_eq (I : PaperResidualFor56 line K ι N χ E D) (n : ℕ) :
    I.toPaperAnalyticAssumptions.slots .interiorConcentration n = I.l20_2.loss n :=
  rfl

/-- The Wave-56 paper ledger's L20.4 slot is the stored `SubexpLeaf.loss`. -/
theorem slots_l20_4_eq (I : PaperResidualFor56 line K ι N χ E D) (n : ℕ) :
    I.toPaperAnalyticAssumptions.slots .topChildLaw n = I.l20_4.loss n := rfl

/-- **The live C5 bounds of the five replaced leaves.**  Each is closed by the
leaf's `paper` field (`SubexpLeaf.slot` / `ConcentrationLeaf.slot`), which is the
only place the certificate's non-loss data is read. -/
theorem live_slot_bounds (I : PaperResidualFor56 line K ι N χ E D) :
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

/-! ### 6b. The dead fields -/

/-- The fields of `Wave15L19Inputs` that the Wave-56 record drops *as fields*.
At the ledger only the three loss functions they induce are read; at the
endpoint only the three `paper` proofs they support are read.  (`I.actual`,
`I.nu`, the zero-mode numeric fields and `thinData` survive inside the three
loss functions; the rest survive inside `paper`.) -/
def removedL19CertificateFields : List String :=
  ["I", "M₁", "M₂", "hc₁", "hη₁", "hE₁", "hc₂", "hη₂", "hE₂", "Dnum", "Dden",
   "zeroMode", "thinData", "thin_W"]

theorem removedL19CertificateFields_length :
    removedL19CertificateFields.length = 14 := rfl

/-- The fields of the three L19 leaves that replace the bundle. -/
def l19LeafFieldNames : List String := ["loss", "loss_nonneg", "paper"]

theorem l19LeafFieldNames_length : l19LeafFieldNames.length = 3 := rfl

/-- The fields of `SaddleConcentrationSource` that the Wave-56 record drops. -/
def removedL20_2SourceFields : List String :=
  ["a", "a_eq", "L", "charError", "cChar", "cL", "L_nonneg", "cL_nonneg",
   "L_upper", "char_sum", "cell", "mean_eq", "one_point", "two_point"]

theorem removedL20_2SourceFields_length :
    removedL20_2SourceFields.length = 14 := rfl

/-- The fields of `ConcentrationLeaf` that replace the source. -/
def l20_2LeafFieldNames : List String := ["loss", "loss_nonneg", "a", "a_pos", "paper"]

theorem l20_2LeafFieldNames_length : l20_2LeafFieldNames.length = 5 := rfl

/-- The fields of `Wave14L20_4Source` that the Wave-56 record drops. -/
def removedL20_4SourceFields : List String := ["Ω", "P", "instΩ", "instP", "data"]

theorem removedL20_4SourceFields_length : removedL20_4SourceFields.length = 5 := rfl

/-- The fields of the L20.4 `SubexpLeaf` that replace the source. -/
def l20_4LeafFieldNames : List String := ["loss", "loss_nonneg", "paper"]

theorem l20_4LeafFieldNames_length : l20_4LeafFieldNames.length = 3 := rfl

/-- **The `Wave15L19Inputs` bundle is dead beyond the three losses at the
ledger**: the Wave-56 ledger at the extracted leaves is the Wave-55 ledger. -/
theorem l19_bundle_dead_at_ledger {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_core : Wave54L27Inputs l27_data)
    (l30 : Wave52L30Inputs) (l34 : Wave50L34Inputs K ι N χ)
    (p1 : SubexpPrepassInput) (n : ℕ) :
    (wave56Slots line
        l19.toL19FullCertificate.toL19Inputs.leaves.l19_4
        l19.toL19FullCertificate.toL19Inputs.leaves.l19_5
        l19.toL19FullCertificate.toL19Inputs.leaves.l19_6
        (wave14L20_2Leaf l20_2) l20_4.toSubexpLeaf l21 l27_data l27_core
        l30 l34 p1).total n =
      (wave55Slots line l19 l20_2 l20_4 l21 l27_data l27_core l30 l34
        p1).total n := by
  rw [wave56Slots_certificate_eq line l19 l20_2 l20_4 l21 l27_data l27_core
    l30 l34 p1]

/-- **The L19 pair `Dnum`, `Dden` and the marginal certificates do not move the
Poisson loss**: the loss is `|actual - nu|` before and after their replacement. -/
theorem l19_poisson_loss_independent_of_replacements (C : L19FullCertificate) (n : ℕ) :
    C.toL19Inputs.leaves.l19_4.loss n = |C.I.actual n - C.I.nu n| := rfl

/-! ## 7. Residual accounting -/

/-- The residual list of `PaperResidualFor56`: the Wave-55 list with `l19`
replaced by `l19_4`, `l19_5`, `l19_6`. -/
def wave56RemainingFieldNames : List String :=
  wave55RemainingFieldNames.flatMap
    (fun s => if s = "l19" then ["l19_4", "l19_5", "l19_6"] else [s])

/-- The residual list literally is the displayed list. -/
theorem wave56RemainingFieldNames_exact :
    wave56RemainingFieldNames =
      ["zetaRH", "localCount",
       "conductorProduct", "siegelLower", "θ", "θ_pos",
       "kappa_le", "central_trace", "p_prime", "waterhouse_model",
       "orderCount_dominates_raw",
       "hasseSupport",
       "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
       "budgetArithmetic",
       "cheb", "degree_pos", "degree_le_discLog", "discLog_ge_exp_one",
       "l19_4", "l19_5", "l19_6", "l20_2", "l20_4",
       "c1", "c2", "c3", "c4", "concrete", "p1"] := by
  rw [wave56RemainingFieldNames, wave55RemainingFieldNames_exact]
  decide

theorem wave56RemainingFieldNames_length :
    wave56RemainingFieldNames.length = 34 := by
  rw [wave56RemainingFieldNames_exact]
  decide

/-- **The Wave-56 list is exactly the Wave-55 list with `l19` split.** -/
theorem wave56RemainingFieldNames_eq_wave55_split :
    wave56RemainingFieldNames =
      wave55RemainingFieldNames.flatMap
        (fun s => if s = "l19" then ["l19_4", "l19_5", "l19_6"] else [s]) := rfl

/-- **The `l19` bundle name is gone from the Wave-56 residual list.** -/
theorem wave56_no_l19_bundle_residual :
    wave56RemainingFieldNames.contains "l19" = false := by
  rw [wave56RemainingFieldNames_exact]
  decide

/-- **All three L19 leaves are present.** -/
theorem wave56_l19_leaves_residual :
    wave56RemainingFieldNames.contains "l19_4" = true ∧
      wave56RemainingFieldNames.contains "l19_5" = true ∧
      wave56RemainingFieldNames.contains "l19_6" = true :=
  ⟨by decide, by decide, by decide⟩

/-- **The L20.2 and L20.4 residuals survive (at the leaf level).** -/
theorem wave56_l20_residuals :
    wave56RemainingFieldNames.contains "l20_2" = true ∧
      wave56RemainingFieldNames.contains "l20_4" = true :=
  ⟨by decide, by decide⟩

/-- **Every Wave-55 residual other than `l19` survives.** -/
theorem wave56_contains_wave55_except_l19 :
    (wave55RemainingFieldNames.filter (fun s => decide (s ≠ "l19"))).all
      (fun s => wave56RemainingFieldNames.contains s) = true := by
  rw [wave55RemainingFieldNames_exact]
  decide

/-- The field names of `PaperResidualFor56` itself. -/
def wave56FieldNames : List String :=
  ["l19_4", "l19_5", "l19_6", "l20_2", "l20_4", "l21", "l27_data", "l27_core",
   "l30", "l34", "p1", "c1", "c2", "c3", "c4", "concrete", "concrete_eq",
   "c5Data", "loss_le"]

theorem wave56FieldNames_length : wave56FieldNames.length = 19 := rfl

/-- **The record carries no single `l19` certificate field.** -/
theorem wave56_no_l19_field :
    wave56FieldNames.contains "l19" = false := by
  decide

/-- **The record carries the three L19 leaves.** -/
theorem wave56_l19_leaf_fields :
    wave56FieldNames.contains "l19_4" = true ∧
      wave56FieldNames.contains "l19_5" = true ∧
      wave56FieldNames.contains "l19_6" = true :=
  ⟨by decide, by decide, by decide⟩

/-- **The three dropped bundles and their sizes.** -/
theorem wave56_dead_bundles :
    removedL19CertificateFields.length = 14 ∧
      removedL20_2SourceFields.length = 14 ∧
      removedL20_4SourceFields.length = 5 ∧
      l19LeafFieldNames = ["loss", "loss_nonneg", "paper"] ∧
      l20_2LeafFieldNames = ["loss", "loss_nonneg", "a", "a_pos", "paper"] ∧
      l20_4LeafFieldNames = ["loss", "loss_nonneg", "paper"] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Cogentic.RandomizedL19L20Dead

/-! ## Axiom audit -/

#print axioms Cogentic.RandomizedL19L20Dead.leafSlots
#print axioms Cogentic.RandomizedL19L20Dead.leafSlots_total_eq
#print axioms Cogentic.RandomizedL19L20Dead.fullyDischargedSlots_eq_leafSlots
#print axioms Cogentic.RandomizedL19L20Dead.wave56Slots
#print axioms Cogentic.RandomizedL19L20Dead.wave56Slots_total_eq
#print axioms Cogentic.RandomizedL19L20Dead.wave56Slots_certificate_eq
#print axioms Cogentic.RandomizedL19L20Dead.wave56Slots_l19_4_loss_eq
#print axioms Cogentic.RandomizedL19L20Dead.wave56Slots_l19_5_loss_eq
#print axioms Cogentic.RandomizedL19L20Dead.wave56Slots_l19_6_loss_eq
#print axioms Cogentic.RandomizedL19L20Dead.PaperResidualFor56.toPaperAnalyticAssumptions
#print axioms Cogentic.RandomizedL19L20Dead.PaperResidualFor56.toPaperAnalyticAssumptions_slots
#print axioms Cogentic.RandomizedL19L20Dead.PaperResidualFor56.hitMass_of_inputs
#print axioms Cogentic.RandomizedL19L20Dead.PaperResidualFor56.toPaperEndpointInputs
#print axioms Cogentic.RandomizedL19L20Dead.PaperResidualFor56.nonempty_paperEndpointInputs
#print axioms Cogentic.RandomizedL19L20Dead.ofWave55
#print axioms Cogentic.RandomizedL19L20Dead.wave56Slots_ofWave55
#print axioms Cogentic.RandomizedL19L20Dead.ofWave55_toPaperAnalyticAssumptions
#print axioms Cogentic.RandomizedL19L20Dead.ofWave55_toPaperEndpointInputs_paper
#print axioms Cogentic.RandomizedL19L20Dead.toFullyDischargedInputs
#print axioms Cogentic.RandomizedL19L20Dead.toFullyDischargedInputs_paper
#print axioms Cogentic.RandomizedL19L20Dead.ofWave55_toFullyDischargedInputs
#print axioms Cogentic.RandomizedL19L20Dead.ofWave55_toFullyDischargedInputs_paper_eq
#print axioms Cogentic.RandomizedL19L20Dead.serialized_assembled_balancedEnvelopeInfimum_from_wave56Inputs
#print axioms Cogentic.RandomizedL19L20Dead.wave55_endpoint_via_wave56
#print axioms Cogentic.RandomizedL19L20Dead.live_slot_bounds
#print axioms Cogentic.RandomizedL19L20Dead.l19_4_paper_eq
#print axioms Cogentic.RandomizedL19L20Dead.l19_5_paper_eq
#print axioms Cogentic.RandomizedL19L20Dead.l19_6_paper_eq
#print axioms Cogentic.RandomizedL19L20Dead.l19_4_loss_eq_poisson_loss
#print axioms Cogentic.RandomizedL19L20Dead.l19_4_loss_eq_I_loss
#print axioms Cogentic.RandomizedL19L20Dead.l19_6_loss_eq_thinData
#print axioms Cogentic.RandomizedL19L20Dead.l20_2_loss_eq
#print axioms Cogentic.RandomizedL19L20Dead.l20_4_loss_eq
#print axioms Cogentic.RandomizedL19L20Dead.l19_bundle_dead_at_ledger
#print axioms Cogentic.RandomizedL19L20Dead.wave56RemainingFieldNames_exact
#print axioms Cogentic.RandomizedL19L20Dead.wave56RemainingFieldNames_length
#print axioms Cogentic.RandomizedL19L20Dead.wave56_no_l19_bundle_residual
#print axioms Cogentic.RandomizedL19L20Dead.wave56_contains_wave55_except_l19
#print axioms Cogentic.RandomizedL19L20Dead.wave56_dead_bundles
