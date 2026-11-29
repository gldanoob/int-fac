import Cogentic.RandomizedPaperEndpointWave58
import Cogentic.RandomizedConcreteC1
import Cogentic.RandomizedC3C4Concrete

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# Wave 59: the concrete-epoch decomposition of `c1`–`c4`

Wave 58 (`Cogentic.RandomizedPaperEndpointWave58`) keeps `c1`, `c2`, `c3`, `c4`
as opaque fields of an `E`-generic record.  Those fields are not extra
number-theoretic assumptions: each is *implied* by a concrete statement about
the underlying `ConcreteEpochData` family, proved by the concrete-epoch modules

* `Cogentic.RandomizedConcreteEpoch`
* `Cogentic.RandomizedConcreteEpochChecks`
* `Cogentic.RandomizedConcreteC1`
* `Cogentic.RandomizedC3C4Concrete`
* `Cogentic.RandomizedC1C2FromConcrete`
* `Cogentic.RandomizedEpochAnalyticInputs`
* `Cogentic.RandomizedConcreteEpochCost`

This file replaces each opaque field by its exact concrete content and proves
the implication.  The record `PaperResidualFor59` therefore has no `c1`, `c2`,
`c3` or `c4` field; `PaperResidualFor59.toFullyDischargedInputs` derives all
four.

## The four decompositions

* `c1 : C1Inputs E` is derived from
  `c1Concrete : ∀ n, (concrete n).GlobalProductIdentity`
  (`ConcreteEpochData.GlobalProductIdentity`, the global modular product
  identity L1) via `ConcreteEpochChecks.c1Inputs_concreteEpoch` and the adapter
  `concrete_eq`.
* `c2 : C2Inputs E` is derived from
  `c2Concrete : ∀ n, (concrete n).HiddenSignSymmetry`
  (`ConcreteEpochData.HiddenSignSymmetry`, the conditional hidden-sign symmetry
  L2–L5) via `ConcreteEpochChecks.c2Inputs_concreteEpoch` and `concrete_eq`.
* `c3 : C3Inputs E` is derived from
  `c3Hyp : ConcreteC3Hypotheses concrete` (the direct-sampler total-variation
  data L6–L10) via `RandomizedConcreteEpochCost.c3Inputs` and `concrete_eq`.
* `c4 : C4Inputs E D` is derived from
  `c4Hyp : ConcreteC4Hypotheses concrete D` (the per-stage public-work weights,
  exponents and mean/weight estimates L11–L16) via
  `RandomizedConcreteEpochCost.c4Inputs` and `concrete_eq`.

The `c4` decomposition is the important correction over a naive reading of
`concreteEpoch`: the opaque `C4Inputs` is *not* false for the record, because an
inhabitant may choose a concrete family with cheap stage costs satisfying
`ConcreteC4Hypotheses`.  The refutation
`RandomizedC3C4Concrete.not_c4Inputs_concreteEpochFamily` applies only to the
specific repaired C1 epoch whose stage `S0` is charged the full root search
`φ(n)`; that family is recorded below as `repairedEpoch`, and no Wave-59
residual claims it satisfies C4.

## Still assumed

* `concrete : ∀ n, ConcreteEpochData n` (the chosen concrete epoch family);
* `concrete_eq : ∀ n hN, E n hN = (concrete n).toHardEpochData` (the adapter);
* `c1Concrete`, `c2Concrete`, `c3Hyp`, `c4Hyp` (the granular residuals above);
* `p1 : SubexpPrepassInput`;
* `l21.zetaRH : RiemannZetaZerosOnLine` and
  `l21.localCount : ShortIntervalSmoothCountLower elementaryX elementaryC
  elementaryX` (inside the unchanged `l21` field);
* and the unchanged L19/L20/L27/L30/L34 leaves.

No `sorry`, `admit`, `axiom`, `native_decide`, or zero-loss is used.
-/

noncomputable section

namespace Cogentic.RandomizedPaperEndpointWave59

open Filter Real
open scoped BigOperators ENNReal Classical
open Cogentic.Randomized
open Cogentic.RandomizedConcreteEpoch
open Cogentic.RandomizedConcreteEpochCost
open Cogentic.RandomizedCostedFactorLaw
open Cogentic.RandomizedEpochAnalyticInputs
open Cogentic.RandomizedEpochAssembly
open Cogentic.RandomizedEpochTV
open Cogentic.RandomizedFactorSerialization
open Cogentic.RandomizedFiniteSupportTV
open Cogentic.RandomizedHiddenOutputLaw
open Cogentic.RandomizedInputDriver
open Cogentic.RandomizedL18_4
open Cogentic.RandomizedL20_2ConcentrationLeaf
open Cogentic.RandomizedL21_2
open Cogentic.RandomizedL21_2LeafAssembly
open Cogentic.RandomizedL27_1
open Cogentic.RandomizedL27ClassNumberTree
open Cogentic.RandomizedL27ConductorTree
open Cogentic.RandomizedL27HurwitzDefined
open Cogentic.RandomizedL27OrderPic
open Cogentic.RandomizedL27OrderResidue
open Cogentic.RandomizedL30DeadFields
open Cogentic.RandomizedL34ChebotarevSides
open Cogentic.RandomizedL34RangeChosen
open Cogentic.RandomizedOneThirdAsymptotic
open Cogentic.RandomizedPaperEndpoint
open Cogentic.RandomizedPaperEndpointDischarged
open Cogentic.RandomizedPaperEndpointFullyDischarged
open Cogentic.RandomizedPaperEndpointWave14
open Cogentic.RandomizedPaperEndpointWave15
open Cogentic.RandomizedPaperEndpointWave24
open Cogentic.RandomizedPaperEndpointWave27
open Cogentic.RandomizedPaperEndpointWave41
open Cogentic.RandomizedPaperEndpointWave57
open Cogentic.RandomizedPaperEndpointWave58
open Cogentic.RandomizedP1Prepass
open Cogentic.RandomizedPreprocessing
open Cogentic.RandomizedSerializedDriver
open Cogentic.RandomizedUniversalSchedule

universe u v

/-! ## 1. Deriving `C1Inputs` and `C2Inputs` from the concrete predicates -/

/-- **C1 transport.**  The concrete global product identity, together with the
adapter `E n hN = (concrete n).toHardEpochData`, gives `C1Inputs E`.  This is
`ConcreteEpochChecks.c1Inputs_concreteEpoch` plus the pointwise rewrite. -/
noncomputable def c1OfConcrete
    {E : ∀ n, 3 ≤ n → HardEpochData n}
    {concrete : ∀ n, ConcreteEpochData n}
    (heq : ∀ n (hN : 3 ≤ n), E n hN = (concrete n).toHardEpochData)
    (hglobal : ∀ n, (concrete n).GlobalProductIdentity) :
    C1Inputs E where
  congruenceCheck := by
    intro n hN hhard
    rw [heq n hN]
    exact (ConcreteEpochChecks.c1Inputs_concreteEpoch (fun n _ => concrete n)
      (fun n _ => hglobal n)).congruenceCheck n hN hhard

/-- **C2 transport.**  The concrete hidden-sign symmetry, together with the
adapter `concrete_eq`, gives `C2Inputs E`.  This is
`ConcreteEpochChecks.c2Inputs_concreteEpoch` plus the pointwise rewrite. -/
noncomputable def c2OfConcrete
    {E : ∀ n, 3 ≤ n → HardEpochData n}
    {concrete : ∀ n, ConcreteEpochData n}
    (heq : ∀ n (hN : 3 ≤ n), E n hN = (concrete n).toHardEpochData)
    (huniform : ∀ n, (concrete n).HiddenSignSymmetry) :
    C2Inputs E where
  hiddenUniform := by
    intro n hN hhard
    rw [heq n hN]
    exact (ConcreteEpochChecks.c2Inputs_concreteEpoch (fun n _ => concrete n)
      (fun n _ => huniform n)).hiddenUniform n hN hhard

/-! ## 2. Deriving `C3Inputs` and `C4Inputs` from the concrete cost hypotheses -/

/-- **C3 transport.**  The concrete direct-sampler total-variation hypotheses
`ConcreteC3Hypotheses` (L6–L10), together with `concrete_eq`, give
`C3Inputs E`.  This is `RandomizedConcreteEpochCost.c3Inputs` plus the
pointwise rewrite; the budget function is carried over unchanged. -/
noncomputable def c3OfConcrete
    {E : ∀ n, 3 ≤ n → HardEpochData n}
    {concrete : ∀ n, ConcreteEpochData n}
    (heq : ∀ n (hN : 3 ≤ n), E n hN = (concrete n).toHardEpochData)
    (H : ConcreteC3Hypotheses concrete) :
    C3Inputs E where
  epsilon := (c3Inputs concrete H).epsilon
  epsilon_nonneg := (c3Inputs concrete H).epsilon_nonneg
  epsilon_le := (c3Inputs concrete H).epsilon_le
  tv_le := by
    intro n hN hhard
    rw [heq n hN]
    simpa only [concreteCostFamily_apply] using
      (c3Inputs concrete H).tv_le n hN hhard

/-- **C4 transport.**  The granular per-stage public-work hypotheses
`ConcreteC4Hypotheses` (L11–L16), together with `concrete_eq`, give
`C4Inputs E D`.  This is `RandomizedConcreteEpochCost.c4Inputs` plus the
pointwise rewrite.  This is the truthful decomposition of the opaque `c4` field:
it does **not** assert anything about the expensive repaired C1 epoch. -/
noncomputable def c4OfConcrete
    {E : ∀ n, 3 ≤ n → HardEpochData n}
    {concrete : ∀ n, ConcreteEpochData n} {D : ℝ}
    (heq : ∀ n (hN : 3 ≤ n), E n hN = (concrete n).toHardEpochData)
    (H : ConcreteC4Hypotheses concrete D) :
    C4Inputs E D where
  work_le := by
    intro δ hδ
    filter_upwards [(c4Inputs concrete H).work_le δ hδ] with n hn
    intro hN hhard
    rw [heq n hN]
    simpa only [concreteCostFamily_apply] using hn hN hhard

/-! ## 3. The Wave-59 record: no opaque `c1`–`c4` fields -/

/-- **The Wave-59 residual record.**

Compared with `PaperResidualFor58`, the fields `c1`, `c2`, `c3` and `c4` are
gone.  They are derived in the namespace below from the granular concrete
fields

* `c1Concrete : ∀ n, (concrete n).GlobalProductIdentity` (L1),
* `c2Concrete : ∀ n, (concrete n).HiddenSignSymmetry` (L2–L5),
* `c3Hyp : ConcreteC3Hypotheses concrete` (L6–L10),
* `c4Hyp : ConcreteC4Hypotheses concrete D` (L11–L16),

together with the adapter `concrete_eq`.

The data fields `concrete` and `concrete_eq` remain: for an arbitrary `E` they
are not theorems, they are the choice of the concrete family and its
identification with `E`. -/
structure PaperResidualFor59 (line : DirichletLZerosOnLine)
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
  /-- The L21.2 analytic input (carrying `zetaRH` and `localCount`). -/
  l21 : Wave27L21Inputs
  /-- The parent L27.1 ECM data without Hasse. -/
  l27_data : L27_1SupportInputs
  /-- L27 with the conductor residual decomposed into order Picard data. -/
  l27_core : Wave58L27Inputs l27_data
  /-- L30 with only the H.3 failure data. -/
  l30 : Wave52L30Inputs
  /-- L34 specialised to the conductor-3 case, with `cheb` derived. -/
  l34 : Wave57L34Inputs line K ι N χ
  /-- P1: the explicit `exp (o(H))`-cost prepass. -/
  p1 : SubexpPrepassInput
  /-- The concrete epoch family underlying the C5 certificate. -/
  concrete : ∀ n, ConcreteEpochData n
  /-- Adapter: the ambient epoch is the concrete family's `toHardEpochData`. -/
  concrete_eq : ∀ n (hN : 3 ≤ n), E n hN = (concrete n).toHardEpochData
  /-- **C1 residual (L1)**: the concrete global product identity. -/
  c1Concrete : ∀ n, (concrete n).GlobalProductIdentity
  /-- **C2 residual (L2–L5)**: the concrete conditional hidden-sign symmetry. -/
  c2Concrete : ∀ n, (concrete n).HiddenSignSymmetry
  /-- **C3 residual (L6–L10)**: the concrete direct-sampler TV data. -/
  c3Hyp : ConcreteC3Hypotheses concrete
  /-- **C4 residual (L11–L16)**: the granular per-stage public-work data. -/
  c4Hyp : ConcreteC4Hypotheses concrete D
  /-- The C5 data assembled by `c5FullOfCount`. -/
  c5Data : Wave15C5Data (fun n _ => concrete n)
  /-- Adapter: the concrete C5 loss is dominated by the Wave-59 ledger. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n) (c5Data.toC5 n hN) ≤
      (wave58Slots line l19 l20_2 l20_4 l21 l27_data l27_core
        l30 l34 p1).total n

namespace PaperResidualFor59

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **The derived C1 of the record**, from the concrete global product
identity. -/
noncomputable def c1 (I : PaperResidualFor59 line K ι N χ E D) :
    C1Inputs E :=
  c1OfConcrete (E := E) (concrete := I.concrete) I.concrete_eq I.c1Concrete

/-- **The derived C2 of the record**, from the concrete hidden-sign symmetry. -/
noncomputable def c2 (I : PaperResidualFor59 line K ι N χ E D) :
    C2Inputs E :=
  c2OfConcrete (E := E) (concrete := I.concrete) I.concrete_eq I.c2Concrete

/-- **The derived C3 of the record**, from the concrete direct-sampler TV
hypotheses. -/
noncomputable def c3 (I : PaperResidualFor59 line K ι N χ E D) :
    C3Inputs E :=
  c3OfConcrete (E := E) (concrete := I.concrete) I.concrete_eq I.c3Hyp

/-- **The derived C4 of the record**, from the granular per-stage public-work
hypotheses.  This is the L11–L16 decomposition, not a refutation. -/
noncomputable def c4 (I : PaperResidualFor59 line K ι N χ E D) :
    C4Inputs E D :=
  c4OfConcrete (E := E) (concrete := I.concrete) (D := D) I.concrete_eq I.c4Hyp

/-- **`PaperResidualFor59 → FullyDischargedInputs` directly.**  The four epoch
checks are the derived `c1`, `c2`, `c3`, `c4`; no opaque C-epoch field and no
vacuous parent record is used. -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor59 line K ι N χ E D) :
    FullyDischargedInputs E D where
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
  concrete := fun n _ => I.concrete n
  concrete_eq := I.concrete_eq
  c5 := I.c5Data.toC5
  loss_le := by
    intro n hN
    simpa only [wave58Slots] using I.loss_le n hN

/-- **The Wave-59 record fills the Wave-58 record** by deriving `c1`–`c4`.
This is the bridge used for the endpoint, whose statement is phrased at
`PaperResidualFor58`. -/
noncomputable def toPaperResidualFor58
    (I : PaperResidualFor59 line K ι N χ E D) :
    PaperResidualFor58 line K ι N χ E D where
  l19 := I.l19
  l20_2 := I.l20_2
  l20_4 := I.l20_4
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
  concrete := fun n _ => I.concrete n
  concrete_eq := I.concrete_eq
  c5Data := I.c5Data
  loss_le := by
    intro n hN
    simpa only [wave58Slots] using I.loss_le n hN

/-- The direct transport keeps the Wave-58 L27 leaf. -/
theorem toFullyDischargedInputs_l27
    (I : PaperResidualFor59 line K ι N χ E D) :
    I.toFullyDischargedInputs.l27_1 = I.l27_core.toRatedLeaf := rfl

/-- The direct transport keeps the Wave-57 L34 leaf. -/
theorem toFullyDischargedInputs_l34
    (I : PaperResidualFor59 line K ι N χ E D) :
    I.toFullyDischargedInputs.l34 = I.l34.ratedLeaf line := rfl

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor59 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

/-- **The L27 loss of the record is exactly the parent ECM deficit.** -/
theorem l27_loss_eq (I : PaperResidualFor59 line K ι N χ E D) (n : ℕ) :
    I.l27_core.toRatedLeaf.loss n = I.l27_data.loss n := rfl

/-- **The L34 loss of the record is exactly the actual probe miss.** -/
theorem l34_loss_eq (I : PaperResidualFor59 line K ι N χ E D) (n : ℕ) :
    (I.l34.ratedLeaf line).loss n = I.l34.actualMiss n :=
  I.l34.ratedLeaf_loss_eq line n

/-- The derived `OrderTreeResiduals` of the record. -/
def l27_residuals (I : PaperResidualFor59 line K ι N χ E D) :
    OrderTreeResiduals :=
  I.l27_core.residuals.toOrderTreeResiduals

/-- **The conductor residual is derived from the order Picard inputs.** -/
theorem l27_residuals_conductor
    (I : PaperResidualFor59 line K ι N χ E D) :
    ConductorProductResidual I.l27_core.residuals.classNumber
      I.l27_core.residuals.weight treeL1 :=
  I.l27_core.residuals.conductorResidual

/-- **The order class-number relation is derived.** -/
theorem l27_orderPicConductorRelation
    (I : PaperResidualFor59 line K ι N χ E D) :
    OrderPicConductorRelation :=
  I.l27_core.residuals.orderPicConductorRelation

/-- **The derived L34 `cheb` of the record.** -/
theorem l34_cheb (I : PaperResidualFor59 line K ι N χ E D) :
    ChebotarevResidualInput (wave57ErrorConstant line) I.l34.cZ
      (cutoff (chosenT I.l34.discLog)) I.l34.degree I.l34.count
      I.l34.liX I.l34.liBeta0 :=
  I.l34.cheb

/-- **The derived range data at the concrete constants.** -/
theorem l34_range_residual (I : PaperResidualFor59 line K ι N χ E D) :
    (∀ n, 0 < I.l34.degree n) ∧
      (∀ n, I.l34.degree n ≤ I.l34.discLog n) ∧
      (∀ n, Real.exp 1 ≤ I.l34.discLog n) :=
  I.l34.range_facts

end PaperResidualFor59

/-! ## 4. The Wave-59 endpoint -/

/-- **Wave-59 paper endpoint.**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`
and every balanced-schedule epoch family `E` carrying a `PaperResidualFor59`
record, the kernel driver outputs a permutation of `n.primeFactorsList` with
expected serialized bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

The C1–C4 slots are derived from the concrete family's granular hypotheses;
only those hypotheses (and the L19/L21/L27/L30/L34/P1 leaves) remain. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave59Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor59 line K ι N χ (E s) D) →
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

/-! ## 5. The repaired C1 epoch and the precise `c4` obstruction

The Wave-59 record is generic over the concrete family `concrete`; this section
records the specific repaired family used by `RandomizedConcreteC1` and the
fact that *that* family cannot also carry `ConcreteC4Hypotheses`.  It is not a
statement about `PaperResidualFor59` for an arbitrary `concrete`. -/

/-- The repaired concrete epoch family of `RandomizedConcreteC1`, whose solver
performs the finite square-root search and hence satisfies C1. -/
abbrev repairedEpoch : ∀ n, 3 ≤ n → HardEpochData n :=
  Cogentic.RandomizedConcreteC1.concreteEpochFamily

/-- C1 is unconditional at the repaired epoch. -/
noncomputable def repairedEpoch_c1 : C1Inputs repairedEpoch :=
  Cogentic.RandomizedConcreteC1.c1Inputs_concreteEpochFamily

/-- The repaired epoch's ideal law is uniform, so the hidden-sign symmetry is
automatic. -/
theorem repairedEpoch_hiddenSignSymmetry (n : ℕ) (hN : 3 ≤ n) :
    (Cogentic.RandomizedConcreteC1.concreteEpoch n hN).HiddenSignSymmetry := by
  haveI : NeZero n := ⟨by omega⟩
  intro t x y _ _ _ _ _ _
  haveI : Nonempty (Cogentic.RandomizedConcreteC1.concreteEpoch n hN).Sample := ⟨x⟩
  change (Cogentic.RandomizedConcreteC1.concreteEpoch n hN).ideal x =
    (Cogentic.RandomizedConcreteC1.concreteEpoch n hN).ideal y
  rw [show (Cogentic.RandomizedConcreteC1.concreteEpoch n hN).ideal =
      PMF.uniformOfFintype
        (Cogentic.RandomizedConcreteC1.concreteEpoch n hN).Sample from rfl]
  rw [PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply]

/-- C2 is unconditional at the repaired epoch. -/
noncomputable def repairedEpoch_c2 : C2Inputs repairedEpoch :=
  ConcreteEpochChecks.c2Inputs_concreteEpoch
    Cogentic.RandomizedConcreteC1.concreteEpoch
    repairedEpoch_hiddenSignSymmetry

/-- C3 is unconditional at the repaired epoch, with budget `ε = 0`. -/
noncomputable def repairedEpoch_c3 : C3Inputs repairedEpoch :=
  Cogentic.RandomizedC3C4Concrete.c3Inputs_concreteEpoch

/-- **C4 is false at the repaired epoch, for every ceiling.**  This is
`RandomizedC3C4Concrete.not_c4Inputs_concreteEpochFamily`: the C1 repair charges
`S0 = φ(n)`, linear on the hard inputs `3p`, while every C4 budget is
subexponential.  Consequently no `ConcreteC4Hypotheses` exists for this
particular family.  This does **not** contradict the Wave-59 record, which
keeps `concrete` and `c4Hyp` arbitrary. -/
theorem repairedEpoch_c4_refuted (D : ℝ) : ¬ C4Inputs repairedEpoch D :=
  Cogentic.RandomizedC3C4Concrete.not_c4Inputs_concreteEpochFamily D

/-- The repaired epoch's mean public work is exactly `φ(n)`, the quantity that
defeats C4. -/
theorem repairedEpoch_mean_pubWork (n : ℕ) (hN : 3 ≤ n) :
    mean (repairedEpoch n hN).actual
        (fun x => ((repairedEpoch n hN).pubWork x : ℝ≥0∞)) =
      ENNReal.ofReal (n.totient : ℝ) :=
  Cogentic.RandomizedC3C4Concrete.mean_pubWork_concreteEpoch n hN

/-! ## 6. Residual accounting -/

/-- **The fields of `PaperResidualFor59`.**  There is no opaque `c1`, `c2`,
`c3` or `c4` field; the four concrete residuals replace them. -/
def wave59FieldNames : List String :=
  ["l19", "l20_2", "l20_4", "l21", "l27_data", "l27_core",
   "l30", "l34", "p1", "concrete", "concrete_eq",
   "c1Concrete", "c2Concrete", "c3Hyp", "c4Hyp", "c5Data", "loss_le"]

theorem wave59FieldNames_length : wave59FieldNames.length = 17 := rfl

/-- **The fields derived for the concrete epoch.** -/
def wave59DerivedFieldNames : List String :=
  ["c1", "c2", "c3", "c4"]

theorem wave59DerivedFieldNames_length :
    wave59DerivedFieldNames.length = 4 := rfl

/-- **`c1`–`c4` are not fields of the Wave-59 record.** -/
theorem wave59_no_opaque_C_fields :
    wave59FieldNames.all
      (fun s => decide (s ≠ "c1" ∧ s ≠ "c2" ∧ s ≠ "c3" ∧ s ≠ "c4")) = true := by
  decide

/-- **The derived fields are present as theorems.** -/
theorem wave59_derived_theorems :
    wave59DerivedFieldNames.contains "c1" = true ∧
      wave59DerivedFieldNames.contains "c2" = true ∧
      wave59DerivedFieldNames.contains "c3" = true ∧
      wave59DerivedFieldNames.contains "c4" = true :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- **The exact Wave-59 residual list.**  It is the Wave-58 list with the four
opaque entries `c1`, `c2`, `c3`, `c4` replaced by the granular concrete
residuals `c1Concrete`, `c2Concrete`, `c3Hyp`, `c4Hyp`, and with the adapter
`concrete_eq` also recorded.  `concrete`, `p1`, `zetaRH` and `localCount`
survive. -/
def wave59RemainingFieldNames : List String :=
  ["zetaRH", "localCount",
   "orderPicSurjective", "orderRelativePicIndex", "siegelLower", "θ", "θ_pos",
   "kappa_le", "central_trace", "p_prime", "waterhouse_model",
   "orderCount_dominates_raw",
   "hasseSupport",
   "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
   "budgetArithmetic",
   "l19", "l20_2", "l20_4",
   "c1Concrete", "c2Concrete", "c3Hyp", "c4Hyp",
   "concrete", "concrete_eq", "p1"]

/-- The residual list literally is the displayed list. -/
theorem wave59RemainingFieldNames_exact :
    wave59RemainingFieldNames =
      ["zetaRH", "localCount",
       "orderPicSurjective", "orderRelativePicIndex", "siegelLower", "θ", "θ_pos",
       "kappa_le", "central_trace", "p_prime", "waterhouse_model",
       "orderCount_dominates_raw",
       "hasseSupport",
       "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
       "budgetArithmetic",
       "l19", "l20_2", "l20_4",
       "c1Concrete", "c2Concrete", "c3Hyp", "c4Hyp",
       "concrete", "concrete_eq", "p1"] := rfl

theorem wave59RemainingFieldNames_length :
    wave59RemainingFieldNames.length = 30 := by
  rw [wave59RemainingFieldNames_exact]
  decide

/-- **The four opaque C-epoch entries are gone from the residual list.** -/
theorem wave59_no_opaque_C_residuals :
    wave59RemainingFieldNames.contains "c1" = false ∧
      wave59RemainingFieldNames.contains "c2" = false ∧
      wave59RemainingFieldNames.contains "c3" = false ∧
      wave59RemainingFieldNames.contains "c4" = false :=
  ⟨by rw [wave59RemainingFieldNames_exact]; decide,
    by rw [wave59RemainingFieldNames_exact]; decide,
    by rw [wave59RemainingFieldNames_exact]; decide,
    by rw [wave59RemainingFieldNames_exact]; decide⟩

/-- **The granular concrete residuals are present.** -/
theorem wave59_granular_C_residuals :
    wave59RemainingFieldNames.contains "c1Concrete" = true ∧
      wave59RemainingFieldNames.contains "c2Concrete" = true ∧
      wave59RemainingFieldNames.contains "c3Hyp" = true ∧
      wave59RemainingFieldNames.contains "c4Hyp" = true :=
  ⟨by rw [wave59RemainingFieldNames_exact]; decide,
    by rw [wave59RemainingFieldNames_exact]; decide,
    by rw [wave59RemainingFieldNames_exact]; decide,
    by rw [wave59RemainingFieldNames_exact]; decide⟩

/-- **The data/adapter fields and the remaining leaves are present.** -/
theorem wave59_assumed_fields :
    wave59RemainingFieldNames.contains "concrete" = true ∧
      wave59RemainingFieldNames.contains "concrete_eq" = true ∧
      wave59RemainingFieldNames.contains "p1" = true ∧
      wave59RemainingFieldNames.contains "zetaRH" = true ∧
      wave59RemainingFieldNames.contains "localCount" = true :=
  ⟨by rw [wave59RemainingFieldNames_exact]; decide,
    by rw [wave59RemainingFieldNames_exact]; decide,
    by rw [wave59RemainingFieldNames_exact]; decide,
    by rw [wave59RemainingFieldNames_exact]; decide,
    by rw [wave59RemainingFieldNames_exact]; decide⟩

/-- **The genuine non-C residuals survive unchanged.** -/
theorem wave59_honest_residuals :
    wave59RemainingFieldNames.contains "orderPicSurjective" = true ∧
      wave59RemainingFieldNames.contains "orderRelativePicIndex" = true ∧
      wave59RemainingFieldNames.contains "siegelLower" = true ∧
      wave59RemainingFieldNames.contains "hasseSupport" = true ∧
      wave59RemainingFieldNames.contains "l19" = true ∧
      wave59RemainingFieldNames.contains "l20_2" = true ∧
      wave59RemainingFieldNames.contains "l20_4" = true :=
  ⟨by rw [wave59RemainingFieldNames_exact]; decide,
    by rw [wave59RemainingFieldNames_exact]; decide,
    by rw [wave59RemainingFieldNames_exact]; decide,
    by rw [wave59RemainingFieldNames_exact]; decide,
    by rw [wave59RemainingFieldNames_exact]; decide,
    by rw [wave59RemainingFieldNames_exact]; decide,
    by rw [wave59RemainingFieldNames_exact]; decide⟩

end Cogentic.RandomizedPaperEndpointWave59

/-! ## Axiom audit -/

#print axioms Cogentic.RandomizedPaperEndpointWave59.c1OfConcrete
#print axioms Cogentic.RandomizedPaperEndpointWave59.c2OfConcrete
#print axioms Cogentic.RandomizedPaperEndpointWave59.c3OfConcrete
#print axioms Cogentic.RandomizedPaperEndpointWave59.c4OfConcrete
#print axioms Cogentic.RandomizedPaperEndpointWave59.PaperResidualFor59.c1
#print axioms Cogentic.RandomizedPaperEndpointWave59.PaperResidualFor59.c2
#print axioms Cogentic.RandomizedPaperEndpointWave59.PaperResidualFor59.c3
#print axioms Cogentic.RandomizedPaperEndpointWave59.PaperResidualFor59.c4
#print axioms Cogentic.RandomizedPaperEndpointWave59.PaperResidualFor59.toFullyDischargedInputs
#print axioms Cogentic.RandomizedPaperEndpointWave59.PaperResidualFor59.toPaperResidualFor58
#print axioms Cogentic.RandomizedPaperEndpointWave59.serialized_assembled_balancedEnvelopeInfimum_from_wave59Inputs
#print axioms Cogentic.RandomizedPaperEndpointWave59.repairedEpoch_c4_refuted
#print axioms Cogentic.RandomizedPaperEndpointWave59.repairedEpoch_mean_pubWork
#print axioms Cogentic.RandomizedPaperEndpointWave59.wave59RemainingFieldNames_exact
#print axioms Cogentic.RandomizedPaperEndpointWave59.wave59RemainingFieldNames_length
#print axioms Cogentic.RandomizedPaperEndpointWave59.wave59_no_opaque_C_residuals
#print axioms Cogentic.RandomizedPaperEndpointWave59.wave59_granular_C_residuals
