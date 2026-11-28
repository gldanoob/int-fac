import Cogentic.RandomizedPaperEndpointWave41
import Cogentic.RandomizedL34ChebReduction

/-!
# Wave 42: the Hasse-free Wave-41 endpoint with the canonical Chebotarev count

Wave 42 combines the strongest currently compiling reductions of all independent
lines:

* **L27.1** is the Wave-41 block `Wave41L27Inputs` over the Hasse-free parent
  `L27_1SupportInputs`.  The kill law is the explicit scalar cover, the curve
  budget and the `log₂` multiplier are the Wave-40 budget arithmetic, the
  Deuring/Lenstra counts are the concrete Waterhouse block, and the numerical
  Hasse interval `hasse` is replaced everywhere by `HasseSupport`.
* **L34** is `Wave39L34CanonicalInputs`: the free cumulative count `count` is
  pinned to `mainOf liX liBeta0`, the residual field `cheb` is derived from the
  range arithmetic (`C > 0` from `C_ge_one`) and the single positivity field
  `cZ_pos`, and the Wave-35 factorization, Wave-37 fixed `β₀ = 1/2`, and
  Wave-38 `rangeArithmetic` are all retained.
* **L30** is Wave 31 with the sharp count derived from the Buchstab estimate and
  the odd-half parity fraction; **L21** is Wave 27 with only the Riemann
  hypothesis and the central short-interval count; **L18.4** is the constructed
  GRH certificate `paperCertificate line`.

The combined record `PaperResidualFor42` differs from `PaperResidualFor41` only
in the L34 leaf type.  It transports to `PaperResidualFor41` by filling the two
removed L34 fields, transports directly to `FullyDischargedInputs`, and yields
the K/E-generic endpoint
`serialized_assembled_balancedEnvelopeInfimum_from_wave42Inputs`.

No `sorry`, `admit`, `axiom`, `native_decide`, and no loss, probability, count
or error is set to zero.  The L34 loss remains exactly the actual probe miss.
-/

set_option linter.unusedVariables false

noncomputable section

namespace Cogentic.RandomizedPaperEndpointWave42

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
open Cogentic.RandomizedL27Deuring
open Cogentic.RandomizedL27GcdModel
open Cogentic.RandomizedL27Hasse
open Cogentic.RandomizedL27Hurwitz
open Cogentic.RandomizedL27KillLaw
open Cogentic.RandomizedL27KillBudgetFinish
open Cogentic.RandomizedL27StageOne
open Cogentic.RandomizedL27StageOneFinish
open Cogentic.RandomizedL27TraceClass
open Cogentic.RandomizedL27Waterhouse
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
open Cogentic.RandomizedL34ChebReduction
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
open Cogentic.RandomizedPaperLeafStatements
open Cogentic.RandomizedPreprocessing
open Cogentic.RandomizedSerializedDriver
open Cogentic.RandomizedUniversalSchedule
open Cogentic.RandomizedWave17Audit

universe u v

/-! ## 1. The Wave-42 ledger -/

/-- **The Wave-42 ledger.**  It is the Wave-41 ledger at the reconstructed
Wave-39 L34 block; the L34 leaf itself is the canonical-count leaf. -/
noncomputable def wave42Slots {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_finish : Wave41L27Inputs l27_data)
    (l30 : Wave31L30Inputs) (l34 : Wave39L34CanonicalInputs K ι N χ)
    (p1 : SubexpPrepassInput) : C5LossSlots :=
  wave41Slots line l19 l20_2 l20_4 l21 l27_data l27_finish l30
    l34.toWave39L34Inputs p1

/-- **The Wave-42 and Wave-41 ledgers agree definitionally** after
reconstructing the two removed L34 fields.  Thus the canonical count changes no
loss slot; it only removes hypotheses. -/
theorem wave42Slots_eq_wave41Slots {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_finish : Wave41L27Inputs l27_data)
    (l30 : Wave31L30Inputs) (l34 : Wave39L34CanonicalInputs K ι N χ)
    (p1 : SubexpPrepassInput) :
    wave42Slots line l19 l20_2 l20_4 l21 l27_data l27_finish l30 l34 p1 =
      wave41Slots line l19 l20_2 l20_4 l21 l27_data l27_finish l30
        l34.toWave39L34Inputs p1 := rfl

/-! ## 2. The combined residual record -/

/-- **The Wave-42 combined residual record.**

It is the Wave-41 record with the L34 block replaced by
`Wave39L34CanonicalInputs`: `count` is pinned to `mainOf liX liBeta0`, `cheb` is
derived, and every other field is copied verbatim. -/
structure PaperResidualFor42 (line : DirichletLZerosOnLine)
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
  /-- **The reduced L27 block**: kill law from the scalar cover, Waterhouse, the
  explicit budget arithmetic, and `hasseSupport` from the parent record. -/
  l27_finish : Wave41L27Inputs l27_data
  /-- **L30 with the sharp count derived** from the Buchstab estimate and the
  odd-half parity fraction. -/
  l30 : Wave31L30Inputs
  /-- **L34 at the canonical Chebotarev count**: `count` and `cheb` removed and
  derived, with the factorization, fixed `β₀ = 1/2`, and `rangeArithmetic`. -/
  l34 : Wave39L34CanonicalInputs K ι N χ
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
  /-- Adapter: the concrete C5 loss is dominated by the Wave-42 ledger. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave42Slots line l19 l20_2 l20_4 l21 l27_data l27_finish
        l30 l34 p1).total n

namespace PaperResidualFor42

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **`PaperResidualFor42 → PaperResidualFor41`**, the relevant parent record.
The only change is L34: `toWave39L34Inputs` restores the canonical count and the
derived `cheb`. -/
noncomputable def toPaperResidualFor41
    (I : PaperResidualFor42 line K ι N χ E D) :
    PaperResidualFor41 line K ι N χ E D where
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
  loss_le := by
    intro n hN
    simpa only [wave42Slots] using I.loss_le n hN

/-- **`PaperResidualFor42 → FullyDischargedInputs`**, through the Wave-41 parent
record.  The L18.4 leaf is the constructed GRH certificate, the L27 leaf is the
Wave-41 Hasse-free leaf, and the L34 leaf is the canonical-count leaf. -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor42 line K ι N χ E D) : FullyDischargedInputs E D :=
  I.toPaperResidualFor41.toFullyDischargedInputs

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor42 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

/-! ### L34: the canonical count and derived residual -/

/-- The pinned canonical count is the main term, definitionally. -/
theorem l34_count_canonical (I : PaperResidualFor42 line K ι N χ E D) :
    I.l34.count = mainOf I.l34.liX I.l34.liBeta0 := rfl

/-- **The Chebotarev residual is derived**, not a field. -/
theorem l34_cheb_derived (I : PaperResidualFor42 line K ι N χ E D) :
    ChebotarevResidualInput I.l34.C I.l34.cZ (cutoff I.l34.T) I.l34.degree
      I.l34.count I.l34.liX I.l34.liBeta0 :=
  I.l34.cheb

/-- The error-exponent constant is positive; this is the single explicit
positivity field replacing `cheb`. -/
theorem l34_cZ_pos (I : PaperResidualFor42 line K ι N χ E D) :
    0 < I.l34.cZ :=
  I.l34.cZ_pos

/-- The error prefactor is positive, derived from `1 ≤ C` in the range
arithmetic. -/
theorem l34_C_pos (I : PaperResidualFor42 line K ι N χ E D) :
    0 < I.l34.C :=
  I.l34.C_pos

/-- **The `T⁶` range input is derived** from `rangeArithmetic`. -/
theorem l34_range_derived (I : PaperResidualFor42 line K ι N χ E D) :
    ChebotarevT6RangeInput I.l34.K I.l34.T I.l34.degree I.l34.discLog :=
  I.l34.toWave39L34Inputs.toRange

/-- The explicit abelian factorization remains a field. -/
theorem l34_factorization (I : PaperResidualFor42 line K ι N χ E D) :
    DedekindZetaFactorsIntoDirichletOffPole K ι N χ :=
  I.l34.factorization

/-- The zero-free strip packet is derived, from the fixed critical line and the
factorization. -/
theorem l34_zeroStrip_derived (I : PaperResidualFor42 line K ι N χ E D) :
    DedekindZetaStripInput K I.l34.toWave39L34Inputs.beta0 I.l34.cz
      I.l34.discLog :=
  I.l34.toWave39L34Inputs.toZeroStrip line

/-- Stark's exceptional-zero input is derived. -/
theorem l34_stark_derived (I : PaperResidualFor42 line K ι N χ E D) :
    StarkExceptionalZeroInput I.l34.toWave39L34Inputs.beta0 I.l34.F
      I.l34.discLog :=
  I.l34.toWave39L34Inputs.toStark

/-- **The two half-line inequalities are theorems** for the fixed
`β₀ = 1/2`. -/
theorem l34_beta0_half_bounds (I : PaperResidualFor42 line K ι N χ E D)
    (n : ℕ) :
    1 / 2 ≤ I.l34.toWave39L34Inputs.beta0 n ∧
      I.l34.toWave39L34Inputs.beta0 n ≤ 1 / 2 :=
  ⟨I.l34.toWave39L34Inputs.half_le_beta0 n,
    I.l34.toWave39L34Inputs.beta0_le_half n⟩

/-- **The L34 loss is exactly the actual probe miss.** -/
theorem l34_loss_eq (I : PaperResidualFor42 line K ι N χ E D) (n : ℕ) :
    (I.l34.ratedLeaf line).loss n = I.l34.actualMiss n :=
  I.l34.ratedLeaf_loss_eq line n

/-- The loss is nonnegative. -/
theorem l34_loss_nonneg (I : PaperResidualFor42 line K ι N χ E D) (n : ℕ) :
    0 ≤ (I.l34.ratedLeaf line).loss n :=
  I.l34.ratedLeaf_loss_nonneg line n

/-- **The loss is genuinely positive** whenever the probe stage actually fails. -/
theorem l34_loss_pos (I : PaperResidualFor42 line K ι N χ E D) {n : ℕ}
    (h : 0 < I.l34.actualMiss n) :
    0 < (I.l34.ratedLeaf line).loss n :=
  I.l34.ratedLeaf_loss_pos line h

/-- **The L34 analytic residuals retained verbatim**: the factorization, the
error/range constants, the scalar error and degree-loss bounds.  `count`,
`cheb`, `range`, `β₀` and the half-line fields are absent; only `cZ_pos`
remains as the Chebotarev positivity constant. -/
theorem l34_remaining (I : PaperResidualFor42 line K ι N χ E D) :
    DedekindZetaFactorsIntoDirichletOffPole K ι N χ ∧
      0 < I.l34.cZ ∧
      0 < I.l34.C ∧
      ChebotarevT6RangeInput I.l34.K I.l34.T I.l34.degree I.l34.discLog ∧
      ChebotarevErrorScalarBound I.l34.C I.l34.cZ I.l34.cbr I.l34.F I.l34.T
        I.l34.degree ∧
      DegreeLossScalarBound I.l34.cbr I.l34.degree I.l34.F I.l34.T :=
  ⟨I.l34.factorization, I.l34.cZ_pos, I.l34.C_pos,
    I.l34_range_derived, I.l34.error_scalar, I.l34.degree_loss_scalar⟩

/-! ### L27 and L30: the Wave-41 Hasse-free block and Wave-31 counts -/

/-- The L27 loss of the Wave-42 record is exactly the actual ECM loss. -/
theorem l27_loss (I : PaperResidualFor42 line K ι N χ E D) (n : ℕ) :
    I.l27_finish.toRatedLeaf.loss n = I.l27_data.loss n := rfl

/-- **The L27 Deuring/Lenstra counts are derived**, not stored in the block. -/
theorem l27_deuring (I : PaperResidualFor42 line K ι N χ E D) :
    I.l27_data.DeuringLenstraCounts :=
  I.l27_finish.deuringLenstraCounts

/-- **The L27 curve budget is derived**, not stored in the block. -/
theorem l27_curveBudget (I : PaperResidualFor42 line K ι N χ E D) :
    CurveBudget I.l27_data.p I.l27_data.y I.l27_data.psi I.l27_data.curves
      I.l27_data.κ I.l27_data.η :=
  I.l27_finish.curveBudget

/-- **The L27 `log₂` multiplier is derived**, not stored in the block. -/
theorem l27_logFactorSubexp (I : PaperResidualFor42 line K ι N χ E D) :
    LogFactorSubexp I.l27_data.cofactor :=
  I.l27_finish.logFactorSubexp

/-- **The stage-one success law is derived**, from the scalar cover. -/
theorem l27_stageOne (I : PaperResidualFor42 line K ι N χ E D) :
    StageOneSuccess
      (smoothFraction I.l27_data.smooth I.l27_data.orderCount I.l27_data.orderTop)
      I.l27_data.y I.l27_data.success :=
  I.l27_finish.stageOneSuccess

/-- **Support, not Hasse, is the L27 elliptic residual of the record.** -/
theorem l27_hasseSupport (I : PaperResidualFor42 line K ι N χ E D) :
    HasseSupport I.l27_data.orderCount I.l27_data.orderTop :=
  I.l27_data.hasseSupport

/-- The two final L27.1 loss caps of the record. -/
theorem l27_reduction (I : PaperResidualFor42 line K ι N χ E D) :
    I.l27_data.DeuringLenstraCounts ∧
      (∀ᶠ n : ℕ in atTop,
        I.l27_data.loss n ≤ Real.exp (-(2 : ℝ) * scale n)) ∧
      (∀ᶠ n : ℕ in atTop,
        I.l27_data.loss n ≤
          Real.exp (-((I.l27_data.cRate / 2) * I.l27_data.rate n))) :=
  I.l27_finish.reduction

/-- The remaining L27 inputs: Waterhouse, Siegel, the discriminant scale, the
stratification, the prime bound, the kill-law data, and `hasseSupport`. -/
theorem l27_remaining (I : PaperResidualFor42 line K ι N χ E D) :
    (∀ n, WaterhouseWeighted (I.l27_data.p n)
        (I.l27_finish.waterhouse.p_prime n) I.l27_finish.waterhouse.hurwitz) ∧
      HurwitzSiegelLowerTrace I.l27_data.p I.l27_finish.waterhouse.hurwitz
        I.l27_finish.waterhouse.c ∧
      (I.l27_data.κ ≤
        I.l27_finish.waterhouse.c * Real.sqrt I.l27_finish.waterhouse.θ) ∧
      HurwitzDiscriminantScale I.l27_data.p I.l27_data.smooth
        I.l27_finish.waterhouse.θ ∧
      JInvariantStratification I.l27_data.p I.l27_data.orderCount
        I.l27_data.orderTop ∧
      (∀ n, 4 ≤ I.l27_data.p n) ∧
      (∀ n,
        I.l27_data.killedPointMass
          (fun n j => scalarKillCount (I.l27_finish.scalarM n) j) n ≤
          I.l27_data.success n * I.l27_data.CT n) ∧
      (∀ n j, I.l27_data.smooth n j = true → j ∣ I.l27_finish.scalarM n) ∧
      HasseSupport I.l27_data.orderCount I.l27_data.orderTop :=
  ⟨I.l27_finish.waterhouse.waterhouse,
    I.l27_finish.waterhouse.siegel_lower,
    I.l27_finish.waterhouse.kappa_le,
    I.l27_finish.waterhouse.disc_scale,
    I.l27_finish.waterhouse.j_invariant_strata,
    I.l27_finish.waterhouse.p_ge_four,
    I.l27_finish.success_ge_killed,
    I.l27_finish.scalarCover,
    I.l27_data.hasseSupport⟩

/-- **The complete remaining L30 analytic input** is the Buchstab large-prime
estimate together with the odd-half parity fraction. -/
theorem l30_remaining (I : PaperResidualFor42 line K ι N χ E D) :
    BuchstabLargePrimeShortIntervalLower I.l30.counts.c I.l30.counts.p
        I.l30.counts.ε ∧
      CentralOddHalfParity I.l30.counts.θ I.l30.counts.p I.l30.counts.ε :=
  ⟨I.l30.counts.hbuchstab, I.l30.counts.hparity⟩

/-- **The complete remaining L21.2 analytic input** is exactly the Riemann
hypothesis and the central short count. -/
theorem l21_remaining (I : PaperResidualFor42 line K ι N χ E D) :
    RiemannZetaZerosOnLine ∧
      ShortIntervalSmoothCountLower elementaryX elementaryC elementaryX :=
  ⟨I.l21.zetaRH, I.l21.localCount⟩

end PaperResidualFor42

/-! ## 3. Schedule form and the K/E-generic endpoint -/

/-- **The schedule-indexed form of the Wave-42 record.** -/
abbrev PaperResidualFor42Schedule (line : DirichletLZerosOnLine)
    (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i))
    (E : ∀ _s n, 3 ≤ n → HardEpochData n) (D : ℝ)
    (s : BalancedRationalSchedule) :=
  PaperResidualFor42 line K ι N χ (E s) D

/-- **Wave-42 paper endpoint.**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`,
every explicit abelian factorization, and every balanced-schedule epoch family
`E` carrying a `PaperResidualFor42 line K ι N χ (E s) D` record, the kernel
driver outputs a permutation of `n.primeFactorsList` with expected serialized
bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

The record combines the Wave-41 Hasse-free L27 block, the Wave-31
Buchstab+parity L30 block, the Wave-27 `{RH, count}` L21 block, and the
Wave-39 canonical-count L34 block. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave42Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor42 line K ι N χ (E s) D) →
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

/-! ## 4. Residual accounting -/

/-- The field names of `Wave39L34CanonicalInputs`, in declaration order. -/
def wave42L34FieldNames : List String :=
  ["degree", "discLog", "F", "T", "inertCount", "degreeOneInert", "liX",
   "liBeta0", "pTrial", "actualMiss", "classCount", "R", "cz", "cz_pos",
   "factorization", "K", "C", "cZ", "cZ_pos", "cbr", "csel", "Ch",
   "rangeArithmetic", "T_ge_one", "inert_ge_count", "bracket", "error_scalar",
   "degree_loss_scalar", "degree_one_reduction", "selection", "budget",
   "classCount_pos", "classCubic", "constant_margin", "scale_cubic",
   "actualMiss_nonneg", "union_bound", "pTrial_nonneg", "pTrial_le_one",
   "starkF_pos", "paperBeta0_ge_half"]

theorem wave42L34FieldNames_length : wave42L34FieldNames.length = 41 := rfl

/-- The two Wave-39 L34 fields removed by the canonical choice. -/
def wave42L34RemovedNames : List String := ["count", "cheb"]

theorem wave42L34RemovedNames_length : wave42L34RemovedNames.length = 2 := rfl

/-- The single positivity field added by the canonical choice. -/
def wave42L34AddedNames : List String := ["cZ_pos"]

theorem wave42L34AddedNames_length : wave42L34AddedNames.length = 1 := rfl

/-- **Neither `count` nor `cheb` is an L34 field any more.** -/
theorem wave42_L34_no_count_no_cheb :
    wave42L34FieldNames.all (fun s => decide (s ≠ "count")) = true ∧
      wave42L34FieldNames.all (fun s => decide (s ≠ "cheb")) = true :=
  ⟨by decide, by decide⟩

/-- The replacement positivity constant is an L34 field. -/
theorem wave42_L34_cZ_pos_field :
    wave42L34FieldNames.contains "cZ_pos" = true := by
  decide

/-- The Wave-35 factorization and Wave-38 range arithmetic stay in the L34
block; `β₀` stays absent (it is the fixed `1/2`). -/
theorem wave42_L34_keeps_wave35_wave37_wave38 :
    wave42L34FieldNames.contains "factorization" = true ∧
      wave42L34FieldNames.contains "rangeArithmetic" = true ∧
      wave42L34FieldNames.all (fun s => decide (s ≠ "beta0")) = true ∧
      wave42L34FieldNames.all (fun s => decide (s ≠ "half_le_beta0")) = true ∧
      wave42L34FieldNames.all (fun s => decide (s ≠ "beta0_le_half")) = true :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **Field-count comparison of the L34 block.**  The canonical variant has one
fewer field than Wave 39: two fields are removed (`count`, `cheb`) and one is
added (`cZ_pos`). -/
theorem wave42_L34_field_count_lt_wave39 :
    wave42L34FieldNames.length + 1 = wave39L34FieldNames.length := by
  rw [wave42L34FieldNames_length, wave39L34FieldNames_length]

/-- The field names of `PaperResidualFor42`; there is no `l18_4` field. -/
def wave42FieldNames : List String :=
  ["l19", "l20_2", "l20_4", "l21", "l27_data", "l27_finish",
   "l30", "l34", "p1", "c1", "c2", "c3", "c4", "concrete", "concrete_eq",
   "c5Data", "loss_le"]

theorem wave42FieldNames_length : wave42FieldNames.length = 17 := rfl

/-- The record carries no L18.4 hypothesis; the certificate is constructed from
the GRH input `line`. -/
theorem wave42_no_l18_4 :
    wave42FieldNames.all (fun s => decide (s ≠ "l18_4")) = true := by
  decide

/-- **The exact Wave-42 residual list.**

Relative to Wave 41, the L34 entry `cheb` is replaced by the single positivity
constant `cZ_pos`; the free `count` was never a listed residual.  All other
entries are unchanged: the Wave-41 `hasseSupport`, the Wave-31
Buchstab/parity, the Wave-27 `{RH, count}` input, the Waterhouse block, the
scalar-cover kill law, the budget arithmetic, the factorization and the Wave-38
range arithmetic. -/
def wave42RemainingFieldNames : List String :=
  ["zetaRH", "localCount", "hbuchstab", "hparity",
   "hurwitzClassNumber", "siegelLower", "hasseSupport", "waterhouseTrace",
   "gcdFail_eq", "noFactorData", "scalarM", "success_ge_killed",
   "scalarCover", "cutoff", "budgetArithmetic",
   "factorization", "cZ_pos", "rangeArithmetic",
   "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"]

theorem wave42RemainingFieldNames_exact :
    wave42RemainingFieldNames =
      ["zetaRH", "localCount", "hbuchstab", "hparity",
       "hurwitzClassNumber", "siegelLower", "hasseSupport", "waterhouseTrace",
       "gcdFail_eq", "noFactorData", "scalarM", "success_ge_killed",
       "scalarCover", "cutoff", "budgetArithmetic",
       "factorization", "cZ_pos", "rangeArithmetic",
       "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"] :=
  rfl

theorem wave42RemainingFieldNames_length :
    wave42RemainingFieldNames.length = 27 := rfl

/-- **The Wave-42 list is the Wave-41 list with `cheb → cZ_pos`.**  Nothing
else moves. -/
theorem wave42RemainingFieldNames_eq_wave41_replace :
    wave42RemainingFieldNames =
      wave41RemainingFieldNames.map
        (fun s => if s = "cheb" then "cZ_pos" else s) := by
  decide

/-- **`cheb` is no longer a residual entry.** -/
theorem wave42_no_cheb_residual :
    wave42RemainingFieldNames.all (fun s => decide (s ≠ "cheb")) = true := by
  decide

/-- **The free count is not a residual entry either** (it is pinned to the main
term). -/
theorem wave42_no_count_residual :
    wave42RemainingFieldNames.all (fun s => decide (s ≠ "count")) = true := by
  decide

/-- **`hasse` is not a residual entry**; it is `hasseSupport`. -/
theorem wave42_no_hasse_residual :
    wave42RemainingFieldNames.all (fun s => decide (s ≠ "hasse")) = true := by
  decide

/-- The support replacement is present. -/
theorem wave42_hasseSupport_residual :
    wave42RemainingFieldNames.contains "hasseSupport" = true := by
  decide

/-- The remaining Chebotarev positivity constant is present. -/
theorem wave42_cZ_pos_residual :
    wave42RemainingFieldNames.contains "cZ_pos" = true := by
  decide

/-- The Wave-31 Buchstab/parity and Wave-27 `{RH, count}` entries remain. -/
theorem wave42_l30_l21_residual :
    wave42RemainingFieldNames.contains "hbuchstab" = true ∧
      wave42RemainingFieldNames.contains "hparity" = true ∧
      wave42RemainingFieldNames.contains "zetaRH" = true ∧
      wave42RemainingFieldNames.contains "localCount" = true :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- The Wave-35 factorization and Wave-38 range arithmetic remain. -/
theorem wave42_L34_residual :
    wave42RemainingFieldNames.contains "factorization" = true ∧
      wave42RemainingFieldNames.contains "rangeArithmetic" = true :=
  ⟨by decide, by decide⟩

/-! ## 5. Axiom audit -/

#print axioms PaperResidualFor42.toPaperResidualFor41
#print axioms PaperResidualFor42.toFullyDischargedInputs
#print axioms PaperResidualFor42.nonempty_fullyDischargedInputs
#print axioms PaperResidualFor42.l34_count_canonical
#print axioms PaperResidualFor42.l34_cheb_derived
#print axioms PaperResidualFor42.l34_range_derived
#print axioms PaperResidualFor42.l34_loss_eq
#print axioms PaperResidualFor42.l34_loss_pos
#print axioms PaperResidualFor42.l27_hasseSupport
#print axioms PaperResidualFor42.l27_reduction
#print axioms PaperResidualFor42.l30_remaining
#print axioms PaperResidualFor42.l21_remaining
#print axioms wave42Slots_eq_wave41Slots
#print axioms serialized_assembled_balancedEnvelopeInfimum_from_wave42Inputs

end Cogentic.RandomizedPaperEndpointWave42
