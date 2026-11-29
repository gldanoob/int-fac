import Cogentic.RandomizedL34NoZeroFree

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# Audit: is the L34 Chebotarev field `cheb` dead?

The question is whether `Wave50L34Inputs.cheb` is read by the loss, the ledger
or the endpoint, or only by the (apparently unused in the ledger) lemma
`inertLower`.

## Verdict: `cheb` is **live**, but only through `cheb.lower`

`cheb` is a `ChebotarevResidualInput`, i.e. the *two-sided* absolute-value
residual

`|count - ½ (Li x - Li x^{β₀})| ≤ lagariasOdlyzkoError 1 cZ x degree`.

The exact use chain is

1. `cheb.toLowerInput.lower : ChebotarevLowerBound …` (one-sided),
2. `Wave50L34Inputs.inertLower`, which combines (1) with `inert_ge_count`,
3. `probeMiss_le_exp_of_paper_props … S.inertLower …`, whose sixth argument
   `hinert` is consumed by `degreeOneInert_lower_of_props` (`hinert n` is used
   in the final `nlinarith`) and hence by `probe_lower_of_props`,
4. `Wave50L34Inputs.probeMiss_le_ledger`,
5. `Wave50L34Inputs.loss_le_ledger` (via `loss_le_probeMiss`),
6. `Wave50L34Inputs.loss_le_paper`,
7. `Wave50L34Inputs.ratedLeaf` (its `ledger` and `paper` fields are (5) and (6)),

and the leaf is inserted verbatim into `PaperResidualFor50 → FullyDischargedInputs`
and the Wave-50 endpoint.  So `cheb` is **not** dead: the loss *function* does
not read it (`loss = excessLoss actualMiss …`), but the ledger *bound* on that
loss does, through the inert lower bound.  Deleting the field would leave
`probeMiss_le_ledger` unprovable from the remaining fields, because
`probeMiss_le_exp_of_estimates` genuinely uses `hinert` to pass from the
degree-one inert count to the probe probability.

## What *is* dead

Only the **upper half** of the two-sided residual.  Every downstream use goes
through `ChebotarevLowerInput` (`cheb.toLowerInput`).  In particular
`probeMiss_le_ledger_of_lower` below proves the entire ledger from a bare
`ChebotarevLowerInput`, with no upper bound at all.  Thus the minimal correct
field is the one-sided `ChebotarevLowerInput`, not a cheb-free block.

The residual lists therefore keep `"cheb"`; the only legitimate weakening is
`ChebotarevResidualInput → ChebotarevLowerInput` (two-sided → one-sided).

No `sorry`, `admit`, `axiom`, `native_decide`; no loss, count, probability or
error is set to zero.
-/

noncomputable section

namespace Cogentic.RandomizedL34ChebDead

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
open Cogentic.RandomizedPaperEndpointFullyDischarged
open Cogentic.RandomizedPaperEndpointWave49
open Cogentic.RandomizedPaperLeafStatements
open Cogentic.RandomizedPreprocessing
open Cogentic.RandomizedSerializedDriver
open Cogentic.RandomizedUniversalSchedule
open Cogentic.RandomizedL34NoZeroFree

universe u v

/-! ## 1. The loss function does not read `cheb`

The charged loss is `excessLoss actualMiss (maskFailure …) allowedFailure`.
Replacing `cheb` by any other valid residual leaves it definitionally unchanged,
and the ledger bound still holds because every valid residual lowers the count.
-/

section LossBlind

variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}

/-- **The loss ignores `cheb`.**  Replacing the Chebotarev residual by any other
valid one leaves the Wave-50 loss literally unchanged (it is a projection of
`actualMiss`, `Ch` and `T` only). -/
theorem loss_cheb_irrelevant (S : Wave50L34Inputs K ι N χ)
    (cheb' : ChebotarevResidualInput 1 S.cZ (cutoff (chosenT S.discLog))
      S.degree S.count S.liX S.liBeta0) :
    ({ S with cheb := cheb' } : Wave50L34Inputs K ι N χ).loss = S.loss := rfl

/-- The loss is exactly the excess of `actualMiss`; no `cheb` appears. -/
theorem loss_eq_actualMiss (S : Wave50L34Inputs K ι N χ) (n : ℕ) :
    S.loss n = S.actualMiss n :=
  S.loss_eq n

/-- **The loss is a function of `actualMiss`, `Ch` and `T` only.**  Any two
Wave-50 blocks with the same probe miss, class-count constant and polynomial
parameter have the same loss, whatever their `cheb`. -/
theorem loss_eq_of_data {S S' : Wave50L34Inputs K ι N χ}
    (hm : S.actualMiss = S'.actualMiss) (hCh : S.Ch = S'.Ch) (hT : S.T = S'.T) :
    S.loss = S'.loss := by
  funext n
  simp only [Wave50L34Inputs.loss, hm, hCh, hT]

end LossBlind

/-! ## 2. The live chain: `cheb → inertLower → ledger → paper → leaf`

Stage 1 isolates the *only* quantity the ledger consumes: the pointwise inert
lower bound.  Stage 2 derives the ledger bound from that quantity alone.
Stage 3 checks that `cheb` (through `chebotarevLowerBound`) supplies it, and
Stage 4 runs the same chain from the one-sided projection, which shows that the
upper half of `cheb` is dead.
-/

section Chain

variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}

/-- **Stage 1 (`cheb` → inert lower bound).**  The one-sided Chebotarev lower
bound from `cheb` (`cheb.toLowerInput.lower`) plus `inert_ge_count` gives the
inert lower bound consumed by the ledger.  This is the only place `cheb` is
read. -/
theorem inertLower_of_cheb (S : Wave50L34Inputs K ι N χ) (n : ℕ) :
    (1 / 2) * (S.liX n - S.liBeta0 n) -
        lagariasOdlyzkoError 1 S.cZ (cutoff S.T) S.degree n ≤ S.inertCount n := by
  have hlower := S.cheb.toLowerInput.lower n
  have hge := S.inert_ge_count n
  simp only [Wave50L34Inputs.T] at hlower ⊢
  unfold mainOf at hlower
  linarith

/-- The same statement through the Wave-50 public lemma `inertLower`; recorded
so that the provenance of the hypothesis is explicit. -/
theorem inertLower_via_lemma (S : Wave50L34Inputs K ι N χ) (n : ℕ) :
    (1 / 2) * (S.liX n - S.liBeta0 n) -
        lagariasOdlyzkoError 1 S.cZ (cutoff S.T) S.degree n ≤ S.inertCount n :=
  S.inertLower n

/-- **Stage 2 (inert lower bound → probe-miss ledger).**  The exact call
`probeMiss_le_exp_of_paper_props … S.inertLower …` with the inert hypothesis
exposed.  Its sixth argument is used by `degreeOneInert_lower_of_props`
(`hinert n`), so this hypothesis is not removable. -/
theorem probeMiss_le_ledger_of_inert (S : Wave50L34Inputs K ι N χ)
    (hinert : ∀ n, (1 / 2) * (S.liX n - S.liBeta0 n) -
      lagariasOdlyzkoError 1 S.cZ (cutoff S.T) S.degree n ≤ S.inertCount n) :
    ∀ᶠ n : ℕ in atTop,
      probeMiss S.classCount S.pTrial S.R n ≤ exp (-(2 : ℝ) * scale n) :=
  probeMiss_le_exp_of_paper_props S.budget S.bracket S.errorNegligible
    S.degreeOneLoss S.degree_one_reduction hinert S.selection
    (cutoff_pos S.T) S.degree_pos S.F_pos S.T_ge_one S.degree_le_T
    S.classCubic.classCountBound S.classCubic.classCountPolynomial
    S.classCount_pos S.constant_margin S.scale_cubic

/-- **Stage 2 (inert lower bound → loss ledger).**  `loss_le_probeMiss`
composed with Stage 2. -/
theorem loss_le_ledger_of_inert (S : Wave50L34Inputs K ι N χ)
    (hinert : ∀ n, (1 / 2) * (S.liX n - S.liBeta0 n) -
      lagariasOdlyzkoError 1 S.cZ (cutoff S.T) S.degree n ≤ S.inertCount n) :
    ∀ᶠ n : ℕ in atTop, S.loss n ≤ exp (-(2 : ℝ) * scale n) := by
  filter_upwards [probeMiss_le_ledger_of_inert S hinert] with n hprobe
  exact (S.loss_le_probeMiss n).trans hprobe

/-- **Stage 3 (the full chain from `cheb`).**  The Wave-50 ledger bound, now
with the proof explicitly routed through `cheb`. -/
theorem loss_le_ledger_via_cheb (S : Wave50L34Inputs K ι N χ) :
    ∀ᶠ n : ℕ in atTop, S.loss n ≤ exp (-(2 : ℝ) * scale n) :=
  loss_le_ledger_of_inert S S.inertLower

/-- **Stage 4 (only the lower half is used).**  A bare one-sided
`ChebotarevLowerInput` already yields the inert lower bound, hence the whole
ledger.  This is the precise sense in which the upper half of `cheb` is dead
while `cheb` itself is not. -/
theorem probeMiss_le_ledger_of_lower (S : Wave50L34Inputs K ι N χ)
    (hlower : ChebotarevLowerInput 1 S.cZ (cutoff S.T) S.degree
      S.count S.liX S.liBeta0) :
    ∀ᶠ n : ℕ in atTop,
      probeMiss S.classCount S.pTrial S.R n ≤ exp (-(2 : ℝ) * scale n) := by
  refine probeMiss_le_ledger_of_inert S ?_
  intro n
  have h := hlower.lower n
  have hge := S.inert_ge_count n
  unfold mainOf at h
  linarith

/-- The one-sided projection of `cheb` is all that the ledger reads. -/
theorem probeMiss_le_ledger_via_cheb (S : Wave50L34Inputs K ι N χ) :
    ∀ᶠ n : ℕ in atTop,
      probeMiss S.classCount S.pTrial S.R n ≤ exp (-(2 : ℝ) * scale n) :=
  probeMiss_le_ledger_of_lower S S.cheb.toLowerInput

/-- **Stage 5 (ledger → paper rate).**  The manuscript rate follows from the
ledger bound alone; no Chebotarev input is read again. -/
theorem loss_le_paper_of_ledger (S : Wave50L34Inputs K ι N χ)
    (hledger : ∀ᶠ n : ℕ in atTop, S.loss n ≤ exp (-(2 : ℝ) * scale n)) :
    ∀ᶠ n : ℕ in atTop,
      S.loss n ≤ exp (-(1 * Cogentic.RandomizedL34.paperRate n)) := by
  filter_upwards [hledger, scale_grows.eventually_ge_atTop (Real.exp 1)]
    with n hledger_n hs
  have hs0 : 0 < scale n := lt_of_lt_of_le (Real.exp_pos 1) hs
  have hlog1 : 1 ≤ Real.log (scale n) := by
    have h := Real.log_le_log (Real.exp_pos 1) hs
    simpa [Real.log_exp] using h
  have hlogpos : 0 < Real.log (scale n) := lt_of_lt_of_le zero_lt_one hlog1
  have hrate : Cogentic.RandomizedL34.paperRate n ≤ 2 * scale n := by
    unfold Cogentic.RandomizedL34.paperRate
    rw [div_le_iff₀ hlogpos]
    nlinarith [hs0, hlog1]
  exact hledger_n.trans (Real.exp_le_exp.mpr (by nlinarith))

/-- **Stage 6 (paper rate from `cheb`).** -/
theorem loss_le_paper_via_cheb (S : Wave50L34Inputs K ι N χ) :
    ∀ᶠ n : ℕ in atTop,
      S.loss n ≤ exp (-(1 * Cogentic.RandomizedL34.paperRate n)) :=
  loss_le_paper_of_ledger S S.loss_le_ledger

/-- **Stage 7 (the leaf's paper field is exactly the `cheb`-derived rate).** -/
theorem ratedLeaf_paper_via_cheb (line : DirichletLZerosOnLine)
    (S : Wave50L34Inputs K ι N χ) :
    ∀ᶠ n : ℕ in atTop,
      (S.ratedLeaf line).loss n ≤ exp (-((S.ratedLeaf line).c *
        (S.ratedLeaf line).rate n)) :=
  loss_le_paper_of_ledger S S.loss_le_ledger

/-- The leaf's ledger field is the `cheb`-derived ledger. -/
theorem ratedLeaf_ledger_via_cheb (line : DirichletLZerosOnLine)
    (S : Wave50L34Inputs K ι N χ) :
    ∀ᶠ n : ℕ in atTop,
      (S.ratedLeaf line).loss n ≤ exp (-(2 : ℝ) * scale n) :=
  loss_le_ledger_of_inert S S.inertLower

end Chain

/-! ## 3. The endpoint carries the `cheb`-derived leaf

`PaperResidualFor50.toFullyDischargedInputs` places `I.l34.ratedLeaf line` in the
`FullyDischargedInputs` record, and the endpoint consumes that record.  The two
rating fields of that leaf are literally the Stage 6/Stage 7 theorems above
(which route through `cheb`).
-/

section Endpoint

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- The `l34` slot of the discharged record is the Wave-50 leaf. -/
theorem toFullyDischargedInputs_l34_eq
    (I : PaperResidualFor50 line K ι N χ E D) :
    I.toFullyDischargedInputs.l34 = I.l34.ratedLeaf line :=
  PaperResidualFor50.toFullyDischargedInputs_l34 I

/-- **The discharged leaf's ledger field is the `cheb`-derived ledger.**  This is
a definitional identification: the endpoint record does not replace or weaken
the Wave-50 leaf's rating. -/
theorem toFullyDischargedInputs_l34_ledger_eq
    (I : PaperResidualFor50 line K ι N χ E D) :
    I.toFullyDischargedInputs.l34.ledger = I.l34.loss_le_ledger := rfl

/-- The discharged leaf's paper field is the `cheb`-derived paper rate. -/
theorem toFullyDischargedInputs_l34_paper_eq
    (I : PaperResidualFor50 line K ι N χ E D) :
    I.toFullyDischargedInputs.l34.paper = I.l34.loss_le_paper := rfl

/-- **The endpoint.**  Re-exported to record that the Wave-50 record used by
the endpoint is the one whose L34 leaf is fed by `cheb`. -/
theorem endpoint :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor50 line K ι N χ (E s) D) →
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
  serialized_assembled_balancedEnvelopeInfimum_from_wave50Inputs line

end Endpoint

/-! ## 4. Residual accounting: `cheb` stays

Since `cheb` is live, the residual lists are unchanged.  A cheb-free list would
be strictly shorter than the genuine Wave-50 block, which is recorded here.
-/

/-- The Wave-50 L34 field list contains `cheb`. -/
theorem cheb_in_l34_fields :
    wave50L34FieldNames.contains "cheb" = true := by
  decide

/-- The Wave-50 residual list contains `cheb`. -/
theorem cheb_in_residuals :
    wave50RemainingFieldNames.contains "cheb" = true := by
  decide

/-- Removing `cheb` would leave only 33 of the 34 L34 fields, so the field list
would no longer describe `Wave50L34Inputs`. -/
theorem cheb_removal_shrinks_to_33 :
    (wave50L34FieldNames.filter (fun s => decide (s ≠ "cheb"))).length = 33 := by
  decide

/-- The `cheb`-free residual list would also be shorter by one, confirming that
deleting the field changes the accounting record. -/
theorem cheb_removal_shrinks_residuals :
    (wave50RemainingFieldNames.filter (fun s => decide (s ≠ "cheb"))).length = 35 := by
  decide

/-- **The minimal replacement is one-sided, not empty.**  The upper half of
`cheb` is not read anywhere in the chain; `ChebotarevLowerInput` is the smallest
Chebotarev field that keeps the ledger. -/
theorem minimal_cheb_replacement {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (S : Wave50L34Inputs K ι N χ)
    (hlower : ChebotarevLowerInput 1 S.cZ (cutoff S.T) S.degree
      S.count S.liX S.liBeta0) :
    ∀ᶠ n : ℕ in atTop,
      probeMiss S.classCount S.pTrial S.R n ≤ exp (-(2 : ℝ) * scale n) :=
  probeMiss_le_ledger_of_lower S hlower

end Cogentic.RandomizedL34ChebDead

/-! ## Axiom audit -/

#print axioms Cogentic.RandomizedL34ChebDead.loss_cheb_irrelevant
#print axioms Cogentic.RandomizedL34ChebDead.loss_eq_actualMiss
#print axioms Cogentic.RandomizedL34ChebDead.loss_eq_of_data
#print axioms Cogentic.RandomizedL34ChebDead.inertLower_of_cheb
#print axioms Cogentic.RandomizedL34ChebDead.inertLower_via_lemma
#print axioms Cogentic.RandomizedL34ChebDead.probeMiss_le_ledger_of_inert
#print axioms Cogentic.RandomizedL34ChebDead.loss_le_ledger_of_inert
#print axioms Cogentic.RandomizedL34ChebDead.loss_le_ledger_via_cheb
#print axioms Cogentic.RandomizedL34ChebDead.probeMiss_le_ledger_of_lower
#print axioms Cogentic.RandomizedL34ChebDead.probeMiss_le_ledger_via_cheb
#print axioms Cogentic.RandomizedL34ChebDead.loss_le_paper_of_ledger
#print axioms Cogentic.RandomizedL34ChebDead.loss_le_paper_via_cheb
#print axioms Cogentic.RandomizedL34ChebDead.ratedLeaf_paper_via_cheb
#print axioms Cogentic.RandomizedL34ChebDead.ratedLeaf_ledger_via_cheb
#print axioms Cogentic.RandomizedL34ChebDead.toFullyDischargedInputs_l34_eq
#print axioms Cogentic.RandomizedL34ChebDead.toFullyDischargedInputs_l34_ledger_eq
#print axioms Cogentic.RandomizedL34ChebDead.toFullyDischargedInputs_l34_paper_eq
#print axioms Cogentic.RandomizedL34ChebDead.endpoint
#print axioms Cogentic.RandomizedL34ChebDead.cheb_in_l34_fields
#print axioms Cogentic.RandomizedL34ChebDead.cheb_in_residuals
#print axioms Cogentic.RandomizedL34ChebDead.cheb_removal_shrinks_to_33
#print axioms Cogentic.RandomizedL34ChebDead.cheb_removal_shrinks_residuals
#print axioms Cogentic.RandomizedL34ChebDead.minimal_cheb_replacement
