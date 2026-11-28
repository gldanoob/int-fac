import Mathlib.Data.Fintype.Option
import Cogentic.RandomizedPaperEndpointWave44
import Cogentic.RandomizedL19ConcreteAssembly
import Cogentic.RandomizedL20_2SourceWitness
import Cogentic.RandomizedL20_4SourceWitness
import Cogentic.RandomizedConcreteEpochChecks

/-!
# L19 / L20.2 / L20.4 are not functions of the concrete epoch

`Cogentic.RandomizedPaperEndpointWave44.PaperResidualFor44` carries three
analytic fields next to the concrete S0–S9 epoch family
`concrete : ∀ n, 3 ≤ n → ConcreteEpochData n`:

* `l19 : Wave15L19Inputs`;
* `l20_2 : SaddleConcentrationSource`;
* `l20_4 : Wave14L20_4Source`.

The epoch record contains the public coins, the hidden label type, the ideal
and actual sample laws, the explicit solver, the finite public-output universe,
and the ten named stage costs `S0`–`S9`.  It contains **no** Poisson/zero-mode
lattice data, **no** smooth-number `CellData`, and **no** two-point pool data.

This file answers, for each of the three fields, whether it can be constructed
from `ConcreteEpochData` alone.  The answer is no: the epoch projection has
non-trivial fibres.  For every epoch/analytic bundle `A` we construct another
bundle `B` with

* the same `epoch` field, and
* a genuinely different `l19`, `l20_2`, or `l20_4`,

while the other two analytic coordinates are left untouched.  The three
perturbations are not toy values: they are obtained by

* changing the Poisson actual/ideal pair `(actual, ν)` so that the Poisson
  quotient identity remains true (the genuine L19.4 deficit is computed from
  this pair);
* adjoining a zero-weight outcome to the L20.2 cell (all means and the
  off-diagonal cross term are unchanged, but the cell is a different finite
  object);
* halving the Paley–Zygmund constant `a` of the L20.4 pair data (all the
  structural inequalities survive and the pair law is different).

The exact additional data needed is therefore the residual bundle
`AnalyticResidual` below, i.e. one full `Wave15L19Inputs`, one full
`SaddleConcentrationSource`, and one full `Wave14L20_4Source`.  Equivalently,
`EpochAnalytic` is equivalent to `EpochFamily × AnalyticResidual`; the analytic
factor is independent of the concrete epoch.

The file also records non-vacuity of each residual coordinate with strictly
positive losses:

* the concrete L19 assembly `wave15L19Concrete` (Poisson, zero-mode and thin
  losses are all positive);
* the paper-mass L20.2 source `source` (its loss is the actual normalized
  mean discrepancy against `paperSaddleMass`, positive at every `n`);
* the L20.4 sourced leaf `sourcedLeafOfElliptic`, conditional on the elliptic
  `L21_2Inputs` residual already recorded in
  `RandomizedL20_4SourceWitness.residualFields`, with positive assembled
  loss.

These inhabitants are used only to certify that the residual bundle is not
empty.  They are not substituted for the epoch data, and the paper-mass cell
of `source` is the manuscript smooth-number cell, not a synthetic placeholder.

No `sorry`, `admit`, `axiom`, `native_decide`, and no loss, mass, probability
or error is set to zero.
-/

set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

noncomputable section

namespace Cogentic.RandomizedL19L20FromEpoch

open Filter Real
open scoped BigOperators
open Cogentic.RandomizedL19SecondMoment
open Cogentic.RandomizedL19Poisson
open Cogentic.RandomizedL19ConcreteAssembly
open Cogentic.RandomizedL20_2
open Cogentic.RandomizedL20_2Sub
open Cogentic.RandomizedL20_2ConcentrationLeaf
open Cogentic.RandomizedL20_2SourceWitness
open Cogentic.RandomizedL20_4PairAlt
open Cogentic.RandomizedL20_4LeafAssembly
open Cogentic.RandomizedL20_4SourceWitness
open Cogentic.RandomizedPaperEndpointWave14
open Cogentic.RandomizedPaperEndpointWave15
open Cogentic.RandomizedConcreteEpoch

/-! ## 1. L20.2: the cell perturbation

We adjoin a zero-weight outcome to a `CellData`.  The outcome has weight zero
and score zero, so the finite weighted means and the off-diagonal cross term
are unchanged.  The resulting cell is nevertheless a different finite object:
its outcome type has one more element. -/

/-- Adjoin one zero-weight outcome to a cell.  The new outcome carries score
zero, so every weighted mean and the cross term are unchanged. -/
noncomputable def cellAddZeroOutcome {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (C : Cogentic.RandomizedL20_2.CellData n L) :
    Cogentic.RandomizedL20_2.CellData n L where
  Ω := Option C.Ω
  fintypeΩ := @instFintypeOption C.Ω C.fintypeΩ
  w := fun o => match o with | none => 0 | some ω => C.w ω
  w_nonneg := by
    intro o
    cases o <;> simp [C.w_nonneg]
  w_sum := by
    letI : Fintype C.Ω := C.fintypeΩ
    change (∑ o : Option C.Ω, match o with | none => 0 | some ω => C.w ω) = 1
    rw [Fintype.sum_option]
    simp [C.w_sum]
  P := C.P
  fintypeP := C.fintypeP
  decEqP := C.decEqP
  f := fun p o => match o with | none => 0 | some ω => C.f p ω
  proxy := fun p o => match o with | none => 0 | some ω => C.proxy p ω
  f_nonneg := by
    intro p o
    cases o <;> simp [C.f_nonneg]
  f_le_one := by
    intro p o
    cases o <;> simp [C.f_le_one]
  proxy_nonneg := by
    intro p o
    cases o <;> simp [C.proxy_nonneg]
  proxy_le := by
    intro p o
    cases o <;> simp [C.proxy_le, hL]

/-- The actual mean is unchanged by adjoining the zero-weight outcome. -/
theorem cellAddZeroOutcome_mean_f {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (C : Cogentic.RandomizedL20_2.CellData n L) :
    (cellAddZeroOutcome hL C).mean (cellAddZeroOutcome hL C).f = C.mean C.f := by
  letI : Fintype C.P := C.fintypeP
  letI : Fintype C.Ω := C.fintypeΩ
  letI : Fintype (Option C.Ω) := instFintypeOption
  unfold Cogentic.RandomizedL20_2.CellData.mean
  change (∑ p : C.P, ∑ o : Option C.Ω,
      (match o with | none => 0 | some ω => C.w ω) *
        (match o with | none => 0 | some ω => C.f p ω)) =
    ∑ p : C.P, ∑ ω : C.Ω, C.w ω * C.f p ω
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.sum_option]
  simp

/-- The proxy mean is unchanged by adjoining the zero-weight outcome. -/
theorem cellAddZeroOutcome_mean_proxy {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (C : Cogentic.RandomizedL20_2.CellData n L) :
    (cellAddZeroOutcome hL C).mean (cellAddZeroOutcome hL C).proxy =
      C.mean C.proxy := by
  letI : Fintype C.P := C.fintypeP
  letI : Fintype C.Ω := C.fintypeΩ
  letI : Fintype (Option C.Ω) := instFintypeOption
  unfold Cogentic.RandomizedL20_2.CellData.mean
  change (∑ p : C.P, ∑ o : Option C.Ω,
      (match o with | none => 0 | some ω => C.w ω) *
        (match o with | none => 0 | some ω => C.proxy p ω)) =
    ∑ p : C.P, ∑ ω : C.Ω, C.w ω * C.proxy p ω
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.sum_option]
  simp

/-- The off-diagonal cross term is unchanged by adjoining the zero-weight
outcome. -/
theorem cellAddZeroOutcome_cross {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (C : Cogentic.RandomizedL20_2.CellData n L) :
    (cellAddZeroOutcome hL C).cross = C.cross := by
  letI : Fintype C.P := C.fintypeP
  letI : DecidableEq C.P := C.decEqP
  letI : Fintype C.Ω := C.fintypeΩ
  letI : Fintype (Option C.Ω) := instFintypeOption
  unfold Cogentic.RandomizedL20_2.CellData.cross
  change (∑ p : C.P, ∑ q ∈ Finset.univ.erase p, ∑ o : Option C.Ω,
      (match o with | none => 0 | some ω => C.w ω) *
        (((match o with | none => 0 | some ω => C.f p ω) -
          (match o with | none => 0 | some ω => C.proxy p ω)) *
         ((match o with | none => 0 | some ω => C.f q ω) -
          (match o with | none => 0 | some ω => C.proxy q ω)))) =
    ∑ p : C.P, ∑ q ∈ Finset.univ.erase p, ∑ ω : C.Ω,
      C.w ω * ((C.f p ω - C.proxy p ω) * (C.f q ω - C.proxy q ω))
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [Fintype.sum_option]
  simp

/-- **The L20.2 source with a zero-weight outcome adjoined to its cell.**
Every analytic field is copied; the cell is the perturbed one.  The mean
identifications, the one-point comparison and the two-point estimate survive
because the zero-weight outcome contributes zero. -/
noncomputable def saddleWithZeroOutcome
    (S : SaddleConcentrationSource) : SaddleConcentrationSource where
  a := S.a
  a_eq := S.a_eq
  L := S.L
  charError := S.charError
  cChar := S.cChar
  cL := S.cL
  L_nonneg := S.L_nonneg
  cL_nonneg := S.cL_nonneg
  L_upper := S.L_upper
  char_sum := S.char_sum
  cell := fun n => cellAddZeroOutcome (S.L_nonneg n) (S.cell n)
  mean_eq := fun n => by
    rw [cellAddZeroOutcome_mean_f]
    exact S.mean_eq n
  one_point := by
    intro n
    change (cellAddZeroOutcome (S.L_nonneg n) (S.cell n)).mean
        (cellAddZeroOutcome (S.L_nonneg n) (S.cell n)).proxy ≤
      2 * paperSaddleMass n
    rw [cellAddZeroOutcome_mean_proxy]
    exact S.one_point n
  two_point := by
    intro n
    change (cellAddZeroOutcome (S.L_nonneg n) (S.cell n)).cross ≤
      (geometricCRTError n + S.charError n) * paperSaddleMass n ^ 2
    rw [cellAddZeroOutcome_cross]
    exact S.two_point n

/-- The number of outcomes of the L20.2 cell at scale `n`. -/
noncomputable def cellOutcomeCard (S : SaddleConcentrationSource) (n : ℕ) : ℕ :=
  @Fintype.card ((S.cell n).Ω) (S.cell n).fintypeΩ

/-- Adjoining the zero-weight outcome increases the outcome count by one. -/
theorem cellOutcomeCard_withZeroOutcome (S : SaddleConcentrationSource) (n : ℕ) :
    cellOutcomeCard (saddleWithZeroOutcome S) n = cellOutcomeCard S n + 1 := by
  unfold cellOutcomeCard saddleWithZeroOutcome cellAddZeroOutcome
  letI : Fintype (S.cell n).Ω := (S.cell n).fintypeΩ
  change Fintype.card (Option (S.cell n).Ω) = Fintype.card ((S.cell n).Ω) + 1
  rw [Fintype.card_option]

/-- The perturbed source is genuinely different from the original one. -/
theorem saddleWithZeroOutcome_ne (S : SaddleConcentrationSource) :
    saddleWithZeroOutcome S ≠ S := by
  intro h
  have hcard := congrArg (fun T => cellOutcomeCard T 0) h
  have hsucc := cellOutcomeCard_withZeroOutcome S 0
  omega

/-! ## 2. L19: the Poisson actual/ideal perturbation

The L19 field is a full `Wave15L19Inputs`, whose first component is a
`PoissonQuotientInputs I`.  We change the ideal mass `ν` at `0` and recompute
`actual` by the defining quotient identity
`actual = (ν + E) / (1 + A)`.  Every other field (the scale, the marks, the
errors, the marginal energies, the denominator data) is copied.  The
`CoupledNumeratorData` and `PoissonDenominatorData` are rebuilt against the new
quotient; their defining sums only mention `E`, `E₁`, `E₂`, `A` and `W`, which
are unchanged. -/

/-- Change `ν` at `0` and leave it alone elsewhere.  The shift is chosen so
that the result is different from `ν` for every input sequence. -/
noncomputable def shiftedNu (ν : ℕ → ℝ) : ℕ → ℝ
  | 0 => if ν 0 = 0 then 1 / 2 else ν 0 / 2
  | n + 1 => ν (n + 1)

theorem shiftedNu_zero (ν : ℕ → ℝ) :
    shiftedNu ν 0 = if ν 0 = 0 then 1 / 2 else ν 0 / 2 := rfl

theorem shiftedNu_succ (ν : ℕ → ℝ) (n : ℕ) :
    shiftedNu ν (n + 1) = ν (n + 1) := rfl

/-- The shifted ideal mass is never equal to the original one. -/
theorem shiftedNu_ne (ν : ℕ → ℝ) : shiftedNu ν ≠ ν := by
  intro h
  have h0 := congrFun h 0
  rw [shiftedNu_zero] at h0
  by_cases hν : ν 0 = 0
  · rw [if_pos hν] at h0
    linarith
  · rw [if_neg hν] at h0
    have : ν 0 = 0 := by linarith
    exact hν this

/-- The Poisson quotient with shifted ideal mass and recomputed actual pair
probability. -/
noncomputable def poissonWithShiftedNu
    (I : PoissonQuotientInputs) : PoissonQuotientInputs where
  W := I.W
  W_nonneg := I.W_nonneg
  W_dominates := I.W_dominates
  mark₁ := I.mark₁
  mark₂ := I.mark₂
  mark₁_prime := I.mark₁_prime
  mark₂_prime := I.mark₂_prime
  mark_distinct := I.mark_distinct
  mark_le := I.mark_le
  sigma := I.sigma
  sigma_pos := I.sigma_pos
  sigma_narrow := I.sigma_narrow
  nu := shiftedNu I.nu
  actual := fun n => (shiftedNu I.nu n + I.E n) / (1 + I.A n)
  nu_nonneg := by
    intro n
    cases n with
    | zero =>
        rw [shiftedNu_zero]
        by_cases h : I.nu 0 = 0
        · rw [if_pos h]; norm_num
        · rw [if_neg h]
          have := I.nu_nonneg 0
          positivity
    | succ n =>
        rw [shiftedNu_succ]
        exact I.nu_nonneg (n + 1)
  nu_le_one := by
    intro n
    cases n with
    | zero =>
        rw [shiftedNu_zero]
        by_cases h : I.nu 0 = 0
        · rw [if_pos h]; norm_num
        · rw [if_neg h]
          have h0 := I.nu_nonneg 0
          have h1 := I.nu_le_one 0
          linarith
    | succ n =>
        rw [shiftedNu_succ]
        exact I.nu_le_one (n + 1)
  E := I.E
  A := I.A
  actual_eq := by intro n; rfl
  E₁ := I.E₁
  E₂ := I.E₂
  E₁_nonneg := I.E₁_nonneg
  E₂_nonneg := I.E₂_nonneg
  c₁ := I.c₁
  c₂ := I.c₂
  η₁ := I.η₁
  η₂ := I.η₂
  η₁_pos := I.η₁_pos
  η₂_pos := I.η₂_pos
  E₁_bound := I.E₁_bound
  E₂_bound := I.E₂_bound
  numerator_energy := I.numerator_energy
  cA := I.cA
  ηA := I.ηA
  ηA_pos := I.ηA_pos
  A_bound := I.A_bound

/-- Rebuild the coupled-numerator certificate against the shifted quotient.
Only `E`, `E₁` and `E₂` are read, and they are copied definitionally. -/
noncomputable def coupledNumeratorWithShiftedNu
    {I : PoissonQuotientInputs} (D : CoupledNumeratorData I) :
    CoupledNumeratorData (poissonWithShiftedNu I) where
  Ω := D.Ω
  S := D.S
  A := D.A
  B := D.B
  fintypeS := D.fintypeS
  fintypeA := D.fintypeA
  fintypeB := D.fintypeB
  phases := D.phases
  weight := D.weight
  weight_nonneg := D.weight_nonneg
  inj₁ := D.inj₁
  inj₂ := D.inj₂
  f := D.f
  g := D.g
  numerator_eq := by
    intro n
    simpa only [poissonWithShiftedNu] using D.numerator_eq n
  marginal₁ := by
    intro n
    simpa only [poissonWithShiftedNu] using D.marginal₁ n
  marginal₂ := by
    intro n
    simpa only [poissonWithShiftedNu] using D.marginal₂ n

/-- Rebuild the Poisson denominator certificate against the shifted quotient.
Only `A` and `W` are read, and they are copied definitionally. -/
noncomputable def poissonDenominatorWithShiftedNu
    {I : PoissonQuotientInputs} (D : PoissonDenominatorData I) :
    PoissonDenominatorData (poissonWithShiftedNu I) where
  xi := D.xi
  xi_pos := D.xi_pos
  xi_le_narrow := D.xi_le_narrow
  zeta := D.zeta
  zeta_nonneg := D.zeta_nonneg
  variation_gap := D.variation_gap
  cDen := D.cDen
  denominator_raw := by
    intro n
    simpa only [poissonWithShiftedNu] using D.denominator_raw n

/-- The full L19 certificate with the Poisson ideal/actual pair shifted.  All
other components, including the scale `W`, the zero-mode certificate and the
thin lattice data, are copied. -/
noncomputable def wave15L19WithShiftedNu
    (C : Wave15L19Inputs) : Wave15L19Inputs where
  I := poissonWithShiftedNu C.I
  M₁ := C.M₁
  M₂ := C.M₂
  hc₁ := C.hc₁
  hη₁ := C.hη₁
  hE₁ := C.hE₁
  hc₂ := C.hc₂
  hη₂ := C.hη₂
  hE₂ := C.hE₂
  Dnum := coupledNumeratorWithShiftedNu C.Dnum
  Dden := poissonDenominatorWithShiftedNu C.Dden
  zeroMode := C.zeroMode
  thinData := C.thinData
  thin_W := C.thin_W

/-- The shifted L19 certificate is genuinely different: its Poisson ideal mass
is `shiftedNu` of the original one. -/
theorem wave15L19WithShiftedNu_ne (C : Wave15L19Inputs) :
    wave15L19WithShiftedNu C ≠ C := by
  intro h
  have hnu := congrArg (fun C : Wave15L19Inputs => C.I.nu) h
  have hnu' : shiftedNu C.I.nu = C.I.nu := by
    simpa only [wave15L19WithShiftedNu, poissonWithShiftedNu] using hnu
  exact shiftedNu_ne C.I.nu hnu'

/-! ## 3. L20.4: the pair-constant perturbation

The L20.4 source is a type-erased carrier of `L20_4SourcedLeafInputs`.  The
pair data carries a Paley–Zygmund constant `a` with `0 < a` and
`a ≤ a₀ / 2`.  Replacing `a` by `a / 2` preserves both inequalities, and no
other field mentions `a`.  The resulting source has a different pair law. -/

/-- Halve the Paley–Zygmund constant of the L20.4 pair data. -/
noncomputable def twoPointAltWithHalfA {Ω : Type*} [Fintype Ω]
    (P : TwoPointAltReducedData Ω) : TwoPointAltReducedData Ω where
  μ := P.μ
  good := P.good
  childRoot := P.childRoot
  Z := P.Z
  a := P.a / 2
  a_pos := div_pos P.a_pos (by norm_num)
  a₀ := P.a₀
  a₀_pos := P.a₀_pos
  a_le := by
    have h := P.a_le
    have ha := P.a_pos
    linarith
  cM := P.cM
  cM_nonneg := P.cM_nonneg
  cV := P.cV
  cV_nonneg := P.cV_nonneg
  cB := P.cB
  cV_lt_cB := P.cV_lt_cB
  cR := P.cR
  cR_nonneg := P.cR_nonneg
  cG := P.cG
  cB_le_cG := P.cB_le_cG
  mean_upper := P.mean_upper
  height_upper := P.height_upper
  Z_nonneg := P.Z_nonneg
  child_root_mass_lower := P.child_root_mass_lower
  good_complement := P.good_complement
  mean_lower := P.mean_lower
  cDyad := P.cDyad
  cDyad_nonneg := P.cDyad_nonneg
  dyadCard := P.dyadCard
  dyadCard_le := P.dyadCard_le
  poolSize := P.poolSize
  poolSize_ge := P.poolSize_ge
  event_pos := P.event_pos

/-- The sourced L20.4 leaf with the pair constant halved. -/
noncomputable def sourcedLeafWithHalfA {Ω P : Type*} [Fintype Ω] [DecidableEq P]
    (D : L20_4SourcedLeafInputs Ω P) : L20_4SourcedLeafInputs Ω P where
  pair := twoPointAltWithHalfA D.pair
  top := D.top
  dyad := D.dyad

universe u

/-- The type-erased L20.4 source with the pair constant halved. -/
noncomputable def wave14L20_4WithHalfA (S : Wave14L20_4Source.{u}) :
    Wave14L20_4Source.{u} where
  Ω := S.Ω
  P := S.P
  instΩ := S.instΩ
  instP := S.instP
  data := @sourcedLeafWithHalfA S.Ω S.P S.instΩ S.instP S.data

/-- The Paley–Zygmund constant read from the source. -/
noncomputable def pairA (S : Wave14L20_4Source.{u}) : ℝ :=
  letI : Fintype S.Ω := S.instΩ
  letI : DecidableEq S.P := S.instP
  S.data.pair.a

theorem pairA_withHalfA (S : Wave14L20_4Source.{u}) :
    pairA (wave14L20_4WithHalfA S) = pairA S / 2 := by
  simp [pairA, wave14L20_4WithHalfA, sourcedLeafWithHalfA, twoPointAltWithHalfA]

/-- The halved-constant source is genuinely different. -/
theorem wave14L20_4WithHalfA_ne (S : Wave14L20_4Source.{u}) :
    wave14L20_4WithHalfA S ≠ S := by
  intro h
  have hA := congrArg pairA h
  rw [pairA_withHalfA] at hA
  have ha : 0 < pairA S := by
    letI : Fintype S.Ω := S.instΩ
    letI : DecidableEq S.P := S.instP
    change 0 < S.data.pair.a
    exact S.data.pair.a_pos
  linarith

/-! ## 4. The residual bundle and the epoch extension

`AnalyticResidual` is the exact additional data.  `EpochAnalytic` pairs an
epoch family with one such residual.  The equivalence with
`EpochFamily × AnalyticResidual` makes the independence of the two factors
formal. -/

/-- The epoch family of `PaperResidualFor44`. -/
abbrev EpochFamily : Type 1 := ∀ n, 3 ≤ n → ConcreteEpochData n

/-- **The exact additional analytic data.**  This is one full L19 certificate,
one full L20.2 source, and one full L20.4 source.  No field of
`ConcreteEpochData` determines any of them. -/
structure AnalyticResidual where
  /-- The full L19 certificate. -/
  l19 : Wave15L19Inputs
  /-- L20.2: the paper-mass saddle concentration source. -/
  l20_2 : SaddleConcentrationSource
  /-- L20.4: the sourced child-root-conditioned two-point data. -/
  l20_4 : Wave14L20_4Source

/-- The extra data needed for L19 is exactly a full `Wave15L19Inputs`. -/
abbrev L19AdditionalData := Wave15L19Inputs

/-- The extra data needed for L20.2 is exactly a full
`SaddleConcentrationSource`. -/
abbrev L20_2AdditionalData := SaddleConcentrationSource

/-- The extra data needed for L20.4 is exactly a full
`Wave14L20_4Source`. -/
abbrev L20_4AdditionalData := Wave14L20_4Source.{0}

/-- The residual bundle is inhabited exactly when each of the three additional
data components is inhabited.  No component is supplied by the epoch. -/
theorem analyticResidual_nonempty_iff :
    Nonempty AnalyticResidual ↔
      Nonempty L19AdditionalData ∧ Nonempty L20_2AdditionalData ∧
        Nonempty L20_4AdditionalData := by
  constructor
  · rintro ⟨R⟩
    exact ⟨⟨R.l19⟩, ⟨R.l20_2⟩, ⟨R.l20_4⟩⟩
  · rintro ⟨⟨l19⟩, ⟨l20_2⟩, ⟨l20_4⟩⟩
    exact ⟨{ l19 := l19, l20_2 := l20_2, l20_4 := l20_4 }⟩

/-- An epoch family together with the residual analytic data.  This is the
shape of the three fields of `PaperResidualFor44` plus its concrete epoch. -/
structure EpochAnalytic where
  /-- The concrete S0–S9 epoch family. -/
  epoch : EpochFamily
  /-- The full L19 certificate. -/
  l19 : Wave15L19Inputs
  /-- L20.2: the paper-mass saddle concentration source. -/
  l20_2 : SaddleConcentrationSource
  /-- L20.4: the sourced child-root-conditioned two-point data. -/
  l20_4 : Wave14L20_4Source

namespace EpochAnalytic

/-- Forget the epoch and keep the residual. -/
def toResidual (A : EpochAnalytic) : AnalyticResidual where
  l19 := A.l19
  l20_2 := A.l20_2
  l20_4 := A.l20_4

/-- Adjoin a residual bundle to a fixed epoch family. -/
def ofEpochAndResidual (D : EpochFamily) (R : AnalyticResidual) : EpochAnalytic where
  epoch := D
  l19 := R.l19
  l20_2 := R.l20_2
  l20_4 := R.l20_4

@[simp] theorem ofEpochAndResidual_epoch (D : EpochFamily) (R : AnalyticResidual) :
    (ofEpochAndResidual D R).epoch = D := rfl

@[simp] theorem ofEpochAndResidual_residual (D : EpochFamily) (R : AnalyticResidual) :
    (ofEpochAndResidual D R).toResidual = R := rfl

@[simp] theorem toResidual_ofEpochAndResidual (D : EpochFamily) (R : AnalyticResidual) :
    (ofEpochAndResidual D R).toResidual = R := rfl

/-- Two extensions with the same residual have the same analytic fields. -/
theorem residual_eq_of_toResidual_eq {A B : EpochAnalytic}
    (h : A.toResidual = B.toResidual) : A.l19 = B.l19 ∧ A.l20_2 = B.l20_2 ∧
      A.l20_4 = B.l20_4 :=
  ⟨congrArg AnalyticResidual.l19 h, congrArg AnalyticResidual.l20_2 h,
    congrArg AnalyticResidual.l20_4 h⟩

end EpochAnalytic

/-- The product decomposition: epoch data and analytic residual are independent
coordinates. -/
def epochAnalyticEquiv : EpochAnalytic ≃ EpochFamily × AnalyticResidual where
  toFun A := (A.epoch, A.toResidual)
  invFun p := EpochAnalytic.ofEpochAndResidual p.1 p.2
  left_inv := by
    intro A
    cases A
    rfl
  right_inv := by
    intro p
    cases p with
    | mk D R =>
        cases R
        rfl

/-- An epoch/analytic bundle exists exactly when an epoch family and the
residual bundle both exist. -/
theorem epochAnalytic_nonempty_iff :
    Nonempty EpochAnalytic ↔ Nonempty EpochFamily ∧ Nonempty AnalyticResidual := by
  constructor
  · rintro ⟨A⟩
    exact ⟨⟨A.epoch⟩, ⟨A.toResidual⟩⟩
  · rintro ⟨⟨D⟩, ⟨R⟩⟩
    exact ⟨EpochAnalytic.ofEpochAndResidual D R⟩

/-! ## 5. Non-determination of each analytic field by the epoch

Each theorem below keeps the epoch and the other two analytic coordinates
fixed, and changes one coordinate.  This is the formal content of "the epoch
record does not determine the analytic data": the fibre of the epoch
projection over any fixed epoch has at least two points in each analytic
direction. -/

/-- The epoch and the other two analytic fields do not determine `l19`. -/
theorem epoch_does_not_determine_l19 (A : EpochAnalytic) :
    ∃ B : EpochAnalytic,
      B.epoch = A.epoch ∧ B.l19 ≠ A.l19 ∧
        B.l20_2 = A.l20_2 ∧ B.l20_4 = A.l20_4 := by
  refine ⟨{ A with l19 := wave15L19WithShiftedNu A.l19 }, rfl, ?_, rfl, rfl⟩
  simpa only [EpochAnalytic.toResidual, wave15L19WithShiftedNu] using
    wave15L19WithShiftedNu_ne A.l19

/-- The epoch and the other two analytic fields do not determine `l20_2`. -/
theorem epoch_does_not_determine_l20_2 (A : EpochAnalytic) :
    ∃ B : EpochAnalytic,
      B.epoch = A.epoch ∧ B.l19 = A.l19 ∧
        B.l20_2 ≠ A.l20_2 ∧ B.l20_4 = A.l20_4 := by
  refine ⟨{ A with l20_2 := saddleWithZeroOutcome A.l20_2 }, rfl, rfl, ?_, rfl⟩
  simpa only [EpochAnalytic.toResidual, saddleWithZeroOutcome] using
    saddleWithZeroOutcome_ne A.l20_2

/-- The epoch and the other two analytic fields do not determine `l20_4`. -/
theorem epoch_does_not_determine_l20_4 (A : EpochAnalytic) :
    ∃ B : EpochAnalytic,
      B.epoch = A.epoch ∧ B.l19 = A.l19 ∧
        B.l20_2 = A.l20_2 ∧ B.l20_4 ≠ A.l20_4 := by
  refine ⟨{ A with l20_4 := wave14L20_4WithHalfA A.l20_4 }, rfl, rfl, rfl, ?_⟩
  simpa only [EpochAnalytic.toResidual, wave14L20_4WithHalfA] using
    wave14L20_4WithHalfA_ne A.l20_4

/-- **No analytic coordinate is forced by the epoch.**  There is an extension
with the same epoch but with all three analytic fields different. -/
theorem epoch_determines_no_analytic_field (A : EpochAnalytic) :
    ∃ B : EpochAnalytic,
      B.epoch = A.epoch ∧ B.l19 ≠ A.l19 ∧
        B.l20_2 ≠ A.l20_2 ∧ B.l20_4 ≠ A.l20_4 := by
  refine ⟨{ A with
    l19 := wave15L19WithShiftedNu A.l19
    l20_2 := saddleWithZeroOutcome A.l20_2
    l20_4 := wave14L20_4WithHalfA A.l20_4 }, rfl, ?_, ?_, ?_⟩
  · simpa only [EpochAnalytic.toResidual, wave15L19WithShiftedNu] using
      wave15L19WithShiftedNu_ne A.l19
  · simpa only [EpochAnalytic.toResidual, saddleWithZeroOutcome] using
      saddleWithZeroOutcome_ne A.l20_2
  · simpa only [EpochAnalytic.toResidual, wave14L20_4WithHalfA] using
      wave14L20_4WithHalfA_ne A.l20_4

/-- The fibre of the epoch projection over any fixed bundle has at least two
points. -/
theorem epoch_fiber_nontrivial (A : EpochAnalytic) :
    ∃ B : EpochAnalytic, B.epoch = A.epoch ∧ B ≠ A := by
  obtain ⟨B, hE, h19, _h2, _h4⟩ := epoch_determines_no_analytic_field A
  refine ⟨B, hE, ?_⟩
  intro hBA
  apply h19
  rw [hBA]

/-! ## 6. Non-vacuity of the residual with genuine positive losses

These are existence statements for the residual coordinates, used only to show
that the additional data is not empty.  They are not definitions of `l19`,
`l20_2` or `l20_4` from the epoch. -/

/-- The concrete L19 assembly has positive Poisson, zero-mode and thin losses. -/
theorem l19_residual_nonvacuous :
    ∃ C : Wave15L19Inputs,
      0 < C.toL19FullCertificate.toL19Inputs.poisson.loss 0 ∧
        0 < C.toL19FullCertificate.toL19Inputs.zeroMode.loss 0 ∧
          0 < C.toL19FullCertificate.toL19Inputs.thin.loss 0 :=
  ⟨wave15L19Concrete,
    wave15L19Concrete_poisson_loss_pos 0,
    wave15L19Concrete_zeroMode_loss_pos 0,
    wave15L19Concrete_thin_loss_pos 0⟩

/-- The paper-mass L20.2 source has strictly positive concentration loss at
every scale. -/
theorem l20_2_residual_nonvacuous :
    ∃ S : SaddleConcentrationSource, ∀ n, 0 < S.toConcentrationLeaf.loss n :=
  ⟨source, source_loss_pos⟩

/-- The L20.4 source built from an elliptic `L21_2Inputs`.  The elliptic input
is exactly the residual recorded in `RandomizedL20_4SourceWitness`. -/
noncomputable def l20_4OfElliptic
    (E : Cogentic.RandomizedL21_2.L21_2Inputs) : Wave14L20_4Source where
  Ω := Bool
  P := ℕ
  instΩ := inferInstance
  instP := inferInstance
  data := sourcedLeafOfElliptic E

/-- The L20.4 source built from an elliptic input has strictly positive
assembled loss. -/
theorem l20_4OfElliptic_loss_pos
    (E : Cogentic.RandomizedL21_2.L21_2Inputs) (n : ℕ) :
    0 < (l20_4OfElliptic E).toSubexpLeaf.loss n := by
  dsimp only [l20_4OfElliptic, Wave14L20_4Source.toSubexpLeaf]
  exact sourcedLeafOfElliptic_loss_pos E n

/-- Conditional non-vacuity of the L20.4 residual: an elliptic `L21_2Inputs`
produces a source whose assembled loss is positive at every scale. -/
theorem l20_4_residual_nonvacuous
    (E : Cogentic.RandomizedL21_2.L21_2Inputs) :
    ∃ S : Wave14L20_4Source.{0}, ∀ n, 0 < S.toSubexpLeaf.loss n :=
  ⟨l20_4OfElliptic E, l20_4OfElliptic_loss_pos E⟩

/-! ## 7. The same residual inside `PaperResidualFor44`

The three fields of the Wave-44 record are exactly the `AnalyticResidual`
coordinates, and the `concrete`/`concrete_eq` fields are exactly the epoch
family.  This section records the projection, so the abstract statement above
applies to the paper endpoint record without changing it. -/

section PaperResidual

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → Cogentic.RandomizedEpochAssembly.HardEpochData n} {D : ℝ}

/-- The residual coordinates of a Wave-44 record. -/
noncomputable def paperResidualToAnalyticResidual
    (I : Cogentic.RandomizedPaperEndpointWave44.PaperResidualFor44
      line K ι N χ E D) : AnalyticResidual where
  l19 := I.l19
  l20_2 := I.l20_2
  l20_4 := I.l20_4

/-- The concrete epoch family of a Wave-44 record. -/
noncomputable def paperResidualToEpochFamily
    (I : Cogentic.RandomizedPaperEndpointWave44.PaperResidualFor44
      line K ι N χ E D) : EpochFamily :=
  I.concrete

/-- The Wave-44 record gives an `EpochAnalytic` bundle.  This is the bridge
between the paper record and the non-determination theorems. -/
noncomputable def paperResidualToEpochAnalytic
    (I : Cogentic.RandomizedPaperEndpointWave44.PaperResidualFor44
      line K ι N χ E D) : EpochAnalytic where
  epoch := paperResidualToEpochFamily I
  l19 := I.l19
  l20_2 := I.l20_2
  l20_4 := I.l20_4

@[simp] theorem paperResidualToEpochAnalytic_epoch
    (I : Cogentic.RandomizedPaperEndpointWave44.PaperResidualFor44
      line K ι N χ E D) :
    (paperResidualToEpochAnalytic I).epoch = I.concrete := rfl

@[simp] theorem paperResidualToEpochAnalytic_residual
    (I : Cogentic.RandomizedPaperEndpointWave44.PaperResidualFor44
      line K ι N χ E D) :
    (paperResidualToEpochAnalytic I).toResidual =
      paperResidualToAnalyticResidual I := rfl

/-- Applying the L19 perturbation to the Wave-44 residual produces another
bundle with exactly the same concrete epoch, `concrete_eq`, sample laws and
stage costs.  Only the L19 coordinate changes. -/
theorem paperResidual_epoch_fiber_l19
    (I : Cogentic.RandomizedPaperEndpointWave44.PaperResidualFor44
      line K ι N χ E D) :
    ∃ B : EpochAnalytic,
      B.epoch = I.concrete ∧ B.l19 ≠ I.l19 ∧
        B.l20_2 = I.l20_2 ∧ B.l20_4 = I.l20_4 :=
  epoch_does_not_determine_l19 (paperResidualToEpochAnalytic I)

/-- The analogous statement for `l20_2`. -/
theorem paperResidual_epoch_fiber_l20_2
    (I : Cogentic.RandomizedPaperEndpointWave44.PaperResidualFor44
      line K ι N χ E D) :
    ∃ B : EpochAnalytic,
      B.epoch = I.concrete ∧ B.l19 = I.l19 ∧
        B.l20_2 ≠ I.l20_2 ∧ B.l20_4 = I.l20_4 :=
  epoch_does_not_determine_l20_2 (paperResidualToEpochAnalytic I)

/-- The analogous statement for `l20_4`. -/
theorem paperResidual_epoch_fiber_l20_4
    (I : Cogentic.RandomizedPaperEndpointWave44.PaperResidualFor44
      line K ι N χ E D) :
    ∃ B : EpochAnalytic,
      B.epoch = I.concrete ∧ B.l19 = I.l19 ∧
        B.l20_2 = I.l20_2 ∧ B.l20_4 ≠ I.l20_4 :=
  epoch_does_not_determine_l20_4 (paperResidualToEpochAnalytic I)

end PaperResidual

/-! ## 8. Axiom audit -/

#print axioms saddleWithZeroOutcome_ne
#print axioms wave15L19WithShiftedNu_ne
#print axioms wave14L20_4WithHalfA_ne
#print axioms epoch_does_not_determine_l19
#print axioms epoch_does_not_determine_l20_2
#print axioms epoch_does_not_determine_l20_4
#print axioms epoch_determines_no_analytic_field
#print axioms epoch_fiber_nontrivial
#print axioms paperResidual_epoch_fiber_l19
#print axioms paperResidual_epoch_fiber_l20_2
#print axioms paperResidual_epoch_fiber_l20_4
#print axioms analyticResidual_nonempty_iff
#print axioms epochAnalytic_nonempty_iff
#print axioms l19_residual_nonvacuous
#print axioms l20_2_residual_nonvacuous
#print axioms l20_4_residual_nonvacuous

end Cogentic.RandomizedL19L20FromEpoch
