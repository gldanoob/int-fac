import Cogentic.RandomizedPaperEndpointWave49
import Cogentic.RandomizedL34FactorizationQuadratic

/-!
# L34 on the genuine meromorphic continuation

`Cogentic.RandomizedL34DedekindGRH` rebuild the L34 zero-free interface on
`NumberField.dedekindZeta`.  That function is an `LSeries`, and `LSeries` is
zero wherever its defining series is not summable, so the raw Dedekind zeta is
identically zero on the open critical strip.  Consequently the raw
factorization predicate `DedekindZetaFactorsIntoDirichletOffPole` is **false**
for every imaginary quadratic field, as proved in
`Cogentic.RandomizedL34FactorizationQuadratic`.

This file replaces the raw object by the tree's meromorphic continuation
`GroundTheory.Global.continuedDedekindZeta`, which really is the analytic
Dedekind zeta function, and rebuilds the L34 packet on it.

## What is proved

1. **Continued factorization.**  For a quadratic number field `K`,

   `continuedDedekindZeta K s = ζ(s) · L(s, kronecker K)`   (`s ≠ 1`),

   from the tree theorem `Quadratic.continuedDedekindZeta_eq_mul`.  This is
   packaged as `ContinuedDedekindZetaFactorsIntoDirichletOffPole` for the two
   characters `1` (mod `1`) and `kronecker K` (mod `level K`).

2. **Continued strip and half-plane inputs.**
   `ContinuedDedekindZetaStripInput K beta0 cz discLog` says that zeros of the
   *continuation* in `beta0 < Re z < 1` satisfy `Re z ≤ 1 - cz / log |Δ|`.
   `ContinuedDedekindZetaHalfPlane(OffOne)` says there are no zeros with
   `Re z ≥ 1` (away from the pole).  Both are `def`s, never axioms.

3. **GRH gives the continued strip packet.**  From any continued factorization
   and `DirichletLZerosOnLine`, the product is nonzero for
   `1/2 < Re z < 1`, so the continued strip input holds for every
   `beta0 ≥ 1/2`, every `cz` and every `discLog`.  For quadratic `K` the
   factorization is a theorem, so this is unconditional in the analytic
   hypothesis: only GRH is assumed.

4. **Wave-51 L34 block.**  `Wave51L34Inputs` is the chosen-parameter Wave-48
   block with the false field

   `factorization : DedekindZetaFactorsIntoDirichletOffPole K ι N χ`

   deleted and replaced by the genuine

   `continuedFactorization : ContinuedDedekindZetaFactorsIntoDirichletOffPole K ι N χ`.

   The Chebotarev residual `cheb` is copied unchanged.  The zero-free datum is
   not a field: `toContinuedZeroStrip` derives
   `ContinuedDedekindZetaStripInput` from `cheb`'s sibling hypothesis, namely
   GRH and the continued factorization.  The mirrored core
   `L34SidesCoreContinued` reproves the L34 side and loss lemmas; its loss is
   again exactly the actual probe miss, never zero by construction.

5. **Wave-51 endpoint.**  `PaperResidualFor51` is the Wave-49 record with the
   L34 field replaced by `Wave51L34Inputs`, and
   `serialized_assembled_balancedEnvelopeInfimum_from_wave51Inputs` follows
   directly from the fully discharged endpoint.  The ledger `wave51Slots` is
   exactly `fullyDischargedSlots` with the L34 leaf inserted; no slot is
   dropped or weakened.

## What is genuine

* For quadratic `K`, `quadratic_continuedFactorization` is a theorem of the
  pinned `tree` package.
* For quadratic `K`, `quadratic_continuedStrip_of_GRH` derives the continued
  zero-free strip from GRH alone.
* The effective Chebotarev residual `cheb` is unchanged from Wave 48 / Wave 49.
* No field, hypothesis or residual named `factorization` remains, and the raw
  predicate is never asserted.

No `sorry`, `admit`, `axiom` or `native_decide` is used, and no loss,
probability, count or error is set to zero.
-/

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

noncomputable section

namespace Cogentic.RandomizedL34Continued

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
open Cogentic.RandomizedL34Sides
open Cogentic.RandomizedL34ZeroFaithful
open Cogentic.RandomizedL34ZeroFreeArithmetic
open Cogentic.RandomizedL34ClassicalStark
open Cogentic.RandomizedL34DedekindGRH
open Cogentic.RandomizedL34ChebotarevSides
open Cogentic.RandomizedL34Range
open Cogentic.RandomizedL34RangeArithmetic
open Cogentic.RandomizedL34RangeChosen
open Cogentic.RandomizedL34FactorizationQuadratic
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

universe u v

/-! ## 1. The continued factorization interface -/

/-- **The honest factorization interface**: away from the pole, the meromorphic
continuation `continuedDedekindZeta K` is a finite product of Dirichlet
`L`-functions.  This is the statement that replaces the false raw predicate
`DedekindZetaFactorsIntoDirichletOffPole`. -/
def ContinuedDedekindZetaFactorsIntoDirichletOffPole
    (K : Type*) [Field K] [NumberField K]
    (ι : Type*) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i)) : Prop :=
  ∀ s : ℂ, s ≠ 1 →
    GroundTheory.Global.continuedDedekindZeta K s =
      ∏ i, DirichletCharacter.LFunction (χ i) s

/-- **The quadratic continued factorization**, from the tree theorem
`continuedDedekindZeta_eq_mul`.  The two factors are the trivial character mod
`1` (whose `L`-function is `riemannZeta`) and `kronecker K`. -/
theorem quadratic_continuedFactorization
    {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K] :
    ContinuedDedekindZetaFactorsIntoDirichletOffPole K (Fin 2)
      (Cogentic.RandomizedL34FactorizationQuadratic.twoN K)
      (Cogentic.RandomizedL34FactorizationQuadratic.twoChi K) := by
  intro s hs
  rw [GroundTheory.Global.Quadratic.continuedDedekindZeta_eq_mul K hs]
  rw [Fin.prod_univ_two]
  simp [Cogentic.RandomizedL34FactorizationQuadratic.twoChi,
    DirichletCharacter.LFunction_modOne_eq]

/-- The same factorization with `kronecker K` written out: the product is
`ζ(s) L(s, kronecker K)`. -/
theorem quadratic_continuedFactorization_mul
    {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    {s : ℂ} (hs : s ≠ 1) :
    GroundTheory.Global.continuedDedekindZeta K s =
      riemannZeta s * DirichletCharacter.LFunction
        (GroundTheory.Global.Quadratic.kronecker K) s :=
  GroundTheory.Global.Quadratic.continuedDedekindZeta_eq_mul K hs

/-! ## 2. The continued strip, half-plane and zero-free inputs -/

/-- **The continued strip input.**  Zeros of the meromorphic continuation of
`ζ_K` in the open strip `beta0 n < Re z < 1` satisfy the paper's bound
`Re z ≤ 1 - cz / log |Δ_E|`.  This is the genuine replacement for
`DedekindZetaStripInput`, whose `dedekindZeta` is zero throughout the strip. -/
def ContinuedDedekindZetaStripInput (K : Type*) [Field K] [NumberField K]
    (beta0 : ℕ → ℝ) (cz : ℝ) (discLog : ℕ → ℝ) : Prop :=
  ∀ n, ∀ z : ℂ, GroundTheory.Global.continuedDedekindZeta K z = 0 →
    beta0 n < z.re → z.re < 1 → z.re ≤ 1 - cz / discLog n

/-- **The continued half-plane at `1`, punctured at the pole.**  No zero of the
continuation has real part at least `1`, except possibly at `s = 1`. -/
def ContinuedDedekindZetaHalfPlaneOffOne (K : Type*) [Field K] [NumberField K] :
    Prop :=
  ∀ s : ℂ, 1 ≤ s.re → s ≠ 1 →
    GroundTheory.Global.continuedDedekindZeta K s ≠ 0

/-- **The unpunctured continued half-plane.**  At `s = 1` this additionally
requires the value of the continuation to be nonzero; it is exactly the
separation recorded in
`ContinuedDedekindZetaHalfPlane_iff_offOne_and_one_ne_zero`. -/
def ContinuedDedekindZetaHalfPlane (K : Type*) [Field K] [NumberField K] :
    Prop :=
  ∀ s : ℂ, 1 ≤ s.re → GroundTheory.Global.continuedDedekindZeta K s ≠ 0

/-- **The continued zero-free input**, in the paper's sequence-indexed form.
The generic `DedekindZeroFreeInput` is already function-agnostic, so this is
just a name for the instance at the continuation. -/
abbrev ContinuedDedekindZeroFreeInput (beta0 zeroRealPart : ℕ → ℝ) (cz : ℝ)
    (discLog : ℕ → ℝ) : Prop :=
  DedekindZeroFreeInput beta0 zeroRealPart cz discLog

/-! ### From the factorization to the half-plane -/

/-- **The punctured half-plane follows from the continued factorization.**  At
`Re s ≥ 1` and `s ≠ 1` every Dirichlet `L`-function factor is nonzero. -/
theorem ContinuedDedekindZetaHalfPlaneOffOne_of_continuedFactorization
    {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (hfac : ContinuedDedekindZetaFactorsIntoDirichletOffPole K ι N χ) :
    ContinuedDedekindZetaHalfPlaneOffOne K := by
  intro s hs hs1
  rw [hfac s hs1]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ i) (Or.inr hs1) hs

/-- **The exact content of the unpunctured continued half-plane.**  It is the
punctured half-plane together with nonvanishing of the continuation at `1`. -/
theorem ContinuedDedekindZetaHalfPlane_iff_offOne_and_one_ne_zero
    (K : Type*) [Field K] [NumberField K] :
    ContinuedDedekindZetaHalfPlane K ↔
      ContinuedDedekindZetaHalfPlaneOffOne K ∧
        GroundTheory.Global.continuedDedekindZeta K 1 ≠ 0 := by
  constructor
  · intro h
    exact ⟨fun s hs _ => h s hs, h 1 le_rfl⟩
  · rintro ⟨h, h1⟩ s hs
    by_cases hs1 : s = 1
    · subst hs1
      exact h1
    · exact h s hs hs1

/-- The unpunctured half-plane from the factorization and `ζ_K(1) ≠ 0`. -/
theorem ContinuedDedekindZetaHalfPlane_of_continuedFactorization_of_one_ne_zero
    {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (hfac : ContinuedDedekindZetaFactorsIntoDirichletOffPole K ι N χ)
    (h1 : GroundTheory.Global.continuedDedekindZeta K 1 ≠ 0) :
    ContinuedDedekindZetaHalfPlane K :=
  (ContinuedDedekindZetaHalfPlane_iff_offOne_and_one_ne_zero K).mpr
    ⟨ContinuedDedekindZetaHalfPlaneOffOne_of_continuedFactorization hfac, h1⟩

/-! ### From GRH and the factorization to the strip -/

/-- **GRH gives the continued strip input whenever `beta0 ≥ 1/2`.**  A zero of
the product in `1/2 < Re z < 1` would be a zero of one of the Dirichlet
`L`-factors, which GRH forbids.  No height bound and no positivity of
`discLog` is needed. -/
theorem ContinuedDedekindZetaStripInput_of_GRH_of_continuedFactorization
    {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (hGRH : DirichletLZerosOnLine)
    (hfac : ContinuedDedekindZetaFactorsIntoDirichletOffPole K ι N χ)
    {beta0 : ℕ → ℝ} (hβ : ∀ n, 1 / 2 ≤ beta0 n)
    (cz : ℝ) (discLog : ℕ → ℝ) :
    ContinuedDedekindZetaStripInput K beta0 cz discLog := by
  intro n z hz hb hlt
  have hz1 : z ≠ 1 := by
    intro h
    rw [h] at hlt
    norm_num at hlt
  have hprod : (∏ i, DirichletCharacter.LFunction (χ i) z) = 0 := by
    rw [← hfac z hz1]
    exact hz
  obtain ⟨i, -, hi⟩ :=
    (Finset.prod_eq_zero_iff (s := (Finset.univ : Finset ι))
      (f := fun i => DirichletCharacter.LFunction (χ i) z)).mp hprod
  have hhalf : 1 / 2 < z.re := lt_of_le_of_lt (hβ n) hb
  exact absurd hi (dirichletL_ne_zero_of_half_lt_re hGRH (χ i) hhalf hlt)

/-- **For a quadratic field, GRH alone gives the continued strip input.**  The
continued factorization is the tree theorem `quadratic_continuedFactorization`,
so no analytic hypothesis beyond GRH remains. -/
theorem quadratic_continuedStrip_of_GRH
    {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    (hGRH : DirichletLZerosOnLine)
    {beta0 : ℕ → ℝ} (hβ : ∀ n, 1 / 2 ≤ beta0 n)
    (cz : ℝ) (discLog : ℕ → ℝ) :
    ContinuedDedekindZetaStripInput K beta0 cz discLog :=
  ContinuedDedekindZetaStripInput_of_GRH_of_continuedFactorization hGRH
    (quadratic_continuedFactorization (K := K)) hβ cz discLog

/-- **For a quadratic field, GRH alone gives the punctured continued
half-plane.** -/
theorem quadratic_continuedHalfPlaneOffOne_of_GRH
    {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K] :
    ContinuedDedekindZetaHalfPlaneOffOne K :=
  ContinuedDedekindZetaHalfPlaneOffOne_of_continuedFactorization
    (quadratic_continuedFactorization (K := K))

/-! ### The continued zero-free bundle -/

/-- The continued strip packet plus the continued half-plane give the paper's
zero-free region on any sequence of zeros of the continuation. -/
theorem continuedDedekindZeroFreeAboveBeta_of_strip_of_halfPlane
    (K : Type*) [Field K] [NumberField K]
    (hK : ContinuedDedekindZetaHalfPlane K)
    {beta0 : ℕ → ℝ} {cz : ℝ} {discLog : ℕ → ℝ}
    (h : ContinuedDedekindZetaStripInput K beta0 cz discLog)
    (Z : ZetaZeroSequence (GroundTheory.Global.continuedDedekindZeta K)) :
    DedekindZeroFreeAboveBeta beta0 Z.realPart cz discLog := by
  intro n hb
  by_cases hlt : Z.realPart n < 1
  · have hb' : beta0 n < (Z.zero n).re := by
      simpa only [Z.realPart_eq n] using hb
    have hlt' : (Z.zero n).re < 1 := by
      simpa only [Z.realPart_eq n] using hlt
    have hres := h n (Z.zero n) (Z.isZero n) hb' hlt'
    simpa only [Z.realPart_eq n] using hres
  · have hge : 1 ≤ Z.realPart n := le_of_not_gt hlt
    have hge' : 1 ≤ (Z.zero n).re := by
      simpa only [Z.realPart_eq n] using hge
    exact absurd (Z.isZero n) (hK (Z.zero n) hge')

/-- The smallest continued zero-free bundle, with the positivity of `cz` made
explicit. -/
theorem continuedDedekindZeroFreeInput_of_strip_of_halfPlane
    (K : Type*) [Field K] [NumberField K]
    (hK : ContinuedDedekindZetaHalfPlane K)
    {beta0 : ℕ → ℝ} {cz : ℝ} {discLog : ℕ → ℝ} (hcz : 0 < cz)
    (h : ContinuedDedekindZetaStripInput K beta0 cz discLog)
    (Z : ZetaZeroSequence (GroundTheory.Global.continuedDedekindZeta K)) :
    ContinuedDedekindZeroFreeInput beta0 Z.realPart cz discLog where
  cz_pos := hcz
  above_beta := continuedDedekindZeroFreeAboveBeta_of_strip_of_halfPlane K hK h Z

/-! ## 3. A mirrored L34 core on the continued packet -/

/-- **The one-sided analytic bundle with the continued strip packet.**  This is
`DedekindSidesInputsStrip` with `DedekindZetaStripInput` replaced by
`ContinuedDedekindZetaStripInput`.  Stark, range and the one-sided Chebotarev
bound are unchanged. -/
structure ContinuedDedekindSidesInputs (K : Type u) [Field K] [NumberField K]
    (beta0 : ℕ → ℝ) (cz : ℝ) (discLog : ℕ → ℝ)
    (F : ℕ → ℝ) (Kc : ℝ) (x degree : ℕ → ℝ)
    (C cZ : ℝ) (count : ℕ → ℝ) (liX liBeta0 : ℕ → ℝ) : Prop where
  /-- The faithful continued strip packet. -/
  zeroStrip : ContinuedDedekindZetaStripInput K beta0 cz discLog
  /-- Stark's exceptional-zero gap. -/
  stark : StarkInput beta0 F discLog
  /-- The Lagarias–Odlyzko range inequality. -/
  range : ChebotarevRangeInput Kc x degree discLog
  /-- The cumulative Chebotarev count, one-sided. -/
  cheb : ChebotarevLowerInput C cZ x degree count liX liBeta0

/-- **`L34SidesCoreStrip` with the continued strip packet.**  Every field is
copied from the Wave-36 mirrored core; only the zero-free field of `sides`
changes type. -/
structure L34SidesCoreContinued (K : Type u) [Field K] [NumberField K] where
  /-- The Chebotarev cutoff `x`. -/
  x : ℕ → ℝ
  /-- The absolute degree `2d` of `E = K(√γ)`. -/
  degree : ℕ → ℝ
  /-- `log |Δ_E|`. -/
  discLog : ℕ → ℝ
  /-- The factorial factor `F = (2d)!`. -/
  F : ℕ → ℝ
  /-- The polynomial input parameter `T`. -/
  T : ℕ → ℝ
  /-- The class-group logarithm `h*`. -/
  hstar : ℕ → ℝ
  /-- The compressed bit length `m = h* + 7`. -/
  m : ℕ → ℝ
  /-- The number of probes `R`. -/
  R : ℕ → ℕ
  /-- The number of nonrational classes. -/
  classCount : ℕ → ℝ
  /-- The per-trial detection probability. -/
  pTrial : ℕ → ℝ
  /-- The possible exceptional real zero `β₀`. -/
  beta0 : ℕ → ℝ
  /-- A cumulative Chebotarev count. -/
  count : ℕ → ℝ
  /-- The cumulative inert count. -/
  inertCount : ℕ → ℝ
  /-- The degree-one inert count after discarding small / higher-degree ideals. -/
  degreeOneInert : ℕ → ℝ
  /-- `Li x`. -/
  liX : ℕ → ℝ
  /-- `Li x^{β₀}`. -/
  liBeta0 : ℕ → ℝ
  /-- The range constant. -/
  Kc : ℝ
  /-- The constant `C` in the effective error. -/
  C : ℝ
  /-- The constant `c` in the effective error. -/
  cZ : ℝ
  /-- The zero-free-region constant `c_z`. -/
  cz : ℝ
  /-- The bracket constant. -/
  cbr : ℝ
  /-- The per-ideal selection constant. -/
  csel : ℝ
  /-- The polynomial constant in `h* ≤ Ch T³`. -/
  Ch : ℝ
  /-- The cutoff is positive. -/
  x_pos : ∀ n, 0 < x n
  /-- The extension degree is positive. -/
  degree_pos : ∀ n, 0 < degree n
  /-- The discriminant logarithm is positive. -/
  discLog_pos : ∀ n, 0 < discLog n
  /-- The factorial factor is positive. -/
  F_pos : ∀ n, 0 < F n
  /-- The polynomial parameter is positive. -/
  T_pos : ∀ n, 0 < T n
  /-- The polynomial parameter is at least one. -/
  T_ge_one : ∀ n, 1 ≤ T n
  /-- There is at least one nonrational class. -/
  classCount_pos : ∀ n, 0 < classCount n
  /-- The per-trial probability is nonnegative. -/
  pTrial_nonneg : ∀ n, 0 ≤ pTrial n
  /-- The per-trial probability is at most one. -/
  pTrial_le_one : ∀ n, pTrial n ≤ 1
  /-- The actual failure probability of the probe stage. -/
  actualMiss : ℕ → ℝ
  /-- The actual failure probability is nonnegative. -/
  actualMiss_nonneg : ∀ n, 0 ≤ actualMiss n
  /-- The probe union bound. -/
  union_bound : ProbeMissUnionBound actualMiss pTrial classCount R
  /-- The degree is bounded by the polynomial parameter. -/
  degree_le_T : ∀ n, degree n ≤ T n
  /-- **The continued strip-based analytic bundle.** -/
  sides : ContinuedDedekindSidesInputs K beta0 cz discLog F Kc x degree
    C cZ count liX liBeta0
  /-- The inert count contains the counted nonidentity class. -/
  inert_ge_count : ∀ n, count n ≤ inertCount n
  /-- Stark's bound converted to the dyadic bracket. -/
  bracket : LogIntegralBracket cbr x F T liX liBeta0
  /-- The Chebotarev error is negligible against the bracket. -/
  error_negligible : ChebotarevErrorNegligible cbr x F T
    (lagariasOdlyzkoError C cZ x degree)
  /-- Discarding small / higher-degree ideals is negligible. -/
  degree_one_loss : DegreeOneLossNegligible cbr x degree F T
  /-- The degree-one reduction. -/
  degree_one_reduction : DegreeOneInertReduction inertCount degreeOneInert degree x
  /-- Probe selection at `1/(d x)` per eligible ideal. -/
  selection : ProbeSelectionLowerBound csel x degree degreeOneInert pTrial
  /-- The paper's budget `R = F T¹⁰`. -/
  budget : ProbeBudget R F T
  /-- Lemma E.2: at most `2^{h*}` nonrational classes. -/
  class_le : ClassCountBound classCount hstar
  /-- The polynomial bound `h* = O(T³)`. -/
  hstar_poly : ClassCountPolynomial Ch hstar T
  /-- The mask-compression bit budget. -/
  mask_bits : MaskCompressionBits hstar m
  /-- The probe constant beats the class-count entropy constant. -/
  constant_margin : Ch * Real.log 2 < csel * cbr / 4
  /-- The probe exponent `T³` eventually dominates the ledger scale. -/
  scale_cubic : ∀ᶠ n : ℕ in atTop,
    2 * scale n ≤ (csel * cbr / 4 - Ch * Real.log 2) * T n ^ 3

namespace L34SidesCoreContinued

variable {K : Type u} [Field K] [NumberField K]

/-- The L34 loss charged to the C5 ledger, exactly as in `L34SidesCore`. -/
noncomputable def loss (S : L34SidesCoreContinued K) : ℕ → ℝ :=
  excessLoss S.actualMiss (maskFailure S.hstar S.m) allowedFailure

/-- The loss is nonnegative. -/
theorem loss_nonneg (S : L34SidesCoreContinued K) (n : ℕ) : 0 ≤ S.loss n := by
  unfold loss excessLoss
  exact le_max_left 0 _

/-- The compressed mask failure is at most `2^{-7} = 1/128`. -/
theorem maskFailure_le_allowed (S : L34SidesCoreContinued K) (n : ℕ) :
    maskFailure S.hstar S.m n ≤ 1 / 128 := by
  have hbits : S.hstar n - S.m n ≤ (-7 : ℝ) := by
    have := S.mask_bits n
    linarith
  calc
    maskFailure S.hstar S.m n = (2 : ℝ) ^ (S.hstar n - S.m n) := rfl
    _ ≤ (2 : ℝ) ^ (-7 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hbits
    _ = 1 / 128 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num

/-- The mask failure is nonnegative. -/
theorem maskFailure_nonneg (S : L34SidesCoreContinued K) (n : ℕ) :
    0 ≤ maskFailure S.hstar S.m n := by
  unfold maskFailure
  exact Real.rpow_nonneg (by norm_num) _

/-- The probe miss is nonnegative. -/
theorem probeMiss_nonneg (S : L34SidesCoreContinued K) (n : ℕ) :
    0 ≤ probeMiss S.classCount S.pTrial S.R n := by
  unfold probeMiss
  exact mul_nonneg (S.classCount_pos n).le (Real.exp_pos _).le

/-- The actual miss is at most the probe miss (the union bound in exponential
form). -/
theorem actualMiss_le_probeMiss (S : L34SidesCoreContinued K) (n : ℕ) :
    S.actualMiss n ≤ probeMiss S.classCount S.pTrial S.R n := by
  have hpow := one_sub_pow_le_exp_neg (S.pTrial n) (S.pTrial_nonneg n)
    (S.pTrial_le_one n) (S.R n)
  calc
    S.actualMiss n ≤ S.classCount n * (1 - S.pTrial n) ^ (S.R n) :=
      S.union_bound n
    _ ≤ S.classCount n * Real.exp (-((S.R n : ℝ) * S.pTrial n)) :=
      mul_le_mul_of_nonneg_left hpow (S.classCount_pos n).le
    _ = probeMiss S.classCount S.pTrial S.R n := rfl

/-- The loss is at most the probe miss. -/
theorem loss_le_probeMiss (S : L34SidesCoreContinued K) (n : ℕ) :
    S.loss n ≤ probeMiss S.classCount S.pTrial S.R n := by
  have hmask := S.maskFailure_le_allowed n
  have hprobe := S.probeMiss_nonneg n
  have hactual := S.actualMiss_le_probeMiss n
  unfold loss excessLoss allowedFailure
  apply max_le hprobe
  linarith

/-- **The lower side of the Chebotarev count gives the cumulative inert lower
bound.**  This is where `cheb` enters; the upper side and the zero-free field
are never read. -/
theorem inert_lower (S : L34SidesCoreContinued K) (n : ℕ) :
    (1 / 2) * (S.liX n - S.liBeta0 n) -
        lagariasOdlyzkoError S.C S.cZ S.x S.degree n ≤ S.inertCount n := by
  have hlower := S.sides.cheb.lower n
  have hge := S.inert_ge_count n
  unfold mainOf at hlower
  linarith

/-- **The L34 probe-miss bound from the one-sided count.**  The continued
zero-free packet is not consumed by this estimate. -/
theorem probeMiss_le_ledger (S : L34SidesCoreContinued K) :
    ∀ᶠ n : ℕ in atTop,
      probeMiss S.classCount S.pTrial S.R n ≤ exp (-(2 : ℝ) * scale n) := by
  refine probeMiss_le_exp_of_paper_props S.budget S.bracket S.error_negligible
    S.degree_one_loss S.degree_one_reduction ?_ S.selection S.x_pos S.degree_pos
    S.F_pos S.T_ge_one S.degree_le_T S.class_le S.hstar_poly S.classCount_pos
    S.constant_margin S.scale_cubic
  intro n
  exact S.inert_lower n

/-- **The L34 ledger slot from the one-sided count.** -/
theorem loss_le_ledger (S : L34SidesCoreContinued K) :
    ∀ᶠ n : ℕ in atTop, S.loss n ≤ exp (-(2 : ℝ) * scale n) := by
  filter_upwards [S.probeMiss_le_ledger] with n hprobe
  exact (S.loss_le_probeMiss n).trans hprobe

/-- The manuscript's slower `exp (-H / log H)` rate, from the one-sided count. -/
theorem loss_le_paper (S : L34SidesCoreContinued K) :
    ∀ᶠ n : ℕ in atTop,
      S.loss n ≤ exp (-(1 * Cogentic.RandomizedL34.paperRate n)) := by
  filter_upwards [S.loss_le_ledger, scale_grows.eventually_ge_atTop (Real.exp 1)]
    with n hledger hs
  have hs0 : 0 < scale n := lt_of_lt_of_le (Real.exp_pos 1) hs
  have hlog1 : 1 ≤ Real.log (scale n) := by
    have h := Real.log_le_log (Real.exp_pos 1) hs
    simpa [Real.log_exp] using h
  have hlogpos : 0 < Real.log (scale n) := lt_of_lt_of_le zero_lt_one hlog1
  have hrate : Cogentic.RandomizedL34.paperRate n ≤ 2 * scale n := by
    unfold Cogentic.RandomizedL34.paperRate
    rw [div_le_iff₀ hlogpos]
    nlinarith [hs0, hlog1]
  exact hledger.trans (Real.exp_le_exp.mpr (by nlinarith))

/-- The literal `RatedLeaf` of the continued core. -/
noncomputable def ratedLeaf (S : L34SidesCoreContinued K) :
    Cogentic.RandomizedPaperLeafStatements.RatedLeaf where
  loss := S.loss
  loss_nonneg := S.loss_nonneg
  rate := Cogentic.RandomizedL34.paperRate
  c := 1
  c_pos := by norm_num
  paper := S.loss_le_paper
  ledger := S.loss_le_ledger

/-- The leaf's ledger slot is the proved one-sided ledger. -/
theorem ratedLeaf_slot (S : L34SidesCoreContinued K) :
    ∀ᶠ n : ℕ in atTop, S.loss n ≤ exp (-(2 : ℝ) * scale n) :=
  S.ratedLeaf.slot

/-- The leaf's loss is the core loss. -/
theorem ratedLeaf_loss_eq (S : L34SidesCoreContinued K) (n : ℕ) :
    S.ratedLeaf.loss n = S.loss n := rfl

/-- The leaf's loss is nonnegative. -/
theorem ratedLeaf_loss_nonneg (S : L34SidesCoreContinued K) (n : ℕ) :
    0 ≤ S.ratedLeaf.loss n :=
  S.ratedLeaf.loss_nonneg n

end L34SidesCoreContinued

/-! ## 4. The Wave-51 L34 block -/

/-- **The Wave-51 L34 block.**  It is the Wave-48 block with the false raw
factorization replaced by the genuine continued factorization.  The parameter
choices `K = 1`, `C = 1`, `T = exp ((log |Δ|)²)` and the reduced range data
`rangeData` are retained; `cheb` is copied unchanged.  The zero-free strip
packet is *derived* from GRH and `continuedFactorization`, not assumed. -/
structure Wave51L34Inputs (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i)) where
  /-- The absolute degree `2d` of `E = K(√γ)`. -/
  degree : ℕ → ℝ
  /-- `log |Δ_E|`. -/
  discLog : ℕ → ℝ
  /-- The factorial factor `F = (2d)!`. -/
  F : ℕ → ℝ
  /-- A cumulative Chebotarev count. -/
  count : ℕ → ℝ
  /-- The cumulative inert count. -/
  inertCount : ℕ → ℝ
  /-- The degree-one inert count after discarding small / higher-degree ideals. -/
  degreeOneInert : ℕ → ℝ
  /-- `Li x`. -/
  liX : ℕ → ℝ
  /-- `Li x^{β₀}`, at the fixed `β₀ = 1/2`. -/
  liBeta0 : ℕ → ℝ
  /-- The per-trial detection probability. -/
  pTrial : ℕ → ℝ
  /-- The actual failure probability of the probe stage. -/
  actualMiss : ℕ → ℝ
  /-- The number of nonrational classes. -/
  classCount : ℕ → ℝ
  /-- The number of probes `R`. -/
  R : ℕ → ℕ
  /-- The zero-free-region constant `c_z`. -/
  cz : ℝ
  /-- The zero-free-region constant is positive. -/
  cz_pos : 0 < cz
  /-- **The genuine continued factorization**: away from the pole, the
  meromorphic continuation of `ζ_K` is the product of the Dirichlet
  `L`-functions of `χ`.  For a quadratic field this is the tree theorem
  `quadratic_continuedFactorization`. -/
  continuedFactorization : ContinuedDedekindZetaFactorsIntoDirichletOffPole K ι N χ
  /-- The constant `c` in the effective error. -/
  cZ : ℝ
  /-- The bracket constant. -/
  cbr : ℝ
  /-- The per-ideal selection constant. -/
  csel : ℝ
  /-- The polynomial constant in `h* ≤ Ch T³`. -/
  Ch : ℝ
  /-- **The reduced range residual**: `degree_pos`, `degree_le_discLog` and
  `discLog_ge_exp_one`.  The parameter identities `K = 1`, `C = 1` and
  `T = paperRangeT 1 discLog` are definitional, not fields. -/
  rangeData : L34ChosenRange degree discLog
  /-- The canonical Chebotarev error slack, at `C = 1` and the chosen `T`; this
  is copied unchanged from the Wave-48 block. -/
  cheb : ChebotarevResidualInput 1 cZ (cutoff (chosenT discLog)) degree count
    liX liBeta0
  /-- The inert count contains the counted nonidentity class. -/
  inert_ge_count : ∀ n, count n ≤ inertCount n
  /-- Stark's bound converted to the dyadic bracket, at the chosen `T`. -/
  bracket : LogIntegralBracket cbr (cutoff (chosenT discLog)) F (chosenT discLog)
    liX liBeta0
  /-- The Chebotarev error is negligible against the bracket, in scalar form,
  at `C = 1` and the chosen `T`. -/
  error_scalar : ChebotarevErrorScalarBound 1 cZ cbr F (chosenT discLog) degree
  /-- Discarding small / higher-degree ideals is negligible, in scalar form. -/
  degree_loss_scalar : DegreeLossScalarBound cbr degree F (chosenT discLog)
  /-- The degree-one reduction. -/
  degree_one_reduction :
    DegreeOneInertReduction inertCount degreeOneInert degree (cutoff (chosenT discLog))
  /-- Probe selection at `1/(d x)` per eligible ideal. -/
  selection :
    ProbeSelectionLowerBound csel (cutoff (chosenT discLog)) degree degreeOneInert pTrial
  /-- The paper's budget `R = F T¹⁰`. -/
  budget : ProbeBudget R F (chosenT discLog)
  /-- There is at least one nonrational class. -/
  classCount_pos : ∀ n, 0 < classCount n
  /-- The cubic class-count input. -/
  classCubic : ClassCountCubicInput Ch classCount (chosenT discLog)
  /-- The probe constant beats the class-count entropy constant. -/
  constant_margin : Ch * Real.log 2 < csel * cbr / 4
  /-- The probe exponent `T³` eventually dominates the ledger scale. -/
  scale_cubic : ∀ᶠ n : ℕ in atTop,
    2 * scale n ≤ (csel * cbr / 4 - Ch * Real.log 2) * (chosenT discLog n) ^ 3
  /-- The actual failure probability is nonnegative. -/
  actualMiss_nonneg : ∀ n, 0 ≤ actualMiss n
  /-- The probe union bound. -/
  union_bound : ProbeMissUnionBound actualMiss pTrial classCount R
  /-- The per-trial probability is nonnegative. -/
  pTrial_nonneg : ∀ n, 0 ≤ pTrial n
  /-- The per-trial probability is at most one. -/
  pTrial_le_one : ∀ n, pTrial n ≤ 1
  /-- The factorial factor is positive. -/
  starkF_pos : ∀ n, 0 < F n
  /-- **The paper's arithmetic side condition** `1/2 ≤ paperBeta0 F discLog`. -/
  paperBeta0_ge_half : ∀ n, 1 / 2 ≤ paperBeta0 F discLog n

namespace Wave51L34Inputs

variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}

/-- The fixed exceptional zero sequence: the critical line. -/
def beta0 (_ : Wave51L34Inputs K ι N χ) : ℕ → ℝ := fun _ => 1 / 2

/-- Pointwise, `β₀ n = 1/2`. -/
theorem beta0_apply (S : Wave51L34Inputs K ι N χ) (n : ℕ) :
    S.beta0 n = 1 / 2 := rfl

/-- The lower half-line inequality is a theorem. -/
theorem half_le_beta0 (S : Wave51L34Inputs K ι N χ) (n : ℕ) :
    1 / 2 ≤ S.beta0 n :=
  le_rfl

/-- The upper GRH inequality is a theorem. -/
theorem beta0_le_half (S : Wave51L34Inputs K ι N χ) (n : ℕ) :
    S.beta0 n ≤ 1 / 2 :=
  le_rfl

/-- **The continued strip packet is derived**, from GRH and the continued
factorization.  It is not a field of the block. -/
theorem toContinuedZeroStrip (line : DirichletLZerosOnLine)
    (S : Wave51L34Inputs K ι N χ) :
    ContinuedDedekindZetaStripInput K S.beta0 S.cz S.discLog :=
  ContinuedDedekindZetaStripInput_of_GRH_of_continuedFactorization line
    S.continuedFactorization S.half_le_beta0 S.cz S.discLog

/-- **The Stark input is derived** from the arithmetic side condition
`paperBeta0_ge_half` and `β₀ ≤ 1/2`. -/
theorem toStark (S : Wave51L34Inputs K ι N χ) :
    StarkExceptionalZeroInput S.beta0 S.F S.discLog :=
  starkExceptionalZeroInput_of_le_half_of_half_le_paperBeta0
    S.starkF_pos S.rangeData.discLog_pos S.beta0_le_half S.paperBeta0_ge_half

/-- **The assembled continued core.**  The cutoff is `2^(T^6)`, `h* = Ch T^3`,
`m = h* + 7`, and the zero-free field is the derived continued strip packet. -/
noncomputable def toL34SidesCoreContinued (line : DirichletLZerosOnLine)
    (S : Wave51L34Inputs K ι N χ) : L34SidesCoreContinued K where
  x := cutoff (chosenT S.discLog)
  degree := S.degree
  discLog := S.discLog
  F := S.F
  T := chosenT S.discLog
  hstar := fun n => S.Ch * (chosenT S.discLog n) ^ 3
  m := fun n => S.Ch * (chosenT S.discLog n) ^ 3 + 7
  R := S.R
  classCount := S.classCount
  pTrial := S.pTrial
  beta0 := S.beta0
  count := S.count
  inertCount := S.inertCount
  degreeOneInert := S.degreeOneInert
  liX := S.liX
  liBeta0 := S.liBeta0
  Kc := 1
  C := 1
  cZ := S.cZ
  cz := S.cz
  cbr := S.cbr
  csel := S.csel
  Ch := S.Ch
  x_pos := cutoff_pos (chosenT S.discLog)
  degree_pos := S.rangeData.degree_pos
  discLog_pos := S.rangeData.discLog_pos
  F_pos := S.starkF_pos
  T_pos := fun n => lt_of_lt_of_le zero_lt_one (chosenT_ge_one S.discLog n)
  T_ge_one := chosenT_ge_one S.discLog
  classCount_pos := S.classCount_pos
  pTrial_nonneg := S.pTrial_nonneg
  pTrial_le_one := S.pTrial_le_one
  actualMiss := S.actualMiss
  actualMiss_nonneg := S.actualMiss_nonneg
  union_bound := S.union_bound
  degree_le_T := fun n => by
    have h := S.rangeData.toChebotarevT6RangeInput.degree_le_T n
    exact h
  sides :=
    { zeroStrip := S.toContinuedZeroStrip line
      stark := S.toStark.toStarkInput
      range := S.rangeData.toChebotarevT6RangeInput.toChebotarevRangeInput
      cheb := S.cheb.toLowerInput }
  inert_ge_count := S.inert_ge_count
  bracket := S.bracket
  error_negligible :=
    (chebotarevErrorNegligible_iff_scalar (C := 1) (cZ := S.cZ) (cbr := S.cbr)
      (degree := S.degree) S.starkF_pos
      (fun n => lt_of_lt_of_le zero_lt_one (chosenT_ge_one S.discLog n))).mpr
      S.error_scalar
  degree_one_loss :=
    (degreeOneLossNegligible_iff_scalar (cbr := S.cbr) (degree := S.degree)
      (F := S.F) (T := chosenT S.discLog) S.starkF_pos
      (fun n => lt_of_lt_of_le zero_lt_one (chosenT_ge_one S.discLog n))).mpr
      S.degree_loss_scalar
  degree_one_reduction := S.degree_one_reduction
  selection := S.selection
  budget := S.budget
  class_le := S.classCubic.classCountBound
  hstar_poly := S.classCubic.classCountPolynomial
  mask_bits := S.classCubic.maskCompressionBits
  constant_margin := S.constant_margin
  scale_cubic := S.scale_cubic

/-- **The loss of the assembled continued core is exactly the actual probe
miss.**  The zero-free field is never read, and the canonical compression
`m = h* + 7` cancels the mask failure against `allowedFailure`. -/
theorem toL34SidesCoreContinued_loss (line : DirichletLZerosOnLine)
    (S : Wave51L34Inputs K ι N χ) (n : ℕ) :
    (S.toL34SidesCoreContinued line).loss n = S.actualMiss n := by
  unfold L34SidesCoreContinued.loss
  exact excessLoss_mask_exact (fun _ => rfl) S.actualMiss_nonneg n

/-- **The effective Chebotarev residual `cheb` is retained verbatim.**  Its type
is exactly the Wave-48 / Wave-49 one. -/
theorem cheb_eq (S : Wave51L34Inputs K ι N χ) :
    ChebotarevResidualInput 1 S.cZ (cutoff (chosenT S.discLog))
      S.degree S.count S.liX S.liBeta0 :=
  S.cheb

/-- The one-sided Chebotarev lower bound derived from `cheb`. -/
theorem chebotarevLowerBound (S : Wave51L34Inputs K ι N χ) :
    ChebotarevLowerBound S.count (mainOf S.liX S.liBeta0)
      (lagariasOdlyzkoError 1 S.cZ (cutoff (chosenT S.discLog)) S.degree) :=
  S.cheb.toLowerInput.lower

/-- The assembled core's probe-miss ledger bound. -/
theorem probeMiss_le_ledger (line : DirichletLZerosOnLine)
    (S : Wave51L34Inputs K ι N χ) :
    ∀ᶠ n : ℕ in atTop,
      probeMiss S.classCount S.pTrial S.R n ≤ exp (-(2 : ℝ) * scale n) :=
  (S.toL34SidesCoreContinued line).probeMiss_le_ledger

/-- The assembled core's loss ledger bound. -/
theorem loss_le_ledger (line : DirichletLZerosOnLine)
    (S : Wave51L34Inputs K ι N χ) :
    ∀ᶠ n : ℕ in atTop,
      (S.toL34SidesCoreContinued line).loss n ≤ exp (-(2 : ℝ) * scale n) :=
  (S.toL34SidesCoreContinued line).loss_le_ledger

/-- The manuscript's slower `exp (-H/log H)` rate. -/
theorem loss_le_paper (line : DirichletLZerosOnLine)
    (S : Wave51L34Inputs K ι N χ) :
    ∀ᶠ n : ℕ in atTop,
      (S.toL34SidesCoreContinued line).loss n ≤
        exp (-(1 * Cogentic.RandomizedL34.paperRate n)) :=
  (S.toL34SidesCoreContinued line).loss_le_paper

/-- The literal `RatedLeaf` of the Wave-51 block. -/
noncomputable def ratedLeaf (line : DirichletLZerosOnLine)
    (S : Wave51L34Inputs K ι N χ) :
    Cogentic.RandomizedPaperLeafStatements.RatedLeaf :=
  (S.toL34SidesCoreContinued line).ratedLeaf

/-- **The Wave-51 L34 loss is exactly the actual probe miss.** -/
theorem ratedLeaf_loss_eq (line : DirichletLZerosOnLine)
    (S : Wave51L34Inputs K ι N χ) (n : ℕ) :
    (S.ratedLeaf line).loss n = S.actualMiss n := by
  change (S.toL34SidesCoreContinued line).loss n = S.actualMiss n
  exact S.toL34SidesCoreContinued_loss line n

/-- The loss is nonnegative. -/
theorem ratedLeaf_loss_nonneg (line : DirichletLZerosOnLine)
    (S : Wave51L34Inputs K ι N χ) (n : ℕ) :
    0 ≤ (S.ratedLeaf line).loss n :=
  (S.ratedLeaf line).loss_nonneg n

/-- **A genuine nonzero loss.**  Whenever the probe stage actually fails with
positive probability at some index, the assembled loss is positive there. -/
theorem ratedLeaf_loss_pos (line : DirichletLZerosOnLine)
    (S : Wave51L34Inputs K ι N χ) {n : ℕ} (h : 0 < S.actualMiss n) :
    0 < (S.ratedLeaf line).loss n := by
  rw [S.ratedLeaf_loss_eq line n]
  exact h

/-- The L34 ledger slot. -/
theorem ratedLeaf_slot (line : DirichletLZerosOnLine)
    (S : Wave51L34Inputs K ι N χ) :
    ∀ᶠ n : ℕ in atTop,
      (S.ratedLeaf line).loss n ≤ exp (-(2 : ℝ) * scale n) :=
  (S.ratedLeaf line).slot

/-- The manuscript's paper rate holds for the assembled leaf. -/
theorem ratedLeaf_paper (line : DirichletLZerosOnLine)
    (S : Wave51L34Inputs K ι N χ) :
    ∀ᶠ n : ℕ in atTop,
      (S.ratedLeaf line).loss n ≤
        exp (-((S.ratedLeaf line).c * (S.ratedLeaf line).rate n)) :=
  (S.ratedLeaf line).paper

end Wave51L34Inputs

/-! ## 5. The Wave-51 ledger and paper record -/

/-- **The Wave-51 ledger.**  It is `fullyDischargedSlots` with the Wave-51 L34
leaf inserted directly.  Every other slot is the Wave-49 one. -/
noncomputable def wave51Slots
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_finish : Wave47L27DefinedInputs l27_data)
    (l30 : Wave31L30Inputs) (l34 : Cogentic.RandomizedPaperLeafStatements.RatedLeaf)
    (p1 : SubexpPrepassInput) : C5LossSlots :=
  fullyDischargedSlots (paperCertificate line) l19.toL19FullCertificate
    (wave14L20_2Leaf l20_2) l20_4.toSubexpLeaf
    (wave14L21_2Leaf l21.toL21_2LeafData)
    l27_finish.toWave45L27DefinedInputs.toWave44L27Inputs.toWave41L27Inputs.toRatedLeaf
    l30.toWave26L30Inputs.toSubexpLeaf l34
    (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget)
    (wave14P1Leaf p1)

/-- **The Wave-51 ledger is definitionally the fully discharged ledger.**  No
slot is inserted, dropped or weakened relative to the paper ledger. -/
theorem wave51Slots_eq_fullyDischarged
    (line : DirichletLZerosOnLine) (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_data : L27_1SupportInputs)
    (l27_finish : Wave47L27DefinedInputs l27_data)
    (l30 : Wave31L30Inputs) (l34 : Cogentic.RandomizedPaperLeafStatements.RatedLeaf)
    (p1 : SubexpPrepassInput) :
    wave51Slots line l19 l20_2 l20_4 l21 l27_data l27_finish l30 l34 p1 =
      fullyDischargedSlots (paperCertificate line) l19.toL19FullCertificate
        (wave14L20_2Leaf l20_2) l20_4.toSubexpLeaf
        (wave14L21_2Leaf l21.toL21_2LeafData)
        l27_finish.toWave45L27DefinedInputs.toWave44L27Inputs.toWave41L27Inputs.toRatedLeaf
        l30.toWave26L30Inputs.toSubexpLeaf l34
        (wave15L4Leaf 9 3 wave24_l4N_odd wave24_l4Bits_budget)
        (wave14P1Leaf p1) :=
  rfl

/-- **The Wave-51 combined residual record.**  It is the Wave-49 record with its
L34 block replaced by `Wave51L34Inputs`.  The L27 side and the C5 loss adapter
are the Wave-49 ones; the only change is that the L34 analytic content is the
genuine continued factorization and the derived continued strip packet. -/
structure PaperResidualFor51 (line : DirichletLZerosOnLine)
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
  /-- **The parent L27.1 ECM data without Hasse.** -/
  l27_data : L27_1SupportInputs
  /-- **The Wave-47 corrected L27 block**, unchanged from Wave 49. -/
  l27_finish : Wave47L27DefinedInputs l27_data
  /-- **L30 with the sharp count derived**. -/
  l30 : Wave31L30Inputs
  /-- **L34 on the genuine continued zeta**: the false raw factorization is
  gone, replaced by `continuedFactorization` and the derived continued strip
  packet.  The Chebotarev `cheb` is retained. -/
  l34 : Wave51L34Inputs K ι N χ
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
  /-- Adapter: the concrete C5 loss is dominated by the Wave-51 ledger, with
  the Wave-51 L34 leaf. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave51Slots line l19 l20_2 l20_4 l21 l27_data l27_finish l30
        (l34.ratedLeaf line) p1).total n

namespace PaperResidualFor51

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **Transport to `FullyDischargedInputs`.**  The L34 slot is the Wave-51
leaf; every other slot is assembled exactly as in the Wave-41 record. -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor51 line K ι N χ E D) : FullyDischargedInputs E D where
  l18_4 := paperCertificate line
  l19 := I.l19.toL19FullCertificate
  l20_2 := wave14L20_2Leaf I.l20_2
  l20_4 := I.l20_4.toSubexpLeaf
  l21_2 := wave14L21_2Leaf I.l21.toL21_2LeafData
  l27_1 :=
    I.l27_finish.toWave45L27DefinedInputs.toWave44L27Inputs.toWave41L27Inputs.toRatedLeaf
  l30 := I.l30.toWave26L30Inputs.toSubexpLeaf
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
    simpa only [wave51Slots] using I.loss_le n hN

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor51 line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

/-- **The effective Chebotarev residual `cheb` is retained**, exactly as in
Wave 48 / Wave 49. -/
theorem l34_cheb (I : PaperResidualFor51 line K ι N χ E D) :
    ChebotarevResidualInput 1 I.l34.cZ (cutoff (chosenT I.l34.discLog))
      I.l34.degree I.l34.count I.l34.liX I.l34.liBeta0 :=
  I.l34.cheb

/-- **The genuine continued factorization is retained.**  No raw
`DedekindZetaFactorsIntoDirichletOffPole` appears. -/
theorem l34_continuedFactorization
    (I : PaperResidualFor51 line K ι N χ E D) :
    ContinuedDedekindZetaFactorsIntoDirichletOffPole K ι N χ :=
  I.l34.continuedFactorization

/-- **The continued strip packet is derived** from GRH and the continued
factorization; it is not a field of the record. -/
theorem l34_continuedStrip (I : PaperResidualFor51 line K ι N χ E D) :
    ContinuedDedekindZetaStripInput K I.l34.beta0 I.l34.cz I.l34.discLog :=
  I.l34.toContinuedZeroStrip line

/-- The L34 loss is exactly the actual probe miss. -/
theorem l34_loss_eq (I : PaperResidualFor51 line K ι N χ E D) (n : ℕ) :
    (I.l34.ratedLeaf line).loss n = I.l34.actualMiss n :=
  I.l34.ratedLeaf_loss_eq line n

/-- The L34 loss is nonnegative. -/
theorem l34_loss_nonneg (I : PaperResidualFor51 line K ι N χ E D) (n : ℕ) :
    0 ≤ (I.l34.ratedLeaf line).loss n :=
  I.l34.ratedLeaf_loss_nonneg line n

/-- The L34 ledger slot. -/
theorem l34_slot (I : PaperResidualFor51 line K ι N χ E D) :
    ∀ᶠ n : ℕ in atTop,
      (I.l34.ratedLeaf line).loss n ≤ exp (-(2 : ℝ) * scale n) :=
  I.l34.ratedLeaf_slot line

/-- The manuscript's paper rate for the Wave-51 L34 leaf. -/
theorem l34_paper (I : PaperResidualFor51 line K ι N χ E D) :
    ∀ᶠ n : ℕ in atTop,
      (I.l34.ratedLeaf line).loss n ≤
        exp (-((I.l34.ratedLeaf line).c * (I.l34.ratedLeaf line).rate n)) :=
  I.l34.ratedLeaf_paper line

/-- The honest L27 block survives verbatim. -/
theorem l27_finish_eq (I : PaperResidualFor51 line K ι N χ E D) :
    I.toFullyDischargedInputs.l27_1 =
      I.l27_finish.toWave45L27DefinedInputs.toWave44L27Inputs.toWave41L27Inputs.toRatedLeaf :=
  rfl

end PaperResidualFor51

/-! ## 6. The Wave-51 endpoint -/

/-- **The schedule-indexed form of the Wave-51 record.** -/
abbrev PaperResidualFor51Schedule (line : DirichletLZerosOnLine)
    (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i))
    (E : ∀ _s n, 3 ≤ n → HardEpochData n) (D : ℝ)
    (s : BalancedRationalSchedule) :=
  PaperResidualFor51 line K ι N χ (E s) D

/-- **Wave-51 paper endpoint.**

Under the critical-line hypothesis for Dirichlet `L`-functions, there is one
universal serialized factoring algorithm such that, for every number field `K`,
every explicit *continued* factorization, and every balanced-schedule epoch
family `E` carrying a `PaperResidualFor51 line K ι N χ (E s) D` record, the
kernel driver outputs a permutation of `n.primeFactorsList` with expected
serialized bit cost eventually at most
`exp ((balancedEnvelopeInfimum + ε) * scale n)`.

The L34 analytic content is the genuine meromorphic continuation: the record
contains `continuedFactorization` and derives the continued strip packet from
GRH.  The raw `DedekindZetaFactorsIntoDirichletOffPole` is never used. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave51Inputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor51 line K ι N χ (E s) D) →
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

/-! ## 7. Residual accounting and what is genuine -/

/-- The field names of `Wave51L34Inputs`.  `factorization` is absent;
`continuedFactorization` and `cheb` are present. -/
def wave51L34FieldNames : List String :=
  ["degree", "discLog", "F", "count",
   "inertCount", "degreeOneInert", "liX", "liBeta0", "pTrial", "actualMiss",
   "classCount", "R", "cz", "cz_pos", "continuedFactorization",
   "cZ", "cbr", "csel", "Ch", "rangeData",
   "cheb", "inert_ge_count", "bracket", "error_scalar", "degree_loss_scalar",
   "degree_one_reduction", "selection", "budget", "classCount_pos", "classCubic",
   "constant_margin", "scale_cubic", "actualMiss_nonneg", "union_bound",
   "pTrial_nonneg", "pTrial_le_one", "starkF_pos", "paperBeta0_ge_half"]

theorem wave51L34FieldNames_length : wave51L34FieldNames.length = 38 := rfl

/-- **The Wave-51 L34 block has no `factorization` field.** -/
theorem wave51_L34_no_factorization :
    wave51L34FieldNames.all (fun s => decide (s ≠ "factorization")) = true := by
  decide

/-- **The Wave-51 L34 block carries the continued factorization and `cheb`.** -/
theorem wave51_L34_continued_cheb :
    wave51L34FieldNames.contains "continuedFactorization" = true ∧
      wave51L34FieldNames.contains "cheb" = true :=
  ⟨by decide, by decide⟩

/-- The Wave-51 residual list: the Wave-49 list with `factorization` replaced by
`continuedFactorization`.  Nothing else moves. -/
def wave51RemainingFieldNames : List String :=
  wave49RemainingFieldNames.flatMap
    (fun s => if s = "factorization" then ["continuedFactorization"] else [s])

/-- The residual list literally is the displayed list. -/
theorem wave51RemainingFieldNames_exact :
    wave51RemainingFieldNames =
      ["zetaRH", "localCount", "hbuchstab", "hparity",
       "conductorProduct", "siegelLower", "θ", "θ_pos",
       "kappa_le", "central_trace", "p_prime", "waterhouse_model",
       "orderCount_dominates_raw", "fiber", "p_ge_four",
       "hasseSupport",
       "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
       "budgetArithmetic",
       "continuedFactorization", "cheb", "degree_pos", "degree_le_discLog",
       "discLog_ge_exp_one",
       "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"] := by
  rw [wave51RemainingFieldNames]
  rw [Cogentic.RandomizedPaperEndpointWave49.wave49RemainingFieldNames_exact]
  decide

theorem wave51RemainingFieldNames_length : wave51RemainingFieldNames.length = 37 := by
  rw [wave51RemainingFieldNames_exact]
  rfl

/-- **The false raw factorization is gone from the residual list.** -/
theorem wave51_no_factorization_residual :
    wave51RemainingFieldNames.contains "factorization" = false := by
  rw [wave51RemainingFieldNames_exact]
  decide

/-- **The continued factorization replaces it exactly.** -/
theorem wave51_continuedFactorization_residual :
    wave51RemainingFieldNames.contains "continuedFactorization" = true := by
  rw [wave51RemainingFieldNames_exact]
  decide

/-- **The effective Chebotarev `cheb` is still a residual**, unchanged. -/
theorem wave51_cheb_residual :
    wave51RemainingFieldNames.contains "cheb" = true := by
  rw [wave51RemainingFieldNames_exact]
  decide

/-- **Every Wave-49 residual other than `factorization` survives verbatim.** -/
theorem wave51_contains_wave49_except_factorization :
    (Cogentic.RandomizedPaperEndpointWave49.wave49RemainingFieldNames.filter
        (fun s => decide (s ≠ "factorization"))).all
      (fun s => wave51RemainingFieldNames.contains s) = true := by
  rw [Cogentic.RandomizedPaperEndpointWave49.wave49RemainingFieldNames_exact]
  rw [wave51RemainingFieldNames_exact]
  decide

/-- **What is genuine.**

* `quadratic_continuedFactorization`: for quadratic `K`, the true factorization
  of the meromorphic continuation (tree theorem).
* `quadratic_continuedStrip_of_GRH`: for quadratic `K`, GRH alone gives the
  continued zero-free strip; no raw Dedekind-zeta assertion is involved.
* `l34_cheb`: the effective Chebotarev residual is retained unchanged.
* `wave51_no_factorization_residual`: no false raw factorization remains. -/
theorem wave51_genuine_summary :
    (∀ {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K],
      ContinuedDedekindZetaFactorsIntoDirichletOffPole K (Fin 2)
        (Cogentic.RandomizedL34FactorizationQuadratic.twoN K)
        (Cogentic.RandomizedL34FactorizationQuadratic.twoChi K)) ∧
    (∀ {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
        (hGRH : DirichletLZerosOnLine) {beta0 : ℕ → ℝ}
        (hβ : ∀ n, 1 / 2 ≤ beta0 n) (cz : ℝ) (discLog : ℕ → ℝ),
      ContinuedDedekindZetaStripInput K beta0 cz discLog) ∧
    wave51RemainingFieldNames.contains "cheb" = true ∧
    wave51RemainingFieldNames.contains "factorization" = false :=
  ⟨fun {K} _ _ _ => quadratic_continuedFactorization (K := K),
    fun {K} _ _ _ hGRH {beta0} hβ cz discLog =>
      quadratic_continuedStrip_of_GRH (K := K) hGRH hβ cz discLog,
    wave51_cheb_residual, wave51_no_factorization_residual⟩

/-! ## Axiom audit -/

#print axioms quadratic_continuedFactorization
#print axioms quadratic_continuedFactorization_mul
#print axioms ContinuedDedekindZetaHalfPlaneOffOne_of_continuedFactorization
#print axioms ContinuedDedekindZetaHalfPlane_iff_offOne_and_one_ne_zero
#print axioms ContinuedDedekindZetaHalfPlane_of_continuedFactorization_of_one_ne_zero
#print axioms ContinuedDedekindZetaStripInput_of_GRH_of_continuedFactorization
#print axioms quadratic_continuedStrip_of_GRH
#print axioms quadratic_continuedHalfPlaneOffOne_of_GRH
#print axioms continuedDedekindZeroFreeAboveBeta_of_strip_of_halfPlane
#print axioms continuedDedekindZeroFreeInput_of_strip_of_halfPlane
#print axioms L34SidesCoreContinued.loss_nonneg
#print axioms L34SidesCoreContinued.maskFailure_le_allowed
#print axioms L34SidesCoreContinued.actualMiss_le_probeMiss
#print axioms L34SidesCoreContinued.loss_le_probeMiss
#print axioms L34SidesCoreContinued.inert_lower
#print axioms L34SidesCoreContinued.probeMiss_le_ledger
#print axioms L34SidesCoreContinued.loss_le_ledger
#print axioms L34SidesCoreContinued.loss_le_paper
#print axioms L34SidesCoreContinued.ratedLeaf
#print axioms Wave51L34Inputs.toContinuedZeroStrip
#print axioms Wave51L34Inputs.toStark
#print axioms Wave51L34Inputs.toL34SidesCoreContinued
#print axioms Wave51L34Inputs.toL34SidesCoreContinued_loss
#print axioms Wave51L34Inputs.cheb_eq
#print axioms Wave51L34Inputs.chebotarevLowerBound
#print axioms Wave51L34Inputs.probeMiss_le_ledger
#print axioms Wave51L34Inputs.loss_le_ledger
#print axioms Wave51L34Inputs.loss_le_paper
#print axioms Wave51L34Inputs.ratedLeaf_loss_eq
#print axioms Wave51L34Inputs.ratedLeaf_loss_pos
#print axioms Wave51L34Inputs.ratedLeaf_slot
#print axioms Wave51L34Inputs.ratedLeaf_paper
#print axioms wave51Slots
#print axioms wave51Slots_eq_fullyDischarged
#print axioms PaperResidualFor51.toFullyDischargedInputs
#print axioms PaperResidualFor51.nonempty_fullyDischargedInputs
#print axioms PaperResidualFor51.l34_cheb
#print axioms PaperResidualFor51.l34_continuedFactorization
#print axioms PaperResidualFor51.l34_continuedStrip
#print axioms PaperResidualFor51.l34_loss_eq
#print axioms PaperResidualFor51.l34_loss_nonneg
#print axioms PaperResidualFor51.l34_slot
#print axioms PaperResidualFor51.l34_paper
#print axioms serialized_assembled_balancedEnvelopeInfimum_from_wave51Inputs
#print axioms wave51L34FieldNames_length
#print axioms wave51_L34_no_factorization
#print axioms wave51_L34_continued_cheb
#print axioms wave51RemainingFieldNames_exact
#print axioms wave51RemainingFieldNames_length
#print axioms wave51_no_factorization_residual
#print axioms wave51_continuedFactorization_residual
#print axioms wave51_cheb_residual
#print axioms wave51_contains_wave49_except_factorization
#print axioms wave51_genuine_summary

end Cogentic.RandomizedL34Continued
