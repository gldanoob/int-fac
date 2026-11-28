import Cogentic.RandomizedPaperEndpointWave39
import Cogentic.RandomizedL34EffectiveChebotarev
import Cogentic.RandomizedL34EffectiveInhabitant

/-!
# L34: what the Wave-39 `cheb` field actually contains

The Wave-39 L34 block `Wave39L34Inputs` carries

```
count liX liBeta0 : ℕ → ℝ
cheb : ChebotarevResidualInput C cZ (cutoff T) degree count liX liBeta0
```

with `count`, `liX` and `liBeta0` **free fields**.  `cheb` is therefore *not* the
effective Chebotarev theorem about a count that is tied to arithmetic data: it is
the residual inequality

`|count n - mainOf liX liBeta0 n| ≤ lagariasOdlyzkoError C cZ (cutoff T) degree n`

over an arbitrary cumulative-count sequence.

## What is proved here

1. **Canonical satisfiability.**  For *any* `liX`, `liBeta0`, `degree`, the
   canonical choice `count := mainOf liX liBeta0` satisfies `cheb`
   (`chebotarevResidualInput_mainOf`).  The residual is `0`, while the error
   envelope itself is still strictly positive
   (`canonicalCheb_error_pos`) — the error is not set to zero.

2. **The exact content at the canonical count.**  The residual field is then
   *exactly* the two positivity constants of the envelope
   (`chebotarevResidualInput_canonical_iff`).  Consequently the standard
   effective statement at the canonical count is *exactly* positivity plus the
   range condition (`effectiveChebotarevStatement_canonical_iff`), and at the
   paper cutoff the range condition is the one supplied by the Wave-39
   `rangeArithmetic` once `1 ≤ degree` (`effectiveChebotarevStatement_cutoff_iff`).

3. **The Wave-39 variants.**

   * `Wave39L34CanonicalInputs` is the Wave-39 block with `count` removed and
     `cheb` removed; `count` is defined as `mainOf liX liBeta0`, `cheb` is a
     theorem derived from `rangeArithmetic` (`C > 0` from `C_ge_one`) and the
     single new field `cZ_pos`, and `toWave39L34Inputs` reconstructs the
     Wave-39 block.  `effectiveStatement` derives the standard effective
     statement from `rangeArithmetic` and `1 ≤ degree`.
   * `Wave39L34EffectiveInputs` is the same variant with `cheb` replaced by the
     standard effective statement `effective` at the canonical count; `cheb` is
     then `effective.toResidualInput`.  This is the exact reduction: the
     effective statement is the only Chebotarev hypothesis, and at the canonical
     count all of its counting content is automatic.

4. **What genuinely remains.**  If the count is fixed to the actual arithmetic
   cumulative count, the effective Chebotarev estimate *on that count* is not
   proved here.  In the free-count Wave-39 block nothing forces such a count, so
   the residual is discharged by the canonical choice; the file records this
   limitation explicitly.  The error budgets are independent of `cheb`:
   `canonicalCheb_not_imply_errorBudget` and
   `canonicalCheb_not_imply_degreeBudget` exhibit canonical residual instances
   for which `ChebotarevErrorLogBudget` / `DegreeLossLogBudget` fail, so the
   `error_scalar` / `degree_loss_scalar` fields (and their log budgets) remain
   genuine separate inputs.

The actual probe miss is never altered: both variants transport to
`Wave39L34Inputs`, whose `ratedLeaf` loss is exactly `actualMiss`
(`ratedLeaf_loss_eq`), and it is positive whenever `actualMiss` is
(`ratedLeaf_loss_pos`).

No `sorry`, `admit`, `axiom`, or `native_decide` is used.
-/

namespace Cogentic.RandomizedL34ChebReduction

open Filter Real
open Cogentic.RandomizedL34
open Cogentic.RandomizedL34Analytic
open Cogentic.RandomizedL34ChebotarevSides
open Cogentic.RandomizedL34Sides
open Cogentic.RandomizedL34EffectiveChebotarev
open Cogentic.RandomizedL34Range
open Cogentic.RandomizedL34RangeArithmetic
open Cogentic.RandomizedL34ZeroFreeArithmetic
open Cogentic.RandomizedL34DedekindGRH
open Cogentic.RandomizedOneThirdAsymptotic
open Cogentic.RandomizedPaperEndpointWave38
open Cogentic.RandomizedPaperEndpointWave39

universe u v

noncomputable section

/-! ## 1. The canonical count and the residual field -/

/-- **`cheb` is satisfiable at the canonical count.**  For any main-term data
`liX`, `liBeta0`, any degree sequence and any nonnegative cutoff, the choice
`count := mainOf liX liBeta0` makes the residual `0 ≤ error`.  Only the two
positive constants of the envelope are needed. -/
theorem chebotarevResidualInput_mainOf {C cZ : ℝ} {x degree liX liBeta0 : ℕ → ℝ}
    (hC : 0 < C) (hcZ : 0 < cZ) (hx : ∀ n, 0 ≤ x n) :
    ChebotarevResidualInput C cZ x degree (mainOf liX liBeta0) liX liBeta0 where
  C_pos := hC
  cZ_pos := hcZ
  residual := by
    intro n
    have hzero : mainOf liX liBeta0 n - mainOf liX liBeta0 n = 0 := sub_self _
    rw [hzero, abs_zero]
    exact lagariasOdlyzkoError_nonneg hC.le hx n

/-- **The exact content of `cheb` at the canonical count.**  The residual field
is precisely the two positivity constants; it carries no counting content at
all. -/
theorem chebotarevResidualInput_canonical_iff {C cZ : ℝ}
    {x degree liX liBeta0 : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) :
    ChebotarevResidualInput C cZ x degree (mainOf liX liBeta0) liX liBeta0 ↔
      0 < C ∧ 0 < cZ := by
  constructor
  · intro H
    exact ⟨H.C_pos, H.cZ_pos⟩
  · rintro ⟨hC, hcZ⟩
    exact chebotarevResidualInput_mainOf hC hcZ hx

/-- The canonical residual at the paper cutoff `x = 2^{T⁶}`. -/
theorem chebotarevResidualInput_cutoff_mainOf {C cZ : ℝ} {T degree liX liBeta0 : ℕ → ℝ}
    (hC : 0 < C) (hcZ : 0 < cZ) :
    ChebotarevResidualInput C cZ (cutoff T) degree (mainOf liX liBeta0) liX liBeta0 :=
  chebotarevResidualInput_mainOf hC hcZ (fun n => (cutoff_pos T n).le)

/-- **The canonical residual does not set the error to zero.**  The residual is
`0` only because the count equals the main term; the Lagarias–Odlyzko envelope
remains strictly positive. -/
theorem canonicalCheb_error_pos {C cZ : ℝ} {T degree : ℕ → ℝ}
    (hC : 0 < C) (n : ℕ) :
    0 < lagariasOdlyzkoError C cZ (cutoff T) degree n :=
  lagariasOdlyzkoError_pos hC (fun m => cutoff_pos T m) n

/-! ## 2. The standard effective statement at the canonical count -/

/-- **The exact content of the effective statement at the canonical count.**
It is positivity of the range constant, the range condition, and positivity of
the two error constants.  The Chebotarev counting estimate is automatic once
the count is the main term. -/
theorem effectiveChebotarevStatement_canonical_iff {K C cZ : ℝ}
    {x degree discLog liX liBeta0 : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) :
    EffectiveChebotarevStatement K C cZ x degree discLog
        (mainOf liX liBeta0) liX liBeta0 ↔
      0 < K ∧ EffectiveChebotarevRangeCondition K x discLog ∧ 0 < C ∧ 0 < cZ := by
  constructor
  · intro S
    exact ⟨S.K_pos, S.range, S.C_pos, S.cZ_pos⟩
  · rintro ⟨hK, hrange, hC, hcZ⟩
    exact ⟨chebotarevResidualInput_mainOf hC hcZ hx, hK, hrange⟩

/-- The same characterization at the paper cutoff `x = 2^{T⁶}`. -/
theorem effectiveChebotarevStatement_cutoff_iff {K C cZ : ℝ}
    {T degree discLog liX liBeta0 : ℕ → ℝ} :
    EffectiveChebotarevStatement K C cZ (cutoff T) degree discLog
        (mainOf liX liBeta0) liX liBeta0 ↔
      0 < K ∧ EffectiveChebotarevRangeCondition K (cutoff T) discLog ∧
        0 < C ∧ 0 < cZ :=
  effectiveChebotarevStatement_canonical_iff (fun n => (cutoff_pos T n).le)

/-! ## 3. The Wave-39 `cheb` field on a fixed Wave-39 record -/

/-- **Every Wave-39 record has a canonical Chebotarev residual**, obtained from
the positivity constants already packaged in its `cheb` field.  This shows that
the `cheb` field itself can always be replaced by the canonical choice; the
obstruction to a faithful record lies elsewhere (the bracket and the free `Li`
sequences, as recorded by `Cogentic.RandomizedL34EffectiveInhabitant`). -/
theorem Wave39L34Inputs.canonicalCheb {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (S : Wave39L34Inputs K ι N χ) :
    ChebotarevResidualInput S.C S.cZ (cutoff S.T) S.degree
      (mainOf S.liX S.liBeta0) S.liX S.liBeta0 :=
  chebotarevResidualInput_mainOf S.cheb.C_pos S.cheb.cZ_pos
    (fun n => (cutoff_pos S.T n).le)

/-- At the canonical count the Wave-39 `cheb` slot is exactly the positivity of
`C` and `cZ`. -/
theorem Wave39L34Inputs.canonicalCheb_iff {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (S : Wave39L34Inputs K ι N χ) :
    ChebotarevResidualInput S.C S.cZ (cutoff S.T) S.degree
        (mainOf S.liX S.liBeta0) S.liX S.liBeta0 ↔
      0 < S.C ∧ 0 < S.cZ :=
  chebotarevResidualInput_canonical_iff (fun n => (cutoff_pos S.T n).le)

/-! ## 4. The Wave-39 canonical-count variant -/

/-- **The Wave-39 L34 block with `count` pinned to the main term and `cheb`
derived.**  Every field of `Wave39L34Inputs` is kept verbatim except:

* `count` is removed and defined as `mainOf liX liBeta0`;
* `cheb` is removed and proved from `C > 0` (which follows from the range
  arithmetic constant `C_ge_one`) and the new positivity field `cZ_pos`;
* `inert_ge_count` now refers to the canonical count.

This is a genuine Wave-39 variant: `toWave39L34Inputs` reconstructs every
removed field, so nothing downstream changes. -/
structure Wave39L34CanonicalInputs (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i)) where
  /-- The absolute degree `2d` of `E = K(√γ)`. -/
  degree : ℕ → ℝ
  /-- `log |Δ_E|`. -/
  discLog : ℕ → ℝ
  /-- The factorial factor `F = (2d)!`. -/
  F : ℕ → ℝ
  /-- The polynomial input parameter `T`. -/
  T : ℕ → ℝ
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
  /-- **The explicit abelian factorization**: away from the pole, `ζ_K` is the
  product of the Dirichlet `L`-functions of `χ`. -/
  factorization : DedekindZetaFactorsIntoDirichletOffPole K ι N χ
  /-- The range constant. -/
  K : ℝ
  /-- The constant `C` in the effective error (also the exponent constant of
  `T = exp (C (log |Δ_E|)²)`). -/
  C : ℝ
  /-- The constant `c` in the effective error. -/
  cZ : ℝ
  /-- **The error-exponent positivity**, formerly supplied by `cheb`. -/
  cZ_pos : 0 < cZ
  /-- The bracket constant. -/
  cbr : ℝ
  /-- The per-ideal selection constant. -/
  csel : ℝ
  /-- The polynomial constant in `h* ≤ Ch T³`. -/
  Ch : ℝ
  /-- **The raw arithmetic deriving the `T⁶` range input.** -/
  rangeArithmetic : L34RangeExponentArithmetic K C T degree discLog
  /-- The polynomial parameter is at least one. -/
  T_ge_one : ∀ n, 1 ≤ T n
  /-- The inert count contains the canonical counted nonidentity class. -/
  inert_ge_count : ∀ n, mainOf liX liBeta0 n ≤ inertCount n
  /-- Stark's bound converted to the dyadic bracket. -/
  bracket : LogIntegralBracket cbr (cutoff T) F T liX liBeta0
  /-- The Chebotarev error is negligible against the bracket, in scalar form. -/
  error_scalar : ChebotarevErrorScalarBound C cZ cbr F T degree
  /-- Discarding small / higher-degree ideals is negligible, in scalar form. -/
  degree_loss_scalar : DegreeLossScalarBound cbr degree F T
  /-- The degree-one reduction. -/
  degree_one_reduction : DegreeOneInertReduction inertCount degreeOneInert degree (cutoff T)
  /-- Probe selection at `1/(d x)` per eligible ideal. -/
  selection : ProbeSelectionLowerBound csel (cutoff T) degree degreeOneInert pTrial
  /-- The paper's budget `R = F T¹⁰`. -/
  budget : ProbeBudget R F T
  /-- There is at least one nonrational class. -/
  classCount_pos : ∀ n, 0 < classCount n
  /-- The cubic class-count input. -/
  classCubic : ClassCountCubicInput Ch classCount T
  /-- The probe constant beats the class-count entropy constant. -/
  constant_margin : Ch * Real.log 2 < csel * cbr / 4
  /-- The probe exponent `T³` eventually dominates the ledger scale. -/
  scale_cubic : ∀ᶠ n : ℕ in atTop,
    2 * scale n ≤ (csel * cbr / 4 - Ch * Real.log 2) * T n ^ 3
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

namespace Wave39L34CanonicalInputs

variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}

/-- The pinned canonical cumulative Chebotarev count `½ (Li x - Li x^{1/2})`. -/
def count (S : Wave39L34CanonicalInputs K ι N χ) : ℕ → ℝ :=
  mainOf S.liX S.liBeta0

/-- `C` is positive: `1 ≤ C` is part of the range arithmetic. -/
theorem C_pos (S : Wave39L34CanonicalInputs K ι N χ) : 0 < S.C :=
  lt_of_lt_of_le zero_lt_one S.rangeArithmetic.C_ge_one

/-- **The derived `cheb` field.**  At the canonical count the residual is
`0 ≤ error`, so the Chebotarev slack is discharged with no counting estimate. -/
theorem cheb (S : Wave39L34CanonicalInputs K ι N χ) :
    ChebotarevResidualInput S.C S.cZ (cutoff S.T) S.degree
      S.count S.liX S.liBeta0 := by
  simpa only [count] using
    chebotarevResidualInput_mainOf S.C_pos S.cZ_pos
      (fun n => (cutoff_pos S.T n).le)

/-- **The Wave-39 block reconstructed** from the canonical variant.  This is the
literal Wave-39 structure, with `count` and `cheb` filled by the canonical choice
and its proof. -/
noncomputable def toWave39L34Inputs (S : Wave39L34CanonicalInputs K ι N χ) :
    Wave39L34Inputs K ι N χ where
  degree := S.degree
  discLog := S.discLog
  F := S.F
  T := S.T
  count := S.count
  inertCount := S.inertCount
  degreeOneInert := S.degreeOneInert
  liX := S.liX
  liBeta0 := S.liBeta0
  pTrial := S.pTrial
  actualMiss := S.actualMiss
  classCount := S.classCount
  R := S.R
  cz := S.cz
  cz_pos := S.cz_pos
  factorization := S.factorization
  K := S.K
  C := S.C
  cZ := S.cZ
  cbr := S.cbr
  csel := S.csel
  Ch := S.Ch
  rangeArithmetic := S.rangeArithmetic
  T_ge_one := S.T_ge_one
  cheb := S.cheb
  inert_ge_count := S.inert_ge_count
  bracket := S.bracket
  error_scalar := S.error_scalar
  degree_loss_scalar := S.degree_loss_scalar
  degree_one_reduction := S.degree_one_reduction
  selection := S.selection
  budget := S.budget
  classCount_pos := S.classCount_pos
  classCubic := S.classCubic
  constant_margin := S.constant_margin
  scale_cubic := S.scale_cubic
  actualMiss_nonneg := S.actualMiss_nonneg
  union_bound := S.union_bound
  pTrial_nonneg := S.pTrial_nonneg
  pTrial_le_one := S.pTrial_le_one
  starkF_pos := S.starkF_pos
  paperBeta0_ge_half := S.paperBeta0_ge_half

/-- **The standard effective Chebotarev statement at the canonical count**, from
the Wave-39 range arithmetic and `1 ≤ degree`.  The only counting content is the
range condition; the residual is automatic. -/
theorem effectiveStatement (S : Wave39L34CanonicalInputs K ι N χ)
    (hdeg1 : ∀ n, 1 ≤ S.degree n) :
    EffectiveChebotarevStatement S.K S.C S.cZ (cutoff S.T) S.degree S.discLog
      S.count S.liX S.liBeta0 :=
  effectiveChebotarevStatement_of_residual_of_rangeInput
    (K := S.K) (C := S.C) (cZ := S.cZ) (T := S.T) (degree := S.degree)
    (discLog := S.discLog) (count := S.count) (liX := S.liX) (liBeta0 := S.liBeta0)
    S.rangeArithmetic.K_pos S.cheb S.rangeArithmetic.toChebotarevT6RangeInput hdeg1

/-- The canonical variant's Chebotarev slot is exactly the standard effective
statement in canonical form: range plus the three positivity conditions. -/
theorem effectiveStatement_iff (S : Wave39L34CanonicalInputs K ι N χ) :
    EffectiveChebotarevStatement S.K S.C S.cZ (cutoff S.T) S.degree S.discLog
        S.count S.liX S.liBeta0 ↔
      (0 < S.K ∧ EffectiveChebotarevRangeCondition S.K (cutoff S.T) S.discLog ∧
        0 < S.C ∧ 0 < S.cZ) := by
  simpa only [count] using
    (effectiveChebotarevStatement_cutoff_iff
      (K := S.K) (C := S.C) (cZ := S.cZ) (T := S.T) (degree := S.degree)
      (discLog := S.discLog) (liX := S.liX) (liBeta0 := S.liBeta0))

/-- **A nonvacuous canonical effective statement.**  Witness:
`x = exp 1`, `degree = discLog = K = C = cZ = 1`, main-term data zero.  The range
is an equality. -/
theorem effectiveStatement_nonvacuous :
    EffectiveChebotarevStatement 1 1 1 (fun _ => Real.exp 1) (fun _ => 1)
      (fun _ => 1) (mainOf (fun _ => 0) (fun _ => 0))
      (fun _ => 0) (fun _ => 0) :=
  (effectiveChebotarevStatement_canonical_iff
    (K := 1) (C := 1) (cZ := 1)
    (x := fun _ => Real.exp 1) (degree := fun _ => 1) (discLog := fun _ => 1)
    (liX := fun _ => 0) (liBeta0 := fun _ => 0)
    (fun _ => (Real.exp_pos 1).le)).mpr
    ⟨one_pos, (fun _ => by simp), one_pos, one_pos⟩

/-- The literal `RatedLeaf` of the canonical variant, through the Wave-39 block. -/
noncomputable def ratedLeaf (line : DirichletLZerosOnLine)
    (S : Wave39L34CanonicalInputs K ι N χ) :
    Cogentic.RandomizedPaperLeafStatements.RatedLeaf :=
  S.toWave39L34Inputs.ratedLeaf line

/-- **The loss is exactly the actual probe miss**: the canonical count does not
change the loss. -/
theorem ratedLeaf_loss_eq (line : DirichletLZerosOnLine)
    (S : Wave39L34CanonicalInputs K ι N χ) (n : ℕ) :
    (S.ratedLeaf line).loss n = S.actualMiss n :=
  S.toWave39L34Inputs.ratedLeaf_loss_eq line n

/-- **The loss is genuinely positive** whenever the probe stage actually fails. -/
theorem ratedLeaf_loss_pos (line : DirichletLZerosOnLine)
    (S : Wave39L34CanonicalInputs K ι N χ) {n : ℕ} (h : 0 < S.actualMiss n) :
    0 < (S.ratedLeaf line).loss n :=
  S.toWave39L34Inputs.ratedLeaf_loss_pos line h

/-- The loss is nonnegative. -/
theorem ratedLeaf_loss_nonneg (line : DirichletLZerosOnLine)
    (S : Wave39L34CanonicalInputs K ι N χ) (n : ℕ) :
    0 ≤ (S.ratedLeaf line).loss n :=
  S.toWave39L34Inputs.ratedLeaf_loss_nonneg line n

end Wave39L34CanonicalInputs

/-! ## 5. The Wave-39 effective-input variant

Here the derived `cheb` is replaced by an explicit standard effective statement
at the canonical count.  Since `cheb` is derived from that statement, the
effective statement is the exact Chebotarev hypothesis of the block. -/

/-- **The Wave-39 L34 block with `cheb` replaced by the effective statement at
the canonical count.**  The count field is still removed (it is
`mainOf liX liBeta0`), and `cheb` is derived as `effective.toResidualInput`. -/
structure Wave39L34EffectiveInputs (K : Type u) [Field K] [NumberField K]
    (ι : Type v) [Fintype ι] [DecidableEq ι]
    (N : ι → ℕ) [∀ i, NeZero (N i)]
    (χ : ∀ i, DirichletCharacter ℂ (N i)) where
  /-- The absolute degree `2d` of `E = K(√γ)`. -/
  degree : ℕ → ℝ
  /-- `log |Δ_E|`. -/
  discLog : ℕ → ℝ
  /-- The factorial factor `F = (2d)!`. -/
  F : ℕ → ℝ
  /-- The polynomial input parameter `T`. -/
  T : ℕ → ℝ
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
  /-- **The explicit abelian factorization**: away from the pole, `ζ_K` is the
  product of the Dirichlet `L`-functions of `χ`. -/
  factorization : DedekindZetaFactorsIntoDirichletOffPole K ι N χ
  /-- The range constant. -/
  K : ℝ
  /-- The constant `C` in the effective error (also the exponent constant of
  `T = exp (C (log |Δ_E|)²)`). -/
  C : ℝ
  /-- The constant `c` in the effective error. -/
  cZ : ℝ
  /-- The bracket constant. -/
  cbr : ℝ
  /-- The per-ideal selection constant. -/
  csel : ℝ
  /-- The polynomial constant in `h* ≤ Ch T³`. -/
  Ch : ℝ
  /-- **The raw arithmetic deriving the `T⁶` range input.** -/
  rangeArithmetic : L34RangeExponentArithmetic K C T degree discLog
  /-- The polynomial parameter is at least one. -/
  T_ge_one : ∀ n, 1 ≤ T n
  /-- **The standard effective Chebotarev statement at the canonical count.**
  This replaces the free `cheb` field; `cheb` is derived from it. -/
  effective : EffectiveChebotarevStatement K C cZ (cutoff T) degree discLog
    (mainOf liX liBeta0) liX liBeta0
  /-- The inert count contains the canonical counted nonidentity class. -/
  inert_ge_count : ∀ n, mainOf liX liBeta0 n ≤ inertCount n
  /-- Stark's bound converted to the dyadic bracket. -/
  bracket : LogIntegralBracket cbr (cutoff T) F T liX liBeta0
  /-- The Chebotarev error is negligible against the bracket, in scalar form. -/
  error_scalar : ChebotarevErrorScalarBound C cZ cbr F T degree
  /-- Discarding small / higher-degree ideals is negligible, in scalar form. -/
  degree_loss_scalar : DegreeLossScalarBound cbr degree F T
  /-- The degree-one reduction. -/
  degree_one_reduction : DegreeOneInertReduction inertCount degreeOneInert degree (cutoff T)
  /-- Probe selection at `1/(d x)` per eligible ideal. -/
  selection : ProbeSelectionLowerBound csel (cutoff T) degree degreeOneInert pTrial
  /-- The paper's budget `R = F T¹⁰`. -/
  budget : ProbeBudget R F T
  /-- There is at least one nonrational class. -/
  classCount_pos : ∀ n, 0 < classCount n
  /-- The cubic class-count input. -/
  classCubic : ClassCountCubicInput Ch classCount T
  /-- The probe constant beats the class-count entropy constant. -/
  constant_margin : Ch * Real.log 2 < csel * cbr / 4
  /-- The probe exponent `T³` eventually dominates the ledger scale. -/
  scale_cubic : ∀ᶠ n : ℕ in atTop,
    2 * scale n ≤ (csel * cbr / 4 - Ch * Real.log 2) * T n ^ 3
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

namespace Wave39L34EffectiveInputs

variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}

/-- The canonical count of the effective variant. -/
def count (S : Wave39L34EffectiveInputs K ι N χ) : ℕ → ℝ :=
  mainOf S.liX S.liBeta0

/-- `C` is positive, inherited from the effective statement. -/
theorem C_pos (S : Wave39L34EffectiveInputs K ι N χ) : 0 < S.C :=
  S.effective.C_pos

/-- `cZ` is positive, inherited from the effective statement. -/
theorem cZ_pos (S : Wave39L34EffectiveInputs K ι N χ) : 0 < S.cZ :=
  S.effective.cZ_pos

/-- **The derived `cheb` field**: the residual input of the effective statement
at the canonical count. -/
theorem cheb (S : Wave39L34EffectiveInputs K ι N χ) :
    ChebotarevResidualInput S.C S.cZ (cutoff S.T) S.degree
      S.count S.liX S.liBeta0 := by
  simpa only [count] using S.effective.toResidualInput

/-- Forget the effective statement, keeping its derived `cheb`: this is the
canonical-count variant. -/
noncomputable def toCanonical (S : Wave39L34EffectiveInputs K ι N χ) :
    Wave39L34CanonicalInputs K ι N χ where
  degree := S.degree
  discLog := S.discLog
  F := S.F
  T := S.T
  inertCount := S.inertCount
  degreeOneInert := S.degreeOneInert
  liX := S.liX
  liBeta0 := S.liBeta0
  pTrial := S.pTrial
  actualMiss := S.actualMiss
  classCount := S.classCount
  R := S.R
  cz := S.cz
  cz_pos := S.cz_pos
  factorization := S.factorization
  K := S.K
  C := S.C
  cZ := S.cZ
  cZ_pos := S.cZ_pos
  cbr := S.cbr
  csel := S.csel
  Ch := S.Ch
  rangeArithmetic := S.rangeArithmetic
  T_ge_one := S.T_ge_one
  inert_ge_count := S.inert_ge_count
  bracket := S.bracket
  error_scalar := S.error_scalar
  degree_loss_scalar := S.degree_loss_scalar
  degree_one_reduction := S.degree_one_reduction
  selection := S.selection
  budget := S.budget
  classCount_pos := S.classCount_pos
  classCubic := S.classCubic
  constant_margin := S.constant_margin
  scale_cubic := S.scale_cubic
  actualMiss_nonneg := S.actualMiss_nonneg
  union_bound := S.union_bound
  pTrial_nonneg := S.pTrial_nonneg
  pTrial_le_one := S.pTrial_le_one
  starkF_pos := S.starkF_pos
  paperBeta0_ge_half := S.paperBeta0_ge_half

/-- The effective variant reconstructs the Wave-39 block through its canonical
form. -/
noncomputable def toWave39L34Inputs (S : Wave39L34EffectiveInputs K ι N χ) :
    Wave39L34Inputs K ι N χ :=
  S.toCanonical.toWave39L34Inputs

/-- The literal `RatedLeaf` of the effective variant. -/
noncomputable def ratedLeaf (line : DirichletLZerosOnLine)
    (S : Wave39L34EffectiveInputs K ι N χ) :
    Cogentic.RandomizedPaperLeafStatements.RatedLeaf :=
  S.toCanonical.ratedLeaf line

/-- **The loss is still exactly the actual probe miss.** -/
theorem ratedLeaf_loss_eq (line : DirichletLZerosOnLine)
    (S : Wave39L34EffectiveInputs K ι N χ) (n : ℕ) :
    (S.ratedLeaf line).loss n = S.actualMiss n :=
  S.toCanonical.ratedLeaf_loss_eq line n

/-- **The loss is genuinely positive** whenever the probe stage actually fails. -/
theorem ratedLeaf_loss_pos (line : DirichletLZerosOnLine)
    (S : Wave39L34EffectiveInputs K ι N χ) {n : ℕ} (h : 0 < S.actualMiss n) :
    0 < (S.ratedLeaf line).loss n :=
  S.toCanonical.ratedLeaf_loss_pos line h

/-- The loss is nonnegative. -/
theorem ratedLeaf_loss_nonneg (line : DirichletLZerosOnLine)
    (S : Wave39L34EffectiveInputs K ι N χ) (n : ℕ) :
    0 ≤ (S.ratedLeaf line).loss n :=
  S.toCanonical.ratedLeaf_loss_nonneg line n

end Wave39L34EffectiveInputs

/-- **The effective variant is the canonical variant plus a derived effective
statement.**  From a canonical variant and `1 ≤ degree` (the arithmetic fact
`2d ≥ 2` for the absolute degree), the effective statement is derived, giving
the effective variant.  Thus the two variants differ exactly by the effective
statement, which at the canonical count is range plus positivity. -/
noncomputable def Wave39L34CanonicalInputs.toEffectiveInputs
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (S : Wave39L34CanonicalInputs K ι N χ) (hdeg1 : ∀ n, 1 ≤ S.degree n) :
    Wave39L34EffectiveInputs K ι N χ where
  degree := S.degree
  discLog := S.discLog
  F := S.F
  T := S.T
  inertCount := S.inertCount
  degreeOneInert := S.degreeOneInert
  liX := S.liX
  liBeta0 := S.liBeta0
  pTrial := S.pTrial
  actualMiss := S.actualMiss
  classCount := S.classCount
  R := S.R
  cz := S.cz
  cz_pos := S.cz_pos
  factorization := S.factorization
  K := S.K
  C := S.C
  cZ := S.cZ
  cbr := S.cbr
  csel := S.csel
  Ch := S.Ch
  rangeArithmetic := S.rangeArithmetic
  T_ge_one := S.T_ge_one
  effective := S.effectiveStatement hdeg1
  inert_ge_count := S.inert_ge_count
  bracket := S.bracket
  error_scalar := S.error_scalar
  degree_loss_scalar := S.degree_loss_scalar
  degree_one_reduction := S.degree_one_reduction
  selection := S.selection
  budget := S.budget
  classCount_pos := S.classCount_pos
  classCubic := S.classCubic
  constant_margin := S.constant_margin
  scale_cubic := S.scale_cubic
  actualMiss_nonneg := S.actualMiss_nonneg
  union_bound := S.union_bound
  pTrial_nonneg := S.pTrial_nonneg
  pTrial_le_one := S.pTrial_le_one
  starkF_pos := S.starkF_pos
  paperBeta0_ge_half := S.paperBeta0_ge_half

/-! ## 6. What genuinely remains: the error budget -/

/-- **The canonical `cheb` does not imply the error budget.**  With the canonical
count the residual holds trivially, but for an unconstrained factorial factor
`F = exp 1000` the error-negligibility log budget fails.  Thus the Wave-39
`error_scalar` field is a genuine separate input, exactly as in
`Cogentic.RandomizedL34EffectiveChebotarev`. -/
theorem canonicalCheb_not_imply_errorBudget :
    ∃ (C cZ cbr : ℝ) (x degree liX liBeta0 F T : ℕ → ℝ),
      ChebotarevResidualInput C cZ x degree (mainOf liX liBeta0) liX liBeta0 ∧
        ¬ ChebotarevErrorLogBudget C cZ cbr F T degree := by
  refine ⟨1, 1, 8, (fun _ => Real.exp 1), (fun _ => 1), (fun _ => 0), (fun _ => 0),
    (fun _ => Real.exp 1000), (fun _ => 2), ?_, ?_⟩
  · exact chebotarevResidualInput_mainOf one_pos one_pos
      (fun _ => (Real.exp_pos 1).le)
  · intro h
    have h0 := h 0
    have harg : 1 * (Real.exp 1000 * (2 : ℝ) ^ 6) / (8 / 8) =
        Real.exp 1000 * 64 := by
      norm_num
    rw [harg, Real.log_mul (Real.exp_ne_zero 1000) (by norm_num : (64 : ℝ) ≠ 0),
      Real.log_exp] at h0
    have hsqrt : ((2 : ℝ) ^ 6 * Real.log 2 / (2 * (1 : ℝ))) =
        32 * Real.log 2 := by
      norm_num
      ring
    rw [hsqrt] at h0
    simp only [one_mul] at h0
    have hsqlt : Real.sqrt (32 * Real.log 2) < 32 := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 32)]
      nlinarith [Real.log_two_lt_d9]
    have hlog64 : 0 ≤ Real.log 64 := Real.log_nonneg (by norm_num)
    nlinarith

/-- **The canonical `cheb` does not imply the discarded-ideal budget.**  The same
unconstrained factorial factor makes the degree-loss log budget fail. -/
theorem canonicalCheb_not_imply_degreeBudget :
    ∃ (C cZ cbr : ℝ) (x degree liX liBeta0 F T : ℕ → ℝ),
      ChebotarevResidualInput C cZ x degree (mainOf liX liBeta0) liX liBeta0 ∧
        ¬ DegreeLossLogBudget cbr degree F T := by
  refine ⟨1, 1, 8, (fun _ => Real.exp 1), (fun _ => 1), (fun _ => 0), (fun _ => 0),
    (fun _ => Real.exp 1000), (fun _ => 2), ?_, ?_⟩
  · exact chebotarevResidualInput_mainOf one_pos one_pos
      (fun _ => (Real.exp_pos 1).le)
  · intro h
    have h0 := h 0
    have harg : 1 * Real.exp 1000 * (2 : ℝ) ^ 6 / (8 / 8) =
        Real.exp 1000 * 64 := by
      norm_num
    rw [harg, Real.log_mul (Real.exp_ne_zero 1000) (by norm_num : (64 : ℝ) ≠ 0),
      Real.log_exp] at h0
    have hrhs : ((2 : ℝ) ^ 6 / 2 * Real.log 2) = 32 * Real.log 2 := by
      norm_num
    rw [hrhs] at h0
    have h32 : 32 * Real.log 2 < 32 := by
      nlinarith [Real.log_two_lt_d9]
    have hlog64 : 0 ≤ Real.log 64 := Real.log_nonneg (by norm_num)
    nlinarith

/-! ## Axiom audit -/

#check chebotarevResidualInput_mainOf
#check chebotarevResidualInput_canonical_iff
#check effectiveChebotarevStatement_canonical_iff
#check Wave39L34CanonicalInputs
#check Wave39L34CanonicalInputs.cheb
#check Wave39L34CanonicalInputs.toWave39L34Inputs
#check Wave39L34CanonicalInputs.effectiveStatement
#check Wave39L34EffectiveInputs
#check Wave39L34EffectiveInputs.cheb
#check Wave39L34EffectiveInputs.toWave39L34Inputs
#check Wave39L34CanonicalInputs.toEffectiveInputs

#print axioms chebotarevResidualInput_mainOf
#print axioms chebotarevResidualInput_canonical_iff
#print axioms chebotarevResidualInput_cutoff_mainOf
#print axioms canonicalCheb_error_pos
#print axioms effectiveChebotarevStatement_canonical_iff
#print axioms effectiveChebotarevStatement_cutoff_iff
#print axioms Wave39L34Inputs.canonicalCheb
#print axioms Wave39L34Inputs.canonicalCheb_iff
#print axioms Wave39L34CanonicalInputs.C_pos
#print axioms Wave39L34CanonicalInputs.cheb
#print axioms Wave39L34CanonicalInputs.toWave39L34Inputs
#print axioms Wave39L34CanonicalInputs.effectiveStatement
#print axioms Wave39L34CanonicalInputs.effectiveStatement_iff
#print axioms Wave39L34CanonicalInputs.effectiveStatement_nonvacuous
#print axioms Wave39L34CanonicalInputs.ratedLeaf
#print axioms Wave39L34CanonicalInputs.ratedLeaf_loss_eq
#print axioms Wave39L34CanonicalInputs.ratedLeaf_loss_pos
#print axioms Wave39L34CanonicalInputs.ratedLeaf_loss_nonneg
#print axioms Wave39L34EffectiveInputs.C_pos
#print axioms Wave39L34EffectiveInputs.cZ_pos
#print axioms Wave39L34EffectiveInputs.cheb
#print axioms Wave39L34EffectiveInputs.toCanonical
#print axioms Wave39L34EffectiveInputs.toWave39L34Inputs
#print axioms Wave39L34EffectiveInputs.ratedLeaf
#print axioms Wave39L34EffectiveInputs.ratedLeaf_loss_eq
#print axioms Wave39L34EffectiveInputs.ratedLeaf_loss_pos
#print axioms Wave39L34CanonicalInputs.toEffectiveInputs
#print axioms canonicalCheb_not_imply_errorBudget
#print axioms canonicalCheb_not_imply_degreeBudget

end

end Cogentic.RandomizedL34ChebReduction
