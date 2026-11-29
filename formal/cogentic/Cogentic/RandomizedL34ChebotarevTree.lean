import Mathlib
import GroundTheory.GlobalFields.TateThesis.Chebotarev
import Cogentic.RandomizedL34EffectiveChebotarev

/-!
# L34: the pinned `tree` package's Chebotarev theorem and the `cheb` gap

The L34 ledger consumes one Chebotarev estimate, the residual field `cheb`
(`Cogentic.RandomizedL34ChebotarevSides.ChebotarevResidualInput`): the *cumulative
count* `count` of a Frobenius set up to `x` is within the explicit
Lagarias–Odlyzko envelope `lagariasOdlyzkoError C cZ x degree` of the main term
`mainOf liX liBeta0 = ½ (Li x - Li x^β₀)`.

The pinned `tree` package (`homeowmorphism/riemann-hypothesis-original`, rev
`3091d9f`) contains a Chebotarev development.  The relevant declarations are

* `GroundTheory.Global.hasDirichletDensity_chebotarevSet`
  (`.../TateThesis/Chebotarev.lean`): for a conjugation-stable `C`,
  `chebotarevSet C` has Dirichlet density `|C| / |Gal(L/K)|`;
* `GroundTheory.Global.hasDirichletDensity_setOf_arithFrobAt_eq`
  and `..._finrank` (`.../TateThesis/ChebotarevAbelian.lean`): in the abelian
  case the primes with Frobenius `σ` have density `1 / |Gal(L/K)| = 1 / [L:K]`;
* `GroundTheory.Global.hasDirichletDensity_setOf_splitsCompletely`
  (`.../TateThesis/DegreeOneDensity.lean`): the completely split primes have
  density `1 / [L:K]`;
* `GroundTheory.Global.hasDirichletDensity_iff_of_subset_of_isBoundedUnder`
  together with `...hasDirichletDensity_zero_of_finite`: Dirichlet density is
  unchanged by adding or removing finitely many primes;
* `GroundTheory.Global.tendsto_primeIdealZetaSum_univ_atTop`
  (`.../TateThesis/PrimeZetaPole.lean`): the normalising prime-ideal zeta sum
  tends to infinity.

**None of these is an effective or explicit count.**  A Dirichlet density is a
limit of *weighted* sums `∑ N𝔭^{-s}` as `s → 1⁺`; it gives the leading term of
the prime count but no error term, no uniformity in the field, and no control at
a finite cutoff `x = 2^{T⁶}`.  The tree Chebotarev development contains no
`lagariasOdlyzkoError`-shaped estimate: all of its counting statements are
Dirichlet-density limits, and it uses no number-field `L`-function zero-free
region of the strength required by Lagarias–Odlyzko.

## What this file proves

1. The tree module `GroundTheory.GlobalFields.TateThesis.Chebotarev` is imported,
   and `treeChebotarevAvailable` discharges `TreeChebotarevAvailable` directly
   from `hasDirichletDensity_chebotarevSet`,
   `hasDirichletDensity_iff_of_subset_of_isBoundedUnder` +
   `isBoundedUnder_primeIdealZetaSum_of_finite`, and
   `hasDirichletDensity_univ`.  The structure is only a bundling device: every
   field is a proved tree theorem.

2. `TreeChebotarevAvailable.density_singleton_quadratic` extracts the strongest
   consequence relevant to L34: for a quadratic abelian extension (the L34
   setting `E = K(√γ)`), the primes with a fixed Frobenius have Dirichlet
   density `1/2`.  This is *unconditional*: the tree theorem has no GRH
   hypothesis (its only hypotheses are the number-field, Galois and
   commutativity typeclasses).

3. `mainOf_eq_density_mul` and `density_singleton_and_main` show that this `1/2`
   is *exactly* the leading coefficient of `mainOf`.  This is everything the
   density theorem contributes to `cheb`: the centre of the error interval.

4. `cumulativeCount`, `cumulativeCountAt`, `arithmeticCount` define the genuine
   cumulative count of an actual set of prime ideals, and
   `cumulativeCount_lt_of_subset_of_mem` proves that adding one prime strictly
   increases it at every threshold above its norm.

5. `density_insert_and_count_lt` and `frobenius_density_insert_and_count_lt`
   prove the exact obstruction: adding a prime to a Frobenius set leaves its
   tree density unchanged (density is a finite-perturbation invariant) while it
   strictly increases the cumulative count.  Hence the density theorem alone
   cannot determine the count sequence.

6. `residual_iff_leadingError` and `effectiveStatement_iff_leadingError` state
   the precise gap.  Once the density has fixed the coefficient `δ = 1/2`,
   `ChebotarevResidualInput` (hence `cheb`) is *exactly* the explicit pointwise
   inequality
   `|count n - δ (liX n - liBeta0 n)| ≤ lagariasOdlyzkoError C cZ x degree n`,
   and `EffectiveChebotarevStatement` is that inequality plus the range
   condition and the positivity constants.  The range conjunct is not an
   analytic extra: at the paper cutoff it is exactly what
   `ChebotarevT6RangeInput` supplies
   (`effectiveChebotarevRangeCondition_of_rangeInput`).  The error-term input is
   isolated as `LeadingErrorBound`; `effectiveStatement_of_density_and_error`
   shows it is sufficient, and `not_density_implies_residual` shows that no
   implication from the density proposition alone can supply it for an arbitrary
   count sequence.

7. `treeChebotarev_summary` packages the conclusion: the tree Chebotarev theory
   supplies the density/leading term `1/[L:K]` of `mainOf`, and the L34
   effective statement at the real cumulative count is equivalent to the range
   condition plus the still-missing explicit Lagarias–Odlyzko error bound.

No `sorry`, `admit`, `axiom`, or `native_decide` is used.  Nothing here asserts
the missing error term.
-/

namespace Cogentic.RandomizedL34ChebotarevTree

open Filter Real NumberField IsDedekindDomain
open Cogentic.RandomizedL34
open Cogentic.RandomizedL34Analytic
open Cogentic.RandomizedL34ChebotarevSides
open Cogentic.RandomizedL34EffectiveChebotarev

universe u

noncomputable section

/-! ## 1. The tree interface -/

/-- The set of primes of `K` whose Frobenius at every prime of `L` above them is
in `C`.  This is verbatim `GroundTheory.Global.chebotarevSet`. -/
def chebotarevSet {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (C : Set Gal(L/K)) : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
    w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
      arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal ∈ C}

/-- The set appearing verbatim in
`GroundTheory.Global.hasDirichletDensity_setOf_arithFrobAt_eq`: primes with a
fixed Frobenius element `σ`. -/
def frobeniusEqSet {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (σ : Gal(L/K)) : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
    w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
      arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal = σ}

/-- The Dirichlet density that the tree theorem assigns to a conjugacy-stable set
`C`: `|C| / |Gal(L/K)|`. -/
def chebotarevClassDensity {K L : Type u} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (C : Set Gal(L/K)) : ℝ :=
  Nat.card C / Nat.card Gal(L/K)

/-- **The tree Chebotarev density theorem, quoted exactly.**

This is `GroundTheory.Global.hasDirichletDensity_chebotarevSet`
(`GroundTheory/GlobalFields/TateThesis/Chebotarev.lean`).  It is a statement
about the Dirichlet density of a set of prime ideals, i.e. a limit of weighted
sums as `s → 1⁺`.  It contains no cumulative count and no error term. -/
def TreeChebotarevClassDensity (K L : Type u) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] : Prop :=
  ∀ (C : Set Gal(L/K)), (∀ σ ∈ C, ∀ τ : Gal(L/K), τ * σ * τ⁻¹ ∈ C) →
    (chebotarevSet C).HasDirichletDensity (chebotarevClassDensity C)

/-- **The tree finite-perturbation theorem for Dirichlet density, in the form
used here.**

This is the combination of
`GroundTheory.Global.hasDirichletDensity_iff_of_subset_of_isBoundedUnder`
(`.../TateThesis/DegreeOneDensity.lean`) with
`GroundTheory.Global.isBoundedUnder_primeIdealZetaSum_of_finite`: if `T ⊆ S` and
`S \ T` is finite, then `T` and `S` have the same Dirichlet density. -/
def TreeDensityFinitePerturbation (K : Type u) [Field K] [NumberField K] : Prop :=
  ∀ (S T : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ), T ⊆ S → (S \ T).Finite →
    (T.HasDirichletDensity δ ↔ S.HasDirichletDensity δ)

/-- `GroundTheory.Global.hasDirichletDensity_univ`: the full set of primes has
Dirichlet density one. -/
def TreeUnivDensity (K : Type u) [Field K] [NumberField K] : Prop :=
  (Set.univ : Set (HeightOneSpectrum (𝓞 K))).HasDirichletDensity 1

/-- **The Chebotarev facts available in the pinned `tree` package.** -/
structure TreeChebotarevAvailable (K L : Type u) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] : Prop where
  /-- `hasDirichletDensity_chebotarevSet`. -/
  classDensity : TreeChebotarevClassDensity K L
  /-- `hasDirichletDensity_iff_of_subset_of_isBoundedUnder` plus finiteness. -/
  finitePerturbation : TreeDensityFinitePerturbation K
  /-- `hasDirichletDensity_univ`. -/
  univDensity : TreeUnivDensity K

namespace TreeChebotarevAvailable

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- The density of a conjugation-stable Frobenius set. -/
theorem density (A : TreeChebotarevAvailable K L) (C : Set Gal(L/K))
    (hC : ∀ σ ∈ C, ∀ τ : Gal(L/K), τ * σ * τ⁻¹ ∈ C) :
    (chebotarevSet C).HasDirichletDensity (chebotarevClassDensity C) :=
  A.classDensity C hC

/-- **A single Frobenius element in the abelian case has Dirichlet density
`1 / |Gal(L/K)|`.**

This is
`GroundTheory.Global.hasDirichletDensity_setOf_arithFrobAt_eq`
(`.../TateThesis/ChebotarevAbelian.lean`), derived here from the general
conjugacy-stable statement: in an abelian group the singleton `{σ}` is stable
under conjugation. -/
theorem density_singleton (A : TreeChebotarevAvailable K L)
    [IsMulCommutative Gal(L/K)] (σ : Gal(L/K)) :
    (chebotarevSet {σ}).HasDirichletDensity (1 / Nat.card Gal(L/K)) := by
  have hstab : ∀ τ : Gal(L/K), τ * σ * τ⁻¹ = σ := by
    intro τ
    calc τ * σ * τ⁻¹ = σ * τ * τ⁻¹ := by rw [mul_comm' τ σ]
      _ = σ := by group
  have hd := A.density {σ} (fun σ' hσ' τ => by
    rw [Set.mem_singleton_iff] at hσ'
    subst hσ'
    exact Set.mem_singleton_iff.mpr (hstab τ))
  have hc : chebotarevClassDensity ({σ} : Set Gal(L/K)) = 1 / Nat.card Gal(L/K) := by
    unfold chebotarevClassDensity
    rw [Nat.card_coe_set_eq, Set.ncard_singleton]
    norm_num
  rwa [hc] at hd

/-- The same statement with the density written as `1 / [L:K]`, using
`IsGalois.card_aut_eq_finrank`.  The tree names this
`hasDirichletDensity_setOf_arithFrobAt_eq_finrank`. -/
theorem density_singleton_finrank (A : TreeChebotarevAvailable K L)
    [IsMulCommutative Gal(L/K)] (σ : Gal(L/K)) :
    (chebotarevSet {σ}).HasDirichletDensity (1 / Module.finrank K L) := by
  rw [← IsGalois.card_aut_eq_finrank K L]
  exact A.density_singleton σ

/-- The exact `setOf ... arithFrobAt ... = σ` form of the tree theorem
`hasDirichletDensity_setOf_arithFrobAt_eq_finrank`. -/
theorem density_frobeniusEqSet_finrank (A : TreeChebotarevAvailable K L)
    [IsMulCommutative Gal(L/K)] (σ : Gal(L/K)) :
    (frobeniusEqSet σ).HasDirichletDensity (1 / Module.finrank K L) := by
  have hset : frobeniusEqSet σ = chebotarevSet ({σ} : Set Gal(L/K)) := by
    ext v
    simp [frobeniusEqSet, chebotarevSet, Set.mem_singleton_iff]
  rw [hset]
  exact A.density_singleton_finrank σ

/-- **The L34 case.**  If `L/K` is quadratic, the density is `1/2`, the
coefficient of the Chebotarev main term. -/
theorem density_singleton_quadratic (A : TreeChebotarevAvailable K L)
    [IsMulCommutative Gal(L/K)] (hfin : Module.finrank K L = 2)
    (σ : Gal(L/K)) :
    (chebotarevSet {σ}).HasDirichletDensity (1 / 2) := by
  have h := A.density_singleton_finrank σ
  rwa [hfin] at h

omit [NumberField K] [NumberField L] [IsGalois K L] in
/-- **The density `1/2` is exactly the leading coefficient of `mainOf`.**

`mainOf liX liBeta0 n = ½ (liX n - liBeta0 n)`, and in a quadratic extension
`1 / [L:K] = 1/2`.  This is the only piece of `cheb` that the tree Chebotarev
theory supplies. -/
theorem mainOf_eq_density_mul (hfin : Module.finrank K L = 2)
    (liX liBeta0 : ℕ → ℝ) :
    mainOf liX liBeta0 =
      fun n => (1 / Module.finrank K L : ℝ) * (liX n - liBeta0 n) := by
  funext n
  norm_num [mainOf, hfin]

/-- The density theorem and the main-term coefficient, together. -/
theorem density_singleton_and_main (A : TreeChebotarevAvailable K L)
    [IsMulCommutative Gal(L/K)] (hfin : Module.finrank K L = 2)
    (σ : Gal(L/K)) (liX liBeta0 : ℕ → ℝ) :
    (chebotarevSet {σ}).HasDirichletDensity (1 / Module.finrank K L) ∧
      mainOf liX liBeta0 =
        fun n => (1 / Module.finrank K L : ℝ) * (liX n - liBeta0 n) :=
  ⟨A.density_singleton_finrank σ, mainOf_eq_density_mul hfin liX liBeta0⟩

end TreeChebotarevAvailable

/-- **The tree module discharges the bundle.**  This is a direct restatement of
`GroundTheory.Global.hasDirichletDensity_chebotarevSet`,
`GroundTheory.Global.hasDirichletDensity_iff_of_subset_of_isBoundedUnder` +
`GroundTheory.Global.isBoundedUnder_primeIdealZetaSum_of_finite`, and
`GroundTheory.Global.hasDirichletDensity_univ`. -/
theorem treeChebotarevAvailable (K L : Type u) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] :
    TreeChebotarevAvailable K L where
  classDensity C hC :=
    GroundTheory.Global.hasDirichletDensity_chebotarevSet C hC
  finitePerturbation _ _ δ hTS hfin :=
    GroundTheory.Global.hasDirichletDensity_iff_of_subset_of_isBoundedUnder hTS
      (GroundTheory.Global.isBoundedUnder_primeIdealZetaSum_of_finite hfin) δ
  univDensity := GroundTheory.Global.hasDirichletDensity_univ

/-- The L34 density consequence, with the tree theorem discharged (no interface
hypothesis). -/
theorem tree_density_singleton_quadratic {K L : Type u} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] (hfin : Module.finrank K L = 2)
    (σ : Gal(L/K)) :
    (chebotarevSet {σ}).HasDirichletDensity (1 / 2) :=
  (treeChebotarevAvailable K L).density_singleton_quadratic hfin σ

/-- The abelian tree theorem `hasDirichletDensity_setOf_arithFrobAt_eq_finrank`
applied verbatim to the set `frobeniusEqSet σ`. -/
theorem tree_density_frobeniusEqSet_finrank {K L : Type u} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] (σ : Gal(L/K)) :
    (frobeniusEqSet σ).HasDirichletDensity (1 / Module.finrank K L) :=
  GroundTheory.Global.hasDirichletDensity_setOf_arithFrobAt_eq_finrank σ

/-! ## 2. The real cumulative count -/

section CumulativeCount

variable {K : Type u} [Field K] [NumberField K] {L : Type u} [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- The number of primes in `S` of absolute norm at most `N`. -/
def cumulativeCount (S : Set (HeightOneSpectrum (𝓞 K))) (N : ℕ) : ℕ :=
  {v : HeightOneSpectrum (𝓞 K) | v ∈ S ∧ v.asIdeal.absNorm ≤ N}.ncard

/-- The underlying set is finite, by the finiteness of ideals of bounded norm. -/
theorem cumulativeSet_finite (S : Set (HeightOneSpectrum (𝓞 K))) (N : ℕ) :
    {v : HeightOneSpectrum (𝓞 K) | v ∈ S ∧ v.asIdeal.absNorm ≤ N}.Finite :=
  (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (R := 𝓞 K) N).subset
    (fun _ hv => hv.2)

/-- The cumulative count is monotone in the set. -/
theorem cumulativeCount_mono {S T : Set (HeightOneSpectrum (𝓞 K))} (h : S ⊆ T)
    (N : ℕ) : cumulativeCount S N ≤ cumulativeCount T N := by
  unfold cumulativeCount
  exact Set.ncard_le_ncard (fun v hv => ⟨h hv.1, hv.2⟩) (cumulativeSet_finite T N)

/-- **Adding a prime strictly increases the cumulative count** at every norm
threshold above it. -/
theorem cumulativeCount_lt_of_subset_of_mem {S T : Set (HeightOneSpectrum (𝓞 K))}
    (hST : S ⊆ T) {v : HeightOneSpectrum (𝓞 K)} (hvT : v ∈ T) (hvS : v ∉ S)
    {N : ℕ} (hN : v.asIdeal.absNorm ≤ N) :
    cumulativeCount S N < cumulativeCount T N := by
  unfold cumulativeCount
  refine Set.ncard_lt_ncard ?_ (cumulativeSet_finite T N)
  refine (Set.ssubset_iff_of_subset ?hsub).mpr ⟨v, ⟨hvT, hN⟩, ?_⟩
  · intro x hx
    exact ⟨hST hx.1, hx.2⟩
  · intro hx
    exact hvS hx.1

/-- The cumulative count at a real cutoff `x`.  For the L34 cutoff
`x n = 2^{(T n)^6}` this is the arithmetic count that `cheb` refers to. -/
def cumulativeCountAt (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℕ → ℝ)
    (n : ℕ) : ℕ :=
  cumulativeCount S (Nat.floor (x n))

/-- The arithmetic count sequence attached to a set of primes and a cutoff
sequence, as the real-valued sequence consumed by `ChebotarevResidualInput`. -/
def arithmeticCount (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun n => (cumulativeCountAt S x n : ℝ)

/-- **Density is unchanged by adding one prime, but the count is not.**  This is
the formal obstruction: the tree theorem sees only the density, hence cannot
determine the cumulative count at a finite cutoff. -/
theorem density_insert_and_count_lt (A : TreeChebotarevAvailable K L)
    {S : Set (HeightOneSpectrum (𝓞 K))} {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S)
    {δ : ℝ} (hS : S.HasDirichletDensity δ) {N : ℕ}
    (hN : v.asIdeal.absNorm ≤ N) :
    (insert v S).HasDirichletDensity δ ∧
      cumulativeCount S N < cumulativeCount (insert v S) N := by
  constructor
  · have hsubset : S ⊆ insert v S := Set.subset_insert v S
    have hfin : (insert v S \ S).Finite := by
      refine Set.Finite.subset (Set.finite_singleton v) ?_
      intro x hx
      rw [Set.mem_sdiff] at hx
      rw [Set.mem_singleton_iff]
      rcases Set.mem_insert_iff.mp hx.1 with h | h
      · exact h
      · exact absurd h hx.2
    exact (A.finitePerturbation (insert v S) S δ hsubset hfin).mp hS
  · exact cumulativeCount_lt_of_subset_of_mem (Set.subset_insert v S)
      (Set.mem_insert_iff.mpr (Or.inl rfl)) hv hN

/-- **The concrete L34 form of the obstruction.**  For a quadratic abelian
extension, the primes with fixed Frobenius `σ` have tree density `1/2`; adding
one more prime that is not in the Frobenius set keeps the density `1/2` while
strictly increasing the real cumulative count. -/
theorem frobenius_density_insert_and_count_lt (A : TreeChebotarevAvailable K L)
    [IsMulCommutative Gal(L/K)] (hfin : Module.finrank K L = 2)
    (σ : Gal(L/K)) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ chebotarevSet {σ}) {N : ℕ} (hN : v.asIdeal.absNorm ≤ N) :
    (insert v (chebotarevSet {σ})).HasDirichletDensity (1 / 2) ∧
      cumulativeCount (chebotarevSet {σ}) N <
        cumulativeCount (insert v (chebotarevSet {σ})) N :=
  density_insert_and_count_lt A hv (A.density_singleton_quadratic hfin σ) hN

end CumulativeCount

/-! ## 3. The explicit error input and the exact gap -/

/-- **The isolated error-term input.**  With the leading coefficient `δ` already
fixed by the tree density (in L34, `δ = 1/2`), the cumulative count must lie
within the Lagarias–Odlyzko envelope of the density-normalised main term.

This is exactly the content of `ChebotarevResidualInput` once `mainOf` is
unfolded; it is *not* supplied by a Dirichlet-density theorem. -/
def LeadingErrorBound (δ C cZ : ℝ) (x degree count liX liBeta0 : ℕ → ℝ) : Prop :=
  ∀ n, |count n - δ * (liX n - liBeta0 n)| ≤
    lagariasOdlyzkoError C cZ x degree n

/-- **`cheb` is exactly the explicit error bound around the density-normalised
main term.**  After the density theorem has fixed `δ = 1/2`, the residual field
contains no further counting content: it is the pointwise inequality isolated as
`LeadingErrorBound`. -/
theorem residual_iff_leadingError {C cZ δ : ℝ}
    {x degree count liX liBeta0 : ℕ → ℝ} (hδ : δ = 1 / 2) :
    ChebotarevResidualInput C cZ x degree count liX liBeta0 ↔
      0 < C ∧ 0 < cZ ∧
        LeadingErrorBound δ C cZ x degree count liX liBeta0 := by
  subst hδ
  constructor
  · rintro ⟨hC, hcZ, h⟩
    exact ⟨hC, hcZ, fun n => by simpa [mainOf, LeadingErrorBound] using h n⟩
  · rintro ⟨hC, hcZ, h⟩
    exact ⟨hC, hcZ, fun n => by simpa [mainOf, LeadingErrorBound] using h n⟩

/-- **The exact content of `EffectiveChebotarevStatement`.**  It is the range
condition, the positivity constants, and the explicit error bound
`LeadingErrorBound` around the density-normalised main term.  The standard
effective theorem is therefore *not* a consequence of Dirichlet density: the
error bound is a separate analytic input. -/
theorem effectiveStatement_iff_leadingError {K C cZ δ : ℝ}
    {x degree discLog count liX liBeta0 : ℕ → ℝ} (hδ : δ = 1 / 2) :
    EffectiveChebotarevStatement K C cZ x degree discLog count liX liBeta0 ↔
      0 < K ∧ EffectiveChebotarevRangeCondition K x discLog ∧
        0 < C ∧ 0 < cZ ∧
          LeadingErrorBound δ C cZ x degree count liX liBeta0 := by
  rw [effectiveChebotarevStatement_iff, residual_iff_leadingError hδ]
  tauto

/-- **Density plus the explicit error bound gives the effective statement.**
This is the exact reduction: the tree density fixes the coefficient, the range
is arithmetic, and the only remaining analytic input is `LeadingErrorBound`. -/
theorem effectiveStatement_of_density_and_error {K C cZ δ : ℝ}
    {x degree discLog count liX liBeta0 : ℕ → ℝ} (hδ : δ = 1 / 2)
    (hK : 0 < K) (hrange : EffectiveChebotarevRangeCondition K x discLog)
    (hC : 0 < C) (hcZ : 0 < cZ)
    (herror : LeadingErrorBound δ C cZ x degree count liX liBeta0) :
    EffectiveChebotarevStatement K C cZ x degree discLog count liX liBeta0 :=
  (effectiveStatement_iff_leadingError (K := K) (C := C) (cZ := cZ)
    (x := x) (degree := degree) (discLog := discLog) (count := count)
    (liX := liX) (liBeta0 := liBeta0) hδ).mpr
    ⟨hK, hrange, hC, hcZ, herror⟩

/-- **The residual for the actual cumulative count of a set.** -/
def ArithmeticChebotarevResidual {K : Type u} [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (C cZ : ℝ) (x degree : ℕ → ℝ) (liX liBeta0 : ℕ → ℝ) : Prop :=
  ChebotarevResidualInput C cZ x degree (arithmeticCount S x) liX liBeta0

/-- The actual-count residual is exactly the explicit error bound. -/
theorem arithmeticResidual_iff_leadingError {K : Type u} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} {C cZ : ℝ}
    {x degree liX liBeta0 : ℕ → ℝ} :
    ArithmeticChebotarevResidual S C cZ x degree liX liBeta0 ↔
      0 < C ∧ 0 < cZ ∧
        LeadingErrorBound (1 / 2) C cZ x degree (arithmeticCount S x)
          liX liBeta0 :=
  residual_iff_leadingError rfl

/-! ## 4. The density proposition alone cannot supply the error bound -/

/-- **There are count data for which the error inequality fails.**  With
`count = 2`, zero main term, `x = 1`, `degree = 1`, `C = cZ = 1`, the envelope is
`1`, while the residual would require `2 ≤ 1`. -/
theorem exists_failing_leadingError :
    ∃ (C cZ : ℝ) (x degree count liX liBeta0 : ℕ → ℝ),
      0 < C ∧ 0 < cZ ∧
        ¬ LeadingErrorBound (1 / 2) C cZ x degree count liX liBeta0 := by
  refine ⟨1, 1, (fun _ => 1), (fun _ => 1), (fun _ => 2), (fun _ => 0),
    (fun _ => 0), one_pos, one_pos, ?_⟩
  intro h
  have h0 := h 0
  norm_num [lagariasOdlyzkoError] at h0

/-- **No density proposition alone implies `cheb` for an arbitrary count.**
For *any* proposition `D` (in particular `TreeChebotarevAvailable K L`), there
are count/main/cutoff data for which `D` holds and `ChebotarevResidualInput`
fails.  Hence `cheb` is an additional input, not a consequence of density.

The `count` sequence in the L34 bundle is a free field
(`Cogentic.RandomizedL34ChebReduction` records this explicitly), so this is the
correct logical statement of the gap: density does not tie `count` to the
Frobenius set.  Even for the real cumulative count, Section 2 shows that density
does not determine the count at a finite cutoff. -/
theorem not_density_implies_residual (D : Prop) (hD : D) :
    ¬ (∀ (C cZ : ℝ) (x degree : ℕ → ℝ) (count liX liBeta0 : ℕ → ℝ),
        D → ChebotarevResidualInput C cZ x degree count liX liBeta0) := by
  rintro h
  obtain ⟨C, cZ, x, degree, count, liX, liBeta0, hC, hcZ, hfail⟩ :=
    exists_failing_leadingError
  have hres := h C cZ x degree count liX liBeta0 hD
  exact hfail ((residual_iff_leadingError (δ := 1 / 2) rfl).mp hres).2.2

section FrobeniusSummary

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- The same statement for the actual tree Chebotarev package, with its
interface discharged. -/
theorem treeChebotarev_not_imply_cheb {K L : Type u} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    ¬ (∀ (C cZ : ℝ) (x degree : ℕ → ℝ) (count liX liBeta0 : ℕ → ℝ),
        ChebotarevResidualInput C cZ x degree count liX liBeta0) := by
  intro h
  exact not_density_implies_residual (TreeChebotarevAvailable K L)
    (treeChebotarevAvailable K L)
    (fun C cZ x degree count liX liBeta0 _ => h C cZ x degree count liX liBeta0)

/-! ## 5. Summary -/

/-- **How far the tree Chebotarev theory gets, and the exact remaining gap.**

For a quadratic abelian extension `L/K` (the L34 setting `E = K(√γ)`):

* the tree density theorem gives `chebotarevSet {σ}` Dirichlet density
  `1 / [L:K] = 1/2`;
* this `1/2` is exactly the coefficient of `mainOf`;
* for the real cumulative count `arithmeticCount (chebotarevSet {σ}) x`, the L34
  effective statement is *equivalent* to the range condition plus the explicit
  error bound `LeadingErrorBound 1/2 ...`, i.e. to
  `|count n - ½(liX n - liBeta0 n)| ≤ lagariasOdlyzkoError C cZ x degree n`.

The last inequality is the isolated missing analytic input: it is the
Lagarias–Odlyzko effective Chebotarev estimate on the actual cumulative count.
Nothing in the tree package provides it. -/
theorem treeChebotarev_summary [IsMulCommutative Gal(L/K)]
    (hfin : Module.finrank K L = 2) (σ : Gal(L/K)) (liX liBeta0 : ℕ → ℝ) :
    (chebotarevSet {σ}).HasDirichletDensity (1 / Module.finrank K L) ∧
      mainOf liX liBeta0 =
        (fun n => (1 / Module.finrank K L : ℝ) * (liX n - liBeta0 n)) ∧
      (∀ (K' C cZ : ℝ) (x degree discLog : ℕ → ℝ),
        EffectiveChebotarevStatement K' C cZ x degree discLog
            (arithmeticCount (chebotarevSet {σ}) x) liX liBeta0 ↔
          0 < K' ∧ EffectiveChebotarevRangeCondition K' x discLog ∧
            0 < C ∧ 0 < cZ ∧
              LeadingErrorBound (1 / 2) C cZ x degree
                (arithmeticCount (chebotarevSet {σ}) x) liX liBeta0) := by
  refine ⟨(treeChebotarevAvailable K L).density_singleton_finrank σ,
    TreeChebotarevAvailable.mainOf_eq_density_mul hfin liX liBeta0, ?_⟩
  intro K' C cZ x degree discLog
  exact effectiveStatement_iff_leadingError rfl

end FrobeniusSummary

/-! ## Axiom audit -/

#check TreeChebotarevAvailable
#check TreeChebotarevAvailable.density_singleton_quadratic
#check cumulativeCount
#check arithmeticCount
#check LeadingErrorBound
#check residual_iff_leadingError
#check effectiveStatement_iff_leadingError
#check treeChebotarev_summary

#print axioms treeChebotarevAvailable
#print axioms tree_density_singleton_quadratic
#print axioms tree_density_frobeniusEqSet_finrank
#print axioms TreeChebotarevAvailable.density_singleton
#print axioms TreeChebotarevAvailable.density_singleton_finrank
#print axioms TreeChebotarevAvailable.density_frobeniusEqSet_finrank
#print axioms TreeChebotarevAvailable.density_singleton_quadratic
#print axioms TreeChebotarevAvailable.mainOf_eq_density_mul
#print axioms cumulativeCount_mono
#print axioms cumulativeCount_lt_of_subset_of_mem
#print axioms density_insert_and_count_lt
#print axioms frobenius_density_insert_and_count_lt
#print axioms residual_iff_leadingError
#print axioms effectiveStatement_iff_leadingError
#print axioms effectiveStatement_of_density_and_error
#print axioms arithmeticResidual_iff_leadingError
#print axioms exists_failing_leadingError
#print axioms not_density_implies_residual
#print axioms treeChebotarev_not_imply_cheb
#print axioms treeChebotarev_summary

end

end Cogentic.RandomizedL34ChebotarevTree
