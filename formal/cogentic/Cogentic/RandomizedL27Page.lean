import Cogentic.RandomizedL27SiegelTree
import Development.AutomorphicArithmetic.DedekindLFunctions.LandauTheorems.LandauNearest
import Development.AutomorphicArithmetic.DedekindLFunctions.LandauTheorems.LandauDichotomy
import Development.AutomorphicArithmetic.DedekindLFunctions.LandauTheorems.LandauPoleAsym
import Development.AutomorphicArithmetic.DedekindLFunctions.LandauTheorems.GchiGrowth
import Development.AutomorphicArithmetic.DedekindLFunctions.LandauTheorems.WindowHypOfRpow

/-!
# L27: what Landau's dichotomy and nearest-zero isolation do for `L(1, χ_D)`

This file tests the strongest zero-location input in the pinned `tree` package
against the value-level L27 leaf.  The two relevant theorems are

* `Deduction.landau_dichotomy` (`LandauTheorems/LandauDichotomy.lean`), and
* `Deduction.landau_nearest` (`LandauTheorems/LandauNearest.lean`).

Both are statements about a zero set `Z ⊆ ℂ`.  The first says that in a strip
`θ < re s < σ` the zeros either stay a positive distance away from `σ`, or
there is one real `β` isolated in a ball around `σ`.  The second says that if a
zero is closer than `D` to the line `re s = σ`, then on *some* vertical line
`re s = σ` there is a unique zero in a ball of radius at most `D`.  Neither
theorem mentions a value of an `L`-function, a conductor, or a derivative
bound.  The quantitative bounds in the surrounding files are upper bounds:

* `Deduction.landau_pole_asym` bounds the error in the Laurent expansion at a
  pole;
* `Deduction.Gchi_growth` gives `‖Gchi χ y‖ ≤ C y ^ 2` (an upper bound);
* `Deduction.windowHyp_of_rpow` converts an upper growth estimate into the
  `WindowHyp` input of the conditional zero-free theorem.

`LandauTheorems/ChBalance.lean` is a character-sum identity for a different
`ArithData`/`HostFacts` setup (`ch_balance`, `ASK`, `MAIN`, `De`); it is not a
statement about Dirichlet `L`-values at `1` and does not enter here.

The conclusions of this file are:

1. `landauDichotomyConclusion` records the exact dichotomy shape, and
   `exceptional_zero_unique_in_window` records the only "repulsion" it gives:
   at most one zero in the isolating ball.  There is no lower bound on the
   radius `r` uniform in the character, and no bound relating `r` or `1 - β` to
   `L(1, χ)`.
2. `zeroLocationShape_not_landauPage` proves that the *exact* dichotomy
   conclusion can hold while `LandauPageAlternative` fails.  The witness has
   one zero at `3/4` and the log-decay value model; the zero datum and the
   value datum are independent.
3. `no_uniform_value_of_scaleInvariant` isolates the general obstruction: any
   zero-location predicate invariant under multiplication of the function by a
   positive scalar cannot imply a uniform positive lower bound at `1`.  The
   zero set is unchanged by such a scaling, but the value at `1` is scaled.
4. `PageZeroToValueTransfer` is the exact missing zero-to-value lemma: a
   uniform zero-free strip of width `η` away from a single exceptional
   discriminant must be converted into a positive lower bound for `L1`.
   `landauPageAlternative_of_zeroTransfer` proves that this lemma, together
   with the uniform strip, gives `LandauPageAlternative`; positivity from the
   class-number formula then gives `SiegelLOneLower`.
5. `pageZeroToValueTransfer_not_general` proves that the transfer is *not* a
   consequence of zero-freeness alone: nonvanishing constant functions can have
   values at `1` tending to `0`.  Thus the missing input is genuinely
   `L`-function-specific (Euler product, functional equation, and uniform
   growth), not a hidden consequence of Landau's dichotomy.

No `sorry`, `admit`, `axiom`, or `native_decide` is used.
-/

open Complex MeasureTheory Set Filter Topology
open scoped Topology

open Cogentic.RandomizedL27LOneSiegel
open Cogentic.RandomizedL27SiegelTree
open Cogentic.RandomizedL27Siegel
open Cogentic.RandomizedL27ClassNumber

noncomputable section

namespace Cogentic.RandomizedL27Page

/-! ## 1. The exact dichotomy and its repulsion content -/

/-- The exact conclusion of `Deduction.landau_dichotomy`, packaged as a
predicate on the zero set.  The first branch is a gap around `σ` together with
a zero just outside it; the second is a single real exceptional zero `β`
isolated in a ball of radius `r ≤ σ - θ`. -/
def LandauDichotomyConclusion (Z : Set ℂ) (σ θ : ℝ) : Prop :=
  (∃ D : ℝ, D ≤ σ - θ ∧ (∀ w ∈ Z, w ∉ Metric.ball (σ : ℂ) D) ∧
      ∃ ρ₁ ∈ Z, σ - ρ₁.re < D) ∨
    (∃ β : ℝ, (β : ℂ) ∈ Z ∧ θ < β ∧ ∃ r : ℝ, σ - β < r ∧ r ≤ σ - θ ∧
      ∀ w ∈ Z, w ∈ Metric.ball (σ : ℂ) r → w = β)

/-- `Deduction.landau_dichotomy`, with the conclusion exposed as
`LandauDichotomyConclusion`. -/
theorem landauDichotomyConclusion_of_tree {Z : Set ℂ}
    (hiso : ∀ z : ℂ, 0 < z.re → ∀ᶠ w in 𝓝[≠] z, w ∉ Z)
    {σ θ : ℝ} (hle : ∀ ρ ∈ Z, ρ.re < σ) (hθ : 0 < θ) (hθσ : θ < σ)
    {ρ₀ : ℂ} (h₀ : ρ₀ ∈ Z) (hρ₀ : θ < ρ₀.re) :
    LandauDichotomyConclusion Z σ θ :=
  Deduction.landau_dichotomy hiso hle hθ hθσ h₀ hρ₀

/-- The exact nearest-zero isolation theorem of the tree.  A zero closer than
`D` to the line `re s = σ` produces a vertical line on which a *single* zero
lies in a ball of radius at most `D`. -/
theorem landauNearestIsolation_of_tree {Z : Set ℂ}
    (hiso : ∀ z : ℂ, 0 < z.re → ∀ᶠ w in 𝓝[≠] z, w ∉ Z)
    {σ D : ℝ} (hle : ∀ ρ ∈ Z, ρ.re < σ) (hD : D < σ)
    {ρ₁ : ℂ} (h₁ : ρ₁ ∈ Z) (hρ₁ : σ - ρ₁.re < D) :
    ∃ γ : ℝ, ∃ ρ ∈ Z, ∃ r : ℝ,
      ‖(σ : ℂ) + γ * I - ρ‖ < r ∧ r ≤ D ∧
        ∀ w ∈ Z, w ∈ Metric.ball ((σ : ℂ) + γ * I) r → w = ρ :=
  Deduction.landau_nearest hiso hle hD h₁ hρ₁

/-- The only repulsion statement contained in the dichotomy: once a ball is
known to contain the exceptional zero `β` and no other zero of `Z`, any two
zeros of `Z` in that ball coincide.  Note that `r` is existential; the theorem
does not produce a positive lower bound for `r`, nor a relation between `r` and
values of any `L`-function. -/
theorem exceptional_zero_unique_in_window {Z : Set ℂ} {σ β r : ℝ}
    (huniq : ∀ w ∈ Z, w ∈ Metric.ball (σ : ℂ) r → w = β) :
    ∀ w₁ ∈ Z, ∀ w₂ ∈ Z,
      w₁ ∈ Metric.ball (σ : ℂ) r → w₂ ∈ Metric.ball (σ : ℂ) r → w₁ = w₂ := by
  intro w₁ h₁ w₂ h₂ hb₁ hb₂
  rw [huniq w₁ h₁ hb₁, huniq w₂ h₂ hb₂]

/-- The exact repulsion radius contained in the dichotomy: every *other* zero
of `Z` is at distance at least `r` from the centre `z`.  The theorem says
nothing about a lower bound for `r` uniform in the family, and nothing about
the value at `1`. -/
theorem exceptional_zero_repels_others {Z : Set ℂ} {z β : ℂ} {r : ℝ}
    (huniq : ∀ w ∈ Z, w ∈ Metric.ball z r → w = β) :
    ∀ w ∈ Z, w ≠ β → r ≤ dist w z := by
  intro w hw hne
  by_contra hlt
  rw [not_le] at hlt
  exact hne (huniq w hw (by simpa [Metric.mem_ball] using hlt))

/-- The dichotomy with its repulsion content made explicit: either there is a
zero-free ball around `σ`, or the single real exceptional zero is separated
from every other zero by the same radius `r`. -/
theorem landauDichotomyConclusion_repels {Z : Set ℂ} {σ θ : ℝ}
    (h : LandauDichotomyConclusion Z σ θ) :
    (∃ D : ℝ, D ≤ σ - θ ∧ (∀ w ∈ Z, w ∉ Metric.ball (σ : ℂ) D) ∧
        ∃ ρ₁ ∈ Z, σ - ρ₁.re < D) ∨
      (∃ β : ℝ, (β : ℂ) ∈ Z ∧ θ < β ∧ ∃ r : ℝ, σ - β < r ∧ r ≤ σ - θ ∧
        ∀ w ∈ Z, w ≠ β → r ≤ dist w (σ : ℂ)) := by
  rcases h with hleft | hright
  · exact Or.inl hleft
  · obtain ⟨β, hβ, hθβ, r, hr, hrle, huniq⟩ := hright
    exact Or.inr ⟨β, hβ, hθβ, r, hr, hrle, exceptional_zero_repels_others huniq⟩

/-- The nearest-zero theorem with its repulsion content made explicit: the
nearest zero is separated from every other zero by `r`. -/
theorem landauNearestIsolation_repels {Z : Set ℂ}
    (hiso : ∀ z : ℂ, 0 < z.re → ∀ᶠ w in 𝓝[≠] z, w ∉ Z)
    {σ D : ℝ} (hle : ∀ ρ ∈ Z, ρ.re < σ) (hD : D < σ)
    {ρ₁ : ℂ} (h₁ : ρ₁ ∈ Z) (hρ₁ : σ - ρ₁.re < D) :
    ∃ γ : ℝ, ∃ ρ ∈ Z, ∃ r : ℝ,
      ‖(σ : ℂ) + γ * I - ρ‖ < r ∧ r ≤ D ∧
        ∀ w ∈ Z, w ≠ ρ → r ≤ dist w ((σ : ℂ) + γ * I) := by
  obtain ⟨γ, ρ, hρ, r, hr, hrD, huniq⟩ :=
    landauNearestIsolation_of_tree hiso hle hD h₁ hρ₁
  exact ⟨γ, ρ, hρ, r, hr, hrD, exceptional_zero_repels_others huniq⟩

/-! ## 2. Zero location does not determine a value at `1` -/

/-- `f` has exactly the zero set `Z`. -/
def HasZeroSet (f : ℂ → ℂ) (Z : Set ℂ) : Prop :=
  ∀ z : ℂ, f z = 0 ↔ z ∈ Z

/-- Multiplication by a nonzero constant preserves the zero set.  In
particular, the whole hypothesis and conclusion of Landau's dichotomy, being
statements about `Z`, are unchanged by this operation. -/
theorem hasZeroSet_const_mul {f : ℂ → ℂ} {Z : Set ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : HasZeroSet f Z) : HasZeroSet (fun s => c * f s) Z := by
  intro z
  constructor
  · intro hz
    rcases mul_eq_zero.mp hz with hcz | hfz
    · exact absurd hcz hc
    · exact (h z).mp hfz
  · intro hz
    exact mul_eq_zero.mpr (Or.inr ((h z).mpr hz))

/-- Two functions with the same zero set can have different values at `1`.
This is the elementary reason a zero-location theorem cannot by itself fix a
value. -/
theorem zeroSet_does_not_determine_value :
    ∃ f g : ℂ → ℂ,
      HasZeroSet f ∅ ∧ HasZeroSet g ∅ ∧ f 1 = 1 ∧ g 1 = (1 / 2 : ℂ) := by
  refine ⟨fun _ => 1, fun _ => (1 / 2 : ℂ), ?_, ?_, rfl, rfl⟩
  · intro z
    simp
  · intro z
    norm_num

/-- **A general obstruction.**  Let `P` be any property of functions invariant
under multiplication by positive real constants.  If some `f₀` satisfies `P`
and `f₀ 1 ≠ 0`, then `P` cannot imply a uniform positive lower bound for
`‖f 1‖`: scaling `f₀` changes the value at `1` without changing the property
`P`.  This is the abstract form of the failure of any zero-location-to-value
transfer. -/
theorem no_uniform_value_of_scaleInvariant
    (P : (ℂ → ℂ) → Prop) {f₀ : ℂ → ℂ}
    (hscale : ∀ (f : ℂ → ℂ) (c : ℝ), 0 < c → (P f ↔ P (fun s => (c : ℂ) * f s)))
    (hbase : P f₀) (hval : 0 < ‖f₀ 1‖) :
    ¬ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ f : ℂ → ℂ, P f → c₀ ≤ ‖f 1‖ := by
  rintro ⟨c₀, hc₀, hbound⟩
  let c : ℝ := c₀ / (2 * ‖f₀ 1‖)
  have hc : 0 < c := by
    unfold c
    positivity
  have hP : P (fun s : ℂ => (c : ℂ) * f₀ s) :=
    (hscale f₀ c hc).mp hbase
  have hb := hbound (fun s : ℂ => (c : ℂ) * f₀ s) hP
  have hnorm : ‖(fun s : ℂ => (c : ℂ) * f₀ s) 1‖ = c * ‖f₀ 1‖ := by
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  have hcv : c * ‖f₀ 1‖ = c₀ / 2 := by
    unfold c
    field_simp [hval.ne']
  rw [hnorm, hcv] at hb
  linarith

/-- The zero-free-above-`θ` predicate of the tree, restated locally.  (It is
definitionally `Cogentic.RandomizedL27SiegelTree.ZeroFreeAbove`.) -/
abbrev ZeroFreeAboveLocal (f : ℂ → ℂ) (θ : ℝ) : Prop :=
  ∀ s : ℂ, θ < s.re → f s ≠ 0

/-- Zero-freeness above `θ` is invariant under multiplication by a positive
constant. -/
theorem zeroFreeAboveLocal_const_mul {f : ℂ → ℂ} {θ : ℝ}
    (h : ZeroFreeAboveLocal f θ) {c : ℝ} (hc : 0 < c) :
    ZeroFreeAboveLocal (fun s => (c : ℂ) * f s) θ := by
  intro s hs hzero
  apply h s hs
  exact (mul_eq_zero.mp hzero).resolve_left (Complex.ofReal_ne_zero.mpr hc.ne')

/-- The reverse invariance, used to state the exact iff. -/
theorem zeroFreeAboveLocal_of_const_mul {f : ℂ → ℂ} {θ : ℝ} {c : ℝ}
    (_hc : 0 < c) (h : ZeroFreeAboveLocal (fun s => (c : ℂ) * f s) θ) :
    ZeroFreeAboveLocal f θ := by
  intro s hs hzero
  apply h s hs
  simp [hzero]

/-- Zero-freeness above `θ` is invariant under positive scaling, both ways. -/
theorem zeroFreeAboveLocal_const_mul_iff {f : ℂ → ℂ} {θ : ℝ} {c : ℝ} (hc : 0 < c) :
    ZeroFreeAboveLocal (fun s => (c : ℂ) * f s) θ ↔ ZeroFreeAboveLocal f θ :=
  ⟨zeroFreeAboveLocal_of_const_mul hc, fun h => zeroFreeAboveLocal_const_mul h hc⟩

/-- The constant function `1` is zero-free above every `θ`. -/
theorem zeroFreeAboveLocal_one (θ : ℝ) :
    ZeroFreeAboveLocal (fun _ : ℂ => (1 : ℂ)) θ := by
  intro s _ hzero
  exact one_ne_zero hzero

/-- **A fixed-width zero-free region gives no uniform positive lower bound.**
For every `θ`, zero-freeness above `θ` is compatible with values at `1` below
any prescribed positive constant.  This is the general form of
`Cogentic.RandomizedL27SiegelTree.fixedWidthZeroFree_insufficient`. -/
theorem zeroFreeAboveLocal_no_uniform_value (θ : ℝ) :
    ¬ ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ f : ℂ → ℂ, ZeroFreeAboveLocal f θ → c₀ ≤ ‖f 1‖ :=
  no_uniform_value_of_scaleInvariant (fun f => ZeroFreeAboveLocal f θ)
    (fun _f _c hc => (zeroFreeAboveLocal_const_mul_iff hc).symm)
    (zeroFreeAboveLocal_one θ) (by simp)

/-! ## 3. The exact dichotomy conclusion is compatible with failure of the Page alternative -/

/-- A concrete zero set satisfying the *exact* dichotomy conclusion: one zero
at `3/4`, with `σ = 1`, `θ = 1/2`.  The exceptional branch is instantiated by
`β = 3/4` and `r = 1/3`. -/
theorem landauDichotomyConclusion_witness :
    LandauDichotomyConclusion ({((3 : ℝ) / 4 : ℂ)} : Set ℂ) 1 (1 / 2) := by
  right
  refine ⟨(3 : ℝ) / 4, by norm_num, by norm_num, (1 : ℝ) / 3,
    by norm_num, by norm_num, ?_⟩
  intro w hw _
  simpa using hw

/-- The function `z - β` has the single zero `β`. -/
theorem hasZeroSet_sub_singleton (β : ℂ) :
    HasZeroSet (fun z => z - β) {β} := by
  intro z
  rw [sub_eq_zero]
  simp

/-- The exact dichotomy zero-location shape, as a predicate on functions:
the function has *some* zero set satisfying the dichotomy with `σ = 1`,
`θ = 1/2`. -/
def HasDichotomyZeroSet (f : ℂ → ℂ) : Prop :=
  ∃ Z : Set ℂ, HasZeroSet f Z ∧ LandauDichotomyConclusion Z 1 (1 / 2)

/-- The function `z - 3/4` realizes the dichotomy zero-location shape. -/
theorem hasDichotomyZeroSet_sub :
    HasDichotomyZeroSet (fun z => z - ((3 : ℝ) / 4 : ℂ)) :=
  ⟨_, hasZeroSet_sub_singleton _, landauDichotomyConclusion_witness⟩

/-- The dichotomy zero-location shape is invariant under positive scaling. -/
theorem hasDichotomyZeroSet_const_mul {f : ℂ → ℂ} (h : HasDichotomyZeroSet f)
    {c : ℝ} (hc : 0 < c) :
    HasDichotomyZeroSet (fun s => (c : ℂ) * f s) := by
  obtain ⟨Z, hZ, hD⟩ := h
  exact ⟨Z, hasZeroSet_const_mul (Complex.ofReal_ne_zero.mpr hc.ne') hZ, hD⟩

/-- The reverse direction of the scaling invariance. -/
theorem hasDichotomyZeroSet_of_const_mul {f : ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    (h : HasDichotomyZeroSet (fun s => (c : ℂ) * f s)) :
    HasDichotomyZeroSet f := by
  obtain ⟨Z, hZ, hD⟩ := h
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  refine ⟨Z, ?_, hD⟩
  intro z
  constructor
  · intro hz
    have hmul : (c : ℂ) * f z = 0 := by simp [hz]
    exact (hZ z).mp hmul
  · intro hz
    have hmul : (c : ℂ) * f z = 0 := (hZ z).mpr hz
    exact (mul_eq_zero.mp hmul).resolve_left hcC

/-- **The exact dichotomy shape gives no uniform value bound.**  Among all
functions whose zero set satisfies `LandauDichotomyConclusion` (with the same
`σ, θ`), the values at `1` can be made arbitrarily small by positive scaling.
Thus no value-level conclusion can be extracted from the dichotomy alone. -/
theorem dichotomyZeroSet_no_uniform_value :
    ¬ ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ f : ℂ → ℂ, HasDichotomyZeroSet f → c₀ ≤ ‖f 1‖ :=
  no_uniform_value_of_scaleInvariant HasDichotomyZeroSet
    (fun _f _c hc =>
      ⟨fun h => hasDichotomyZeroSet_const_mul h hc,
        fun h => hasDichotomyZeroSet_of_const_mul hc h⟩)
    hasDichotomyZeroSet_sub (by
      show 0 < ‖(fun z : ℂ => z - ((3 : ℝ) / 4 : ℂ)) 1‖
      norm_num)

/-- **The exact zero-location dichotomy does not imply the Page value
alternative.**  There is a zero set satisfying `LandauDichotomyConclusion`
while the value model has no uniform positive lower bound (and hence no
`LandauPageAlternative`, by `landauPage_iff_siegel_of_positive`).  The two
data are independent: the dichotomy sees only the zero set. -/
theorem zeroLocationShape_not_landauPage :
    ∃ (Z : Set ℂ) (L1 : ℤ → ℝ),
      LandauDichotomyConclusion Z 1 (1 / 2) ∧
        PointwiseLOnePositive L1 ∧ ¬ LandauPageAlternative L1 := by
  refine ⟨({((3 : ℝ) / 4 : ℂ)} : Set ℂ), logDecayModel,
    landauDichotomyConclusion_witness, fun D hD => logDecayModel_pos hD, ?_⟩
  intro hLP
  have hpos : PointwiseLOnePositive logDecayModel := fun D hD => logDecayModel_pos hD
  exact logDecayModel_not_constant
    ((landauPage_iff_siegel_of_positive (L1 := logDecayModel) hpos).mp hLP)

/-! ## 4. The exact missing zero-to-value transfer -/

/-- A uniform Page zero-free strip: away from the single discriminant `E`,
every function `Lfun D` is zero-free in the half-plane `re s > 1 - η`. -/
def UniformPageZeroFree (Lfun : ℤ → ℂ → ℂ) (E : ℤ) (η : ℝ) : Prop :=
  0 < η ∧ ∀ D : ℤ, IsFrobeniusDiscriminant D → D ≠ E →
    ∀ s : ℂ, 1 - η < s.re → Lfun D s ≠ 0

/-- **The exact missing lemma.**  A uniform zero-free strip of width `η` away
from `E`, together with the analytic structure of the genuine
`L`-functions, must yield a positive lower bound `c ≤ L1 D` for all other
Frobenius discriminants.  This is a value-level transfer, not a zero-location
statement: it is exactly the Hadamard-product/functional-equation step that
turns a zero-free region into a value bound.  The tree proves neither this
implication nor the uniform strip. -/
def PageZeroToValueTransfer
    (Lfun : ℤ → ℂ → ℂ) (L1 : ℤ → ℝ) (E : ℤ) (η c : ℝ) : Prop :=
  0 < η ∧ 0 < c ∧ ∀ D : ℤ, IsFrobeniusDiscriminant D → D ≠ E →
    (∀ s : ℂ, 1 - η < s.re → Lfun D s ≠ 0) → c ≤ L1 D

/-- The transfer plus the uniform zero-free strip gives the value-level Page
alternative. -/
theorem landauPageAlternative_of_zeroTransfer
    {Lfun : ℤ → ℂ → ℂ} {L1 : ℤ → ℝ} {E : ℤ} {η c : ℝ}
    (hE : IsFrobeniusDiscriminant E)
    (hZF : UniformPageZeroFree Lfun E η)
    (hT : PageZeroToValueTransfer Lfun L1 E η c) :
    LandauPageAlternative L1 := by
  obtain ⟨-, hzf⟩ := hZF
  obtain ⟨-, hc, hbound⟩ := hT
  refine ⟨c, hc, E, hE, ?_⟩
  intro D hD hDE
  exact hbound D hD hDE (hzf D hD hDE)

/-- The transfer, the uniform strip, and pointwise positivity give the
constant Siegel input. -/
theorem siegelLOneLower_of_zeroTransfer
    {Lfun : ℤ → ℂ → ℂ} {L1 : ℤ → ℝ} {E : ℤ} {η c : ℝ}
    (hE : IsFrobeniusDiscriminant E)
    (hZF : UniformPageZeroFree Lfun E η)
    (hT : PageZeroToValueTransfer Lfun L1 E η c)
    (hpos : PointwiseLOnePositive L1) :
    SiegelLOneLower L1 :=
  siegelLOneLower_of_landauPageAlternative
    (landauPageAlternative_of_zeroTransfer hE hZF hT) hpos

/-- The transfer, the uniform strip, and pointwise positivity give the
qualitative `NoExceptionalLOneSequence` form as well. -/
theorem noExceptionalLOneSequence_of_zeroTransfer
    {Lfun : ℤ → ℂ → ℂ} {L1 : ℤ → ℝ} {E : ℤ} {η c : ℝ}
    (hE : IsFrobeniusDiscriminant E)
    (hZF : UniformPageZeroFree Lfun E η)
    (hT : PageZeroToValueTransfer Lfun L1 E η c)
    (hpos : PointwiseLOnePositive L1) :
    NoExceptionalLOneSequence L1 :=
  noExceptional_of_siegelLOneLower hpos
    (siegelLOneLower_of_zeroTransfer hE hZF hT hpos)

/-- The transfer, the uniform strip, and the class-number formula give the
constant Siegel input.  Positivity is supplied by
`L1_pos_of_dirichletFormula`. -/
theorem siegelLOneLower_of_zeroTransfer_classNumberFormula
    {Lfun : ℤ → ℂ → ℂ} {classNumber L1 weight : ℤ → ℝ} {E : ℤ} {η c : ℝ}
    (hE : IsFrobeniusDiscriminant E)
    (hZF : UniformPageZeroFree Lfun E η)
    (hT : PageZeroToValueTransfer Lfun L1 E η c)
    (hformula : DirichletClassNumberFormula classNumber L1 weight)
    (hw : UnitWeightPositive weight)
    (hclass : OrderClassNumberPositive classNumber) :
    SiegelLOneLower L1 :=
  siegelLOneLower_of_landauPageAlternative_classNumberFormula
    hformula hw hclass
    (landauPageAlternative_of_zeroTransfer hE hZF hT)

/-! ## 5. The transfer is not a consequence of zero-freeness -/

/-- **`PageZeroToValueTransfer` is false for arbitrary zero-free families.**
Take every `Lfun D` to be the constant function `1` and let
`L1 D = 1 / (|D| + 1)`.  Every function is entire and nowhere zero, but the
values at `1` tend to `0` along the infinite Frobenius support, so no positive
constant `c` can satisfy the transfer. -/
theorem pageZeroToValueTransfer_not_general :
    ∃ (Lfun : ℤ → ℂ → ℂ) (L1 : ℤ → ℝ) (E : ℤ) (η : ℝ),
      0 < η ∧ UniformPageZeroFree Lfun E η ∧
        ∀ c : ℝ, ¬ PageZeroToValueTransfer Lfun L1 E η c := by
  refine ⟨fun _ _ => (1 : ℂ), fun D => 1 / (|(D : ℝ)| + 1), 0, (1 : ℝ) / 2,
    by norm_num, ?_, ?_⟩
  · refine ⟨by norm_num, ?_⟩
    intro D _ _ s _
    exact one_ne_zero
  · intro c hT
    obtain ⟨-, hc, hbound⟩ := hT
    obtain ⟨p, hp⟩ := exists_nat_gt (max (1 / c) 1)
    have hp1 : (1 : ℝ) < (p : ℝ) := lt_of_le_of_lt (le_max_right _ _) hp
    have hp0 : 0 < p := by exact_mod_cast (lt_trans zero_lt_one hp1)
    have hpdiv : 1 / c < (p : ℝ) := lt_of_le_of_lt (le_max_left _ _) hp
    have hD := isFrobeniusDiscriminant_four_mul p hp0
    have hne : 4 * (p : ℤ) ≠ 0 := by
      have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp0
      have : (0 : ℤ) < 4 * (p : ℤ) := by nlinarith
      exact ne_of_gt this
    have hle := hbound (4 * (p : ℤ)) hD hne (fun _ _ => one_ne_zero)
    have hdenpos : (0 : ℝ) < 4 * (p : ℝ) + 1 := by positivity
    have hcp : (1 : ℝ) < (p : ℝ) * c := (div_lt_iff₀ hc).mp hpdiv
    have hcbig : (1 : ℝ) < c * (4 * (p : ℝ) + 1) := by nlinarith [hc]
    have hsmall : 1 / (4 * (p : ℝ) + 1) < c := by
      rw [div_lt_iff₀ hdenpos]
      nlinarith [hcbig]
    have hLD : (fun D : ℤ => 1 / (|(D : ℝ)| + 1)) (4 * (p : ℤ)) =
        1 / (4 * (p : ℝ) + 1) := by
      change 1 / (|(((4 * (p : ℤ) : ℤ) : ℝ))| + 1) = 1 / (4 * (p : ℝ) + 1)
      rw [cast_four_mul]
      have hpos : (0 : ℝ) < 4 * (p : ℝ) := by positivity
      rw [abs_of_pos hpos]
    rw [hLD] at hle
    exact not_lt_of_ge hle hsmall

/-! ## 6. Restatements of the surrounding analytic inputs -/

/-- `Deduction.Gchi_growth`: an *upper* growth bound, not a lower bound for an
`L`-value at `1`. -/
theorem tree_Gchi_growth {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y → ‖Deduction.Gchi χ y‖ ≤ C * y ^ 2 :=
  Deduction.Gchi_growth χ

/-- `Deduction.windowHyp_of_rpow`: an upper pointwise growth estimate on a
window implies the `WindowHyp` hypothesis of the conditional zero-free theorem.
It supplies no value bound. -/
theorem tree_windowHyp_of_rpow (F : Deduction.CharFamily) {θ δ C : ℝ} (hδ : 0 < δ)
    (h : ∀ Y₀ : ℝ, ∃ Y : ℝ, Y₀ ≤ Y ∧
      ∀ y ∈ Set.Icc Y (Y ^ (1 + δ)), Deduction.Gm F y ≤ C * y ^ θ) :
    Deduction.WindowHyp F θ δ :=
  Deduction.windowHyp_of_rpow F hδ h

/-! ## Axiom audit -/

#print axioms landauDichotomyConclusion_of_tree
#print axioms landauNearestIsolation_of_tree
#print axioms exceptional_zero_unique_in_window
#print axioms exceptional_zero_repels_others
#print axioms landauDichotomyConclusion_repels
#print axioms landauNearestIsolation_repels
#print axioms hasZeroSet_const_mul
#print axioms zeroSet_does_not_determine_value
#print axioms no_uniform_value_of_scaleInvariant
#print axioms zeroFreeAboveLocal_no_uniform_value
#print axioms landauDichotomyConclusion_witness
#print axioms dichotomyZeroSet_no_uniform_value
#print axioms zeroLocationShape_not_landauPage
#print axioms landauPageAlternative_of_zeroTransfer
#print axioms siegelLOneLower_of_zeroTransfer
#print axioms noExceptionalLOneSequence_of_zeroTransfer
#print axioms siegelLOneLower_of_zeroTransfer_classNumberFormula
#print axioms pageZeroToValueTransfer_not_general
#print axioms tree_Gchi_growth
#print axioms tree_windowHyp_of_rpow

end RandomizedL27Page

end Cogentic

end
