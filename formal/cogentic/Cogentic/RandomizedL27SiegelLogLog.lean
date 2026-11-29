import Cogentic.RandomizedL27ClassNumberTree
import Cogentic.RandomizedL27LOneSiegel

/-!
# L27: the paper's log-log `L(1, χ)` input versus the constant Siegel residual

Paper-t3 only uses the classical input

`L(1, χ_D) ≫ 1 / log log |D|`  (under Dirichlet GRH),

whereas the compiled L27 block carries a *uniform constant* lower bound: the
residual `SiegelLowerResidual` (`RandomizedL27HurwitzDefined.lean`) stores a
single `l > 0` with `l ≤ L1 D` on every Frobenius discriminant, and
`kappa_le` uses it through `κ ≤ (classNumberFormulaConstant * l) * √θ`.

This file determines which of the two inputs the current L27 interface actually
needs.  The answer is the constant one, for a reason that does **not** depend on
the choice between a constant and a sequence:

* `SiegelLogLogLower L1` formalises the paper's shape with the denominator
  `log log (|D| + 3)`, which is positive for every integer `D` and bounded
  below by `log log 3` (so there is no `log 0` and no `log` of a number `≤ 1`).
* The constant form `SiegelLOneLower` implies `SiegelLogLogLower`, but not
  conversely: `logLogDecayModel D = 1 / log log (|D| + 3)` satisfies the log-log
  form and has no positive uniform lower bound
  (`logLogDecayModel_siegelLogLogLower`,
  `logLogDecayModel_not_siegelLOneLower`).  Hence the log-log input is
  *strictly weaker* than what `SiegelLowerResidual` stores, and in particular
  `SiegelLowerResidual logLogDecayModel` is uninhabited
  (`no_siegelLowerResidual_logLogDecayModel`).
* The L27 chain forces the constant form quantitatively.  From
  `κ ≤ (c₀ * l) * √θ` with `c₀ > 0` and `θ > 0` one gets the exact bound
  `l ≥ κ / (c₀ √θ)`, and since `l` lower-bounds `L1`, every Frobenius
  discriminant satisfies `L1 D ≥ κ / (c₀ √θ) > 0`
  (`assembly_forces_explicit_lower`, `assembly_forces_siegelLOneLowerAt`).
  The same computation applies to `Wave46L27DefinedInputs`
  (`wave46_forces_siegelLOneLowerAt`).
* Replacing the constant `l` by a sequence `l D` does not repair this: the
  budget `κ ≤ (c₀ * l D) * √θ` with the **fixed** constants `κ, θ` already
  forces `κ / (c₀ √θ) ≤ l D` for every `D`
  (`pointwise_budget_forces_uniform_sequence`), hence forces a uniform positive
  lower bound on `L1` (`pointwise_budget_forces_siegelLOneLower`).  The
  obstruction is the fixed Hasse-scale constant `κ`, not the constant `l`.
* At the trace level the same obstruction appears without any `l` at all.  If
  `L1 D ≥ c / log log (|D| + 3)`, the class-number formula gives only
  `H(-D) ≥ c₀ c √D / log log (|D| + 3)`, so the budget
  `κ ≤ c₀ (c / log log (|D| + 3)) √θ` is unsatisfiable for fixed `κ > 0`
  (`logLog_trace_budget_unsatisfiable`).

Consequently the paper's log-log input is **insufficient** for the current
formal L27 statement: a faithful restatement would have to let the Deuring
constant `κ` itself carry a `1 / log log` factor (as the paper's per-discriminant
counting does), which changes the L27 loss/ledger rather than leaving it
literally unchanged.  This file therefore proves the obstruction instead of
introducing a false uniform-constant hypothesis or weakening the loss.

No `sorry`, `admit`, `axiom`, or `native_decide` is used, and no class number,
curve count, `L`-value or loss is set to zero.
-/

namespace Cogentic.RandomizedL27SiegelLogLog

open Cogentic.RandomizedL27_1
open Cogentic.RandomizedL27Siegel
open Cogentic.RandomizedL27ClassNumberTree
open Cogentic.RandomizedL27HurwitzAssembly
open Cogentic.RandomizedL27HurwitzDefined
open Cogentic.RandomizedL27Hurwitz
open Cogentic.RandomizedL27LOneSiegel
open Cogentic.RandomizedPaperEndpointWave41

noncomputable section

/-! ## 1. The paper's log-log lower bound -/

/-- The logarithmic denominator `log log (|D| + 3)`.

The `+ 3` is the harmless shift that makes the denominator defined and positive
for every integer: `|D| + 3 ≥ 3 > e`, hence `log (|D| + 3) > 1` and
`log log (|D| + 3) > 0`.  Up to an absolute constant this is the paper's
`log log |D|`. -/
def logLogDenom (D : ℤ) : ℝ :=
  Real.log (Real.log (|(D : ℝ)| + 3))

/-- `log log 3 > 0`, because `1 < log 3` (`3 > e`). -/
theorem logLog_three_pos : 0 < Real.log (Real.log 3) := by
  have h1 : (1 : ℝ) < Real.log 3 := by
    have h := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
    simpa [Real.log_exp] using h
  exact Real.log_pos h1

/-- The shifted logarithmic denominator is positive for every integer `D`. -/
theorem logLogDenom_pos (D : ℤ) : 0 < logLogDenom D := by
  have h1 : (1 : ℝ) < Real.log 3 := by
    have h := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
    simpa [Real.log_exp] using h
  have hle : Real.log 3 ≤ Real.log (|(D : ℝ)| + 3) := by
    apply Real.log_le_log (by norm_num : (0 : ℝ) < 3)
    have hnonneg : (0 : ℝ) ≤ |(D : ℝ)| := abs_nonneg _
    linarith
  unfold logLogDenom
  exact Real.log_pos (lt_of_lt_of_le h1 hle)

/-- The log-log form of the paper's classical input, with the constant
exposed: `c / log log (|D| + 3) ≤ L(1, χ_D)` on every Frobenius
discriminant. -/
def SiegelLogLogLowerAt (L1 : ℤ → ℝ) (c : ℝ) : Prop :=
  0 < c ∧ ∀ D : ℤ, IsFrobeniusDiscriminant D →
    c / logLogDenom D ≤ L1 D

/-- **The paper's log-log input.**  There is an absolute `c > 0` with
`c / log log (|D| + 3) ≤ L(1, χ_D)` on every Frobenius discriminant.  This is
the shape `L(1, χ) ≫ 1 / log log |D|` of paper-t3 §3, with a harmless `+ 3`
inside the inner logarithm to keep it defined at small `D`. -/
def SiegelLogLogLower (L1 : ℤ → ℝ) : Prop :=
  ∃ c : ℝ, SiegelLogLogLowerAt L1 c

/-! ## 2. It is strictly weaker than the constant L27 input -/

/-- **The constant form implies the log-log form.**  Multiply the constant by
`log log 3`, the uniform lower bound on the denominator. -/
theorem siegelLOneLower_implies_siegelLogLogLower {L1 : ℤ → ℝ}
    (h : SiegelLOneLower L1) : SiegelLogLogLower L1 := by
  obtain ⟨c, hc, hbound⟩ := h
  refine ⟨c * Real.log (Real.log 3), mul_pos hc logLog_three_pos, ?_⟩
  intro D hD
  set M : ℝ := Real.log (Real.log 3) with hM
  have h3pos : (0 : ℝ) < Real.log 3 := by
    have h := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
    simp only [Real.log_exp] at h
    linarith
  have hMle : M ≤ logLogDenom D := by
    change Real.log (Real.log 3) ≤ Real.log (Real.log (|(D : ℝ)| + 3))
    exact Real.log_le_log h3pos
      (Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by
        have hnonneg : (0 : ℝ) ≤ |(D : ℝ)| := abs_nonneg _
        linarith))
  have hLpos : 0 < L1 D := lt_of_lt_of_le hc (hbound D hD)
  have h1 : c * M ≤ L1 D * M :=
    mul_le_mul_of_nonneg_right (hbound D hD) logLog_three_pos.le
  have h2 : L1 D * M ≤ L1 D * logLogDenom D :=
    mul_le_mul_of_nonneg_left hMle hLpos.le
  rw [div_le_iff₀ (logLogDenom_pos D)]
  exact h1.trans h2

/-- The model `1 / log log (|D| + 3)` of a genuinely log-log-decaying
`L`-value. -/
def logLogDecayModel (D : ℤ) : ℝ :=
  1 / logLogDenom D

/-- The model is positive on Frobenius discriminants. -/
theorem logLogDecayModel_pos {D : ℤ} (_hD : IsFrobeniusDiscriminant D) :
    0 < logLogDecayModel D :=
  one_div_pos.mpr (logLogDenom_pos D)

/-- **The model satisfies the paper's log-log input** with constant `1`. -/
theorem logLogDecayModel_siegelLogLogLower :
    SiegelLogLogLower logLogDecayModel := by
  refine ⟨1, one_pos, ?_⟩
  intro D _
  simp [logLogDecayModel]

/-- For every proposed positive lower bound `l` there is a Frobenius
discriminant whose logarithmic denominator exceeds `1 / l`.  The witnesses are
the discriminants `4p` (`isFrobeniusDiscriminant_four_mul`). -/
theorem exists_frobenius_logLogDenom_gt {l : ℝ} (_hl : 0 < l) :
    ∃ D : ℤ, IsFrobeniusDiscriminant D ∧ 1 / l < logLogDenom D := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (Real.exp (1 / l)))
  have hRpos : 0 < Real.exp (Real.exp (1 / l)) := Real.exp_pos _
  have hNposR : (0 : ℝ) < (N : ℝ) := lt_trans hRpos hN
  have hNpos : 0 < N := by exact_mod_cast hNposR
  have hlogNR : Real.log (Real.exp (Real.exp (1 / l))) < Real.log (N : ℝ) :=
    Real.log_lt_log hRpos hN
  rw [Real.log_exp] at hlogNR
  have hloglog : Real.log (Real.exp (1 / l)) < Real.log (Real.log (N : ℝ)) :=
    Real.log_lt_log (Real.exp_pos _) hlogNR
  rw [Real.log_exp] at hloglog
  refine ⟨4 * (N : ℤ), isFrobeniusDiscriminant_four_mul N hNpos, ?_⟩
  have hcast : (((4 * (N : ℤ) : ℤ)) : ℝ) = 4 * (N : ℝ) := by
    push_cast
    ring
  have habs : |(((4 * (N : ℤ) : ℤ)) : ℝ)| = 4 * (N : ℝ) := by
    rw [hcast, abs_of_nonneg]
    positivity
  have hlogNpos : 0 < Real.log (N : ℝ) := by
    have h1 : (1 : ℝ) < (N : ℝ) := by
      have hexp : (1 : ℝ) < Real.exp (Real.exp (1 / l)) :=
        Real.one_lt_exp_iff.mpr (Real.exp_pos _)
      linarith
    exact Real.log_pos h1
  have hle : (N : ℝ) ≤ 4 * (N : ℝ) + 3 := by nlinarith [hNposR]
  have hmono :
      Real.log (Real.log (N : ℝ)) ≤
        Real.log (Real.log (4 * (N : ℝ) + 3)) := by
    apply Real.log_le_log hlogNpos
    exact Real.log_le_log hNposR hle
  unfold logLogDenom
  rw [habs]
  exact lt_of_lt_of_le hloglog hmono

/-- **The model has no positive uniform lower bound.**  For every `l > 0` there
is a Frobenius discriminant at which the model is below `l`. -/
theorem logLogDecayModel_unbounded_below {l : ℝ} (hl : 0 < l) :
    ∃ D : ℤ, IsFrobeniusDiscriminant D ∧ logLogDecayModel D < l := by
  obtain ⟨D, hD, hgt⟩ := exists_frobenius_logLogDenom_gt hl
  refine ⟨D, hD, ?_⟩
  have h := one_div_lt_one_div_of_lt (one_div_pos.mpr hl) hgt
  unfold logLogDecayModel
  rwa [one_div_one_div] at h

/-- **The log-log input does not supply the constant L27 input.** -/
theorem logLogDecayModel_not_siegelLOneLower :
    ¬ SiegelLOneLower logLogDecayModel := by
  rintro ⟨c, hc, hbound⟩
  obtain ⟨D, hD, hlt⟩ := logLogDecayModel_unbounded_below hc
  exact (not_le_of_gt hlt) (hbound D hD)

/-- **The log-log form is strictly weaker than the constant form.** -/
theorem siegelLogLogLower_strictly_weaker :
    ∃ L1 : ℤ → ℝ, SiegelLogLogLower L1 ∧ ¬ SiegelLOneLower L1 :=
  ⟨logLogDecayModel, logLogDecayModel_siegelLogLogLower,
    logLogDecayModel_not_siegelLOneLower⟩

/-- **The L27 residual forces the constant form.**  `SiegelLowerResidual`
stores exactly the data of `SiegelLOneLower`. -/
theorem siegelLowerResidual_implies_siegelLOneLower {L1 : ℤ → ℝ}
    (R : SiegelLowerResidual L1) : SiegelLOneLower L1 :=
  ⟨R.l, R.l_pos, R.l_one_lower⟩

/-- The residual also implies the paper's log-log form (via the constant form). -/
theorem siegelLowerResidual_implies_siegelLogLogLower {L1 : ℤ → ℝ}
    (R : SiegelLowerResidual L1) : SiegelLogLogLower L1 :=
  siegelLOneLower_implies_siegelLogLogLower
    (siegelLowerResidual_implies_siegelLOneLower R)

/-- **The log-log input cannot inhabit the L27 residual** for a genuinely
log-log-decaying `L`-value: the model satisfies the paper's bound and no
`SiegelLowerResidual` exists for it. -/
theorem no_siegelLowerResidual_logLogDecayModel :
    SiegelLowerResidual logLogDecayModel → False := by
  intro R
  obtain ⟨D, hD, hlt⟩ := logLogDecayModel_unbounded_below R.l_pos
  exact (not_le_of_gt hlt) (R.l_one_lower D hD)

/-- **The log-log input does not imply the residual.** -/
theorem siegelLogLogLower_not_imp_siegelLowerResidual :
    ∃ L1 : ℤ → ℝ, SiegelLogLogLower L1 ∧ (SiegelLowerResidual L1 → False) :=
  ⟨logLogDecayModel, logLogDecayModel_siegelLogLogLower,
    no_siegelLowerResidual_logLogDecayModel⟩

/-! ## 3. The exact obstruction: `kappa_le` forces a uniform constant -/

/-- **The scalar content of `kappa_le`.**  If `κ ≤ (c₀ * l) * √θ` with
`c₀ > 0` and `θ > 0`, then `l ≥ κ / (c₀ √θ)`.  This is the exact quantitative
uniformity hidden in the L27 budget. -/
theorem kappa_le_uniform_lower {κ c₀ l θ : ℝ} (hc₀ : 0 < c₀) (hθ : 0 < θ)
    (h : κ ≤ (c₀ * l) * Real.sqrt θ) :
    κ / (c₀ * Real.sqrt θ) ≤ l := by
  have hs : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
  have hpos : 0 < c₀ * Real.sqrt θ := mul_pos hc₀ hs
  rw [div_le_iff₀ hpos]
  calc
    κ ≤ (c₀ * l) * Real.sqrt θ := h
    _ = l * (c₀ * Real.sqrt θ) := by ring

/-- **`L27HurwitzAssemblyInputs` forces an explicit uniform lower bound.**
Every Frobenius discriminant satisfies
`L1 D ≥ κ / (classNumberFormulaConstant * √θ)`, and the right-hand side is
positive.  In particular no log-log-decaying `L`-value can carry this
assembly. -/
theorem assembly_forces_explicit_lower {I : L27_1Inputs}
    (D : L27HurwitzAssemblyInputs I) :
    ∀ E : ℤ, IsFrobeniusDiscriminant E →
      I.κ / (classNumberFormulaConstant * Real.sqrt D.θ) ≤ D.L1 E := by
  intro E hE
  exact (kappa_le_uniform_lower classNumberFormulaConstant_pos D.θ_pos
    D.kappa_le).trans (D.l_one_lower E hE)

/-- The explicit uniform bound is positive (the numerator `κ` is positive). -/
theorem assembly_forces_pos_lower {I : L27_1Inputs}
    (D : L27HurwitzAssemblyInputs I) :
    0 < I.κ / (classNumberFormulaConstant * Real.sqrt D.θ) :=
  div_pos I.κ_pos
    (mul_pos classNumberFormulaConstant_pos (Real.sqrt_pos.mpr D.θ_pos))

/-- **`L27HurwitzAssemblyInputs` forces `SiegelLOneLower` at the explicit
constant `κ / (classNumberFormulaConstant * √θ)`.** -/
theorem assembly_forces_siegelLOneLowerAt {I : L27_1Inputs}
    (D : L27HurwitzAssemblyInputs I) :
    SiegelLOneLowerAt D.L1
      (I.κ / (classNumberFormulaConstant * Real.sqrt D.θ)) :=
  ⟨assembly_forces_pos_lower D, assembly_forces_explicit_lower D⟩

/-- The same assembly forces the qualitative constant form. -/
theorem assembly_forces_siegelLOneLower {I : L27_1Inputs}
    (D : L27HurwitzAssemblyInputs I) : SiegelLOneLower D.L1 :=
  ⟨D.l, D.l_pos, D.l_one_lower⟩

/-- **`Wave46L27DefinedInputs` forces the same explicit uniform lower bound.**
This is the compiled Wave-58 L27 block: the bound is
`κ / (classNumberFormulaConstant * √θ)` with `κ` and `θ` the fixed scalars of
the support record. -/
theorem wave46_forces_siegelLOneLowerAt {J : L27_1SupportInputs}
    (W : Wave46L27DefinedInputs J) :
    SiegelLOneLowerAt W.residuals.toHurwitzDefinedResiduals.L1
      (J.κ / (classNumberFormulaConstant * Real.sqrt W.θ)) := by
  refine ⟨?_, ?_⟩
  · exact div_pos J.κ_pos
      (mul_pos classNumberFormulaConstant_pos (Real.sqrt_pos.mpr W.θ_pos))
  · intro E hE
    exact (kappa_le_uniform_lower classNumberFormulaConstant_pos W.θ_pos
      W.kappa_le).trans (W.residuals.siegel.l_one_lower E hE)

/-- The Wave-46 block forces the qualitative constant form as well. -/
theorem wave46_forces_siegelLOneLower {J : L27_1SupportInputs}
    (W : Wave46L27DefinedInputs J) :
    SiegelLOneLower W.residuals.toHurwitzDefinedResiduals.L1 :=
  ⟨W.residuals.siegel.l, W.residuals.siegel.l_pos,
    W.residuals.siegel.l_one_lower⟩

/-! ## 4. A sequence `l D` does not remove the obstruction -/

/-- **A pointwise budget with a sequence `l D` still forces uniformity.**  With
the fixed Hasse-scale constant `κ` and the fixed fraction `θ`, the inequality
`κ ≤ (c₀ * l D) * √θ` at every `D` implies `l D ≥ κ / (c₀ √θ)` at every `D`.
Hence replacing the constant `l` by a sequence does not produce a genuinely
weaker interface. -/
theorem pointwise_budget_forces_uniform_sequence {κ c₀ θ : ℝ}
    (hc₀ : 0 < c₀) (hθ : 0 < θ) (l : ℤ → ℝ)
    (h : ∀ D : ℤ, κ ≤ (c₀ * l D) * Real.sqrt θ) :
    ∀ D : ℤ, κ / (c₀ * Real.sqrt θ) ≤ l D :=
  fun D => kappa_le_uniform_lower hc₀ hθ (h D)

/-- **The sequenced version still forces `SiegelLOneLowerAt`.**  If `l D`
lower-bounds `L1 D` and satisfies the pointwise budget, then `L1` has the
uniform positive lower bound `κ / (c₀ √θ)`. -/
theorem pointwise_budget_forces_siegelLOneLower {κ c₀ θ : ℝ}
    (hc₀ : 0 < c₀) (hθ : 0 < θ) (hκ : 0 < κ) {L1 l : ℤ → ℝ}
    (hbudget : ∀ D : ℤ, κ ≤ (c₀ * l D) * Real.sqrt θ)
    (hlower : ∀ D : ℤ, l D ≤ L1 D) :
    SiegelLOneLowerAt L1 (κ / (c₀ * Real.sqrt θ)) := by
  refine ⟨div_pos hκ (mul_pos hc₀ (Real.sqrt_pos.mpr hθ)), ?_⟩
  intro D _
  exact (pointwise_budget_forces_uniform_sequence hc₀ hθ l hbudget D).trans
    (hlower D)

/-! ## 5. The trace-level obstruction -/

/-- The class-number formula and the log-log `L`-bound give only the log-log
Hurwitz lower bound `H(-D) ≥ (c₀ c) √D / log log (|D| + 3)`, not a constant
times `√D`. -/
theorem hurwitzLogLogLower_of_classNumberFormula {hurwitz L1 : ℤ → ℝ} {c : ℝ}
    (hformula : HurwitzClassNumberFormulaLower hurwitz L1
      classNumberFormulaConstant)
    (hlower : ∀ D : ℤ, IsFrobeniusDiscriminant D →
      c / logLogDenom D ≤ L1 D) :
    ∀ D : ℤ, IsFrobeniusDiscriminant D →
      (classNumberFormulaConstant * c) * Real.sqrt (D : ℝ) / logLogDenom D ≤
        hurwitz D := by
  intro D hD
  have hsqrt : (0 : ℝ) ≤ Real.sqrt (D : ℝ) := Real.sqrt_nonneg _
  have hstep :
      classNumberFormulaConstant * (c / logLogDenom D) * Real.sqrt (D : ℝ) ≤
        classNumberFormulaConstant * L1 D * Real.sqrt (D : ℝ) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hlower D hD)
        classNumberFormulaConstant_pos.le) hsqrt
  have h := hstep.trans (hformula D hD)
  calc
    (classNumberFormulaConstant * c) * Real.sqrt (D : ℝ) / logLogDenom D =
        classNumberFormulaConstant * (c / logLogDenom D) *
          Real.sqrt (D : ℝ) := by ring
    _ ≤ hurwitz D := h

/-- **A fixed `κ > 0` cannot be met with a log-log budget.**  If a uniform
constant `A > 0` were enough, then `κ ≤ A / log log (|D| + 3)` would have to
hold at every Frobenius discriminant; but the denominator is unbounded. -/
theorem fixed_kappa_not_satisfiable_by_logLog {κ A : ℝ} (hκ : 0 < κ)
    (hA : 0 < A) :
    ¬ ∀ D : ℤ, IsFrobeniusDiscriminant D → κ ≤ A / logLogDenom D := by
  intro h
  obtain ⟨D, hD, hgt⟩ := exists_frobenius_logLogDenom_gt (div_pos hκ hA)
  have hgt' : A / κ < logLogDenom D := by
    rwa [one_div_div] at hgt
  have hAκ : A < κ * logLogDenom D := by
    rw [div_lt_iff₀ hκ] at hgt'
    simpa [mul_comm] using hgt'
  have hsmall : A / logLogDenom D < κ := by
    rw [div_lt_iff₀ (logLogDenom_pos D)]
    linarith
  exact (not_le_of_gt hsmall) (h D hD)

/-- **The paper's per-discriminant log-log trace budget is unsatisfiable for
fixed `κ > 0`.**  Taking the log-log lower bound through the class-number
formula, the budget the paper's input can certify is
`κ ≤ c₀ (c / log log (|D| + 3)) √θ`; this fails for large `D`.  Thus the
current L27 statement genuinely requires a constant (uniform in `D`) lower
bound, and the paper's input cannot supply it. -/
theorem logLog_trace_budget_unsatisfiable {κ c₀ c θ : ℝ} (hκ : 0 < κ)
    (hc₀ : 0 < c₀) (hc : 0 < c) (hθ : 0 < θ)
    (h : ∀ D : ℤ, IsFrobeniusDiscriminant D →
      κ ≤ c₀ * (c / logLogDenom D) * Real.sqrt θ) : False := by
  have hA : 0 < c₀ * c * Real.sqrt θ := by
    have hs : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
    positivity
  refine fixed_kappa_not_satisfiable_by_logLog hκ hA ?_
  intro D hD
  calc
    κ ≤ c₀ * (c / logLogDenom D) * Real.sqrt θ := h D hD
    _ = (c₀ * c * Real.sqrt θ) / logLogDenom D := by ring

/-- The Hurwitz model produced by a log-log `L`-bound through the class-number
formula: `√D / log log (|D| + 3)`. -/
def hurwitzLogLogModel (D : ℤ) : ℝ :=
  Real.sqrt (D : ℝ) / logLogDenom D

/-- **The log-log Hurwitz shape has no fixed Siegel constant.**  For every
`c > 0` the model `√D / log log (|D| + 3)` violates
`c √D ≤ H(-D)` at some Frobenius discriminant.  Hence the trace leaf
`HurwitzSiegelLowerTrace p hurwitz c` (a fixed `c`) cannot be obtained from the
paper's log-log input by the class-number formula. -/
theorem hurwitzLogLogModel_not_hurwitzSiegelLower {c : ℝ} (hc : 0 < c) :
    ¬ HurwitzSiegelLower hurwitzLogLogModel c := by
  intro h
  obtain ⟨D, hD, hgt⟩ := exists_frobenius_logLogDenom_gt hc
  have hDpos : 0 < D := isFrobeniusDiscriminant_pos hD
  have hsqrt : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hDpos)
  have h1 : (1 : ℝ) < c * logLogDenom D := by
    rw [div_lt_iff₀ hc] at hgt
    simpa [mul_comm] using hgt
  have hden : 0 < logLogDenom D := logLogDenom_pos D
  have hlt : hurwitzLogLogModel D < c * Real.sqrt (D : ℝ) := by
    unfold hurwitzLogLogModel
    rw [div_lt_iff₀ hden]
    have hmul := mul_lt_mul_of_pos_right h1 hsqrt
    nlinarith [hmul]
  exact (not_le_of_gt hlt) (h D hDpos)

/-! ## 6. Verdict -/

/-- **The paper's log-log input is insufficient for the current formal L27
statement.**  There is a model `L1` satisfying the paper's log-log bound for
which no `SiegelLowerResidual` exists, while every `SiegelLowerResidual` (and
every Wave-46 L27 block) yields a uniform positive lower bound.  A faithful
restatement therefore has to move the log-log loss into the Deuring constant
`κ`; it cannot be obtained by replacing `l` with a sequence at the present
interface. -/
theorem paper_logLog_input_insufficient_for_l27 :
    (∃ L1 : ℤ → ℝ, SiegelLogLogLower L1 ∧ (SiegelLowerResidual L1 → False)) ∧
      (∀ L1 : ℤ → ℝ, SiegelLowerResidual L1 → SiegelLOneLower L1) :=
  ⟨siegelLogLogLower_not_imp_siegelLowerResidual,
    fun _ R => siegelLowerResidual_implies_siegelLOneLower R⟩

end

end Cogentic.RandomizedL27SiegelLogLog
