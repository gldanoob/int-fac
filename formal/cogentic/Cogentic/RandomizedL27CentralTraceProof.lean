import Cogentic.RandomizedL27HurwitzDerived

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# Wave 60: the central-trace residual, reduced to an integrality budget

The Wave-60 L27 block `Cogentic.RandomizedL27HurwitzDerived.Wave60L27Inputs`
still carries the geometric residual

`central_trace : CentralTraceWindow C.p C.smooth (wave60Theta C.toSupport R)`

i.e. `t² ≤ (4 - θ)p` for every stage-one-smooth order, where
`t = p + 1 - j` is the Frobenius trace and

`θ = wave60Theta J R = (J.κ / (classNumberFormulaConstant * R.siegel.l))²`.

`Cogentic.RandomizedL27Scale.hasseBound_not_imply_hurwitzDiscriminantScale`
shows that `HasseBound` alone does not force the window, using the non-prime
witness `p = 4`, `j = 9` which sits exactly on the Hasse endpoint.  The present
file settles the question for the Wave-60 data, where `p` is *prime*.

## The integrality gain

For prime `p`, a realised order with `orderCount n j ≠ 0` has
`|t| ≤ 2√p` by Hasse, i.e. `t² ≤ 4p`.  But `t² = 4p` would force
`p = (t/2)²`, a perfect square, which no prime is.  Hence

`traceDisc p t = 4p - t²` is a *positive* integer on smooth orders
(`traceDisc_pos_of_hasseBound`), so `t² ≤ 4p - 1`.

Consequently, if the budget condition `θ · p ≤ 1` holds, then

`t² ≤ 4p - 1 ≤ 4p - θp = (4 - θ)p`,

which is exactly the central window.  Thus the analytic input needed on top of
the Hasse interval is not the window itself but the much smaller scalar budget
`θ p ≤ 1` (`centralTraceWindow_of_hasseBound_theta_mul_le_one`).  The exact
pointwise form is the identity
`InCentralWindow p θ n j ↔ θ p ≤ traceDisc p t`
(`centralWindow_iff_theta_mul_le_traceDisc`), of which `θ p ≤ 1` is the uniform
worst case supplied by integrality.

## Why the threshold cannot be dropped

`wave60Theta J R` depends only on `J.κ` and `R.siegel.l`; it is a fixed positive
real, while `1/p` shrinks with `p`.  Its defining formula attains every positive
value (`exists_wave60Theta_formula_value`), and for the prime `p = 5` the value
`θ = 1` already exceeds `1/p` and the window fails even though `HasseBound`
holds, `p` is prime, and `traceDisc` is a positive integer
(`thetaMulP_counterexample`).  Hence `central_trace` at `wave60Theta` is **not**
recoverable from Hasse + primality + integrality + smoothness alone, and the
budget `θ p ≤ 1` is a genuine additional condition
(`not_hasseBound_imp_centralTraceWindow_wave60Theta_form`).

## The reduced record

`Wave60TraceBudget C` is `Wave60L27Inputs C` with `central_trace` replaced by
`theta_budget : ∀ n, wave60Theta C.toSupport residuals * (C.p n) ≤ 1`.  The
window is derived from the budget (`Wave60TraceBudget.centralTraceWindow`), and
`toWave60L27Inputs` reconstructs the Wave-60 block with no loss
(`toWave60L27Inputs_loss`).  `PaperResidualFor60Trace` is the corresponding
combined record, transported to `PaperResidualFor60` and to
`FullyDischargedInputs`; the Wave-60 endpoint is re-derived from it.

No `sorry`, `admit`, `axiom`, `native_decide`, zero count, zero class number or
zero loss is used.
-/

namespace Cogentic.RandomizedL27CentralTraceProof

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
open Cogentic.RandomizedL27ClassNumberFormula
open Cogentic.RandomizedL27ClassNumberTree
open Cogentic.RandomizedL27ConductorTree
open Cogentic.RandomizedL27Deuring
open Cogentic.RandomizedL27Fiber
open Cogentic.RandomizedL27GcdModel
open Cogentic.RandomizedL27Hasse
open Cogentic.RandomizedL27Hurwitz
open Cogentic.RandomizedL27HurwitzAssembly
open Cogentic.RandomizedL27HurwitzArithmetic
open Cogentic.RandomizedL27HurwitzDefined
open Cogentic.RandomizedL27KappaBudget
open Cogentic.RandomizedL27KillData
open Cogentic.RandomizedL27KillLaw
open Cogentic.RandomizedL27KillBudgetFinish
open Cogentic.RandomizedL27OrderConductor
open Cogentic.RandomizedL27OrderPic
open Cogentic.RandomizedL27OrderResidue
open Cogentic.RandomizedL27OrderZeta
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
open Cogentic.RandomizedL34AbelianCheb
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
open Cogentic.RandomizedL34EffectiveChebotarev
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
open Cogentic.RandomizedPaperEndpointWave55
open Cogentic.RandomizedPaperEndpointWave57
open Cogentic.RandomizedPaperEndpointWave58
open Cogentic.RandomizedPaperLeafStatements
open Cogentic.RandomizedPreprocessing
open Cogentic.RandomizedSerializedDriver
open Cogentic.RandomizedUniversalSchedule
open Cogentic.RandomizedWave17Audit
open Cogentic.RandomizedL34NoZeroFree
open Cogentic.RandomizedL30DeadFields
open Cogentic.RandomizedL27HurwitzDead
open Cogentic.RandomizedL27HurwitzDerived

universe u v

noncomputable section

/-! ## 1. Integrality of the Frobenius discriminant -/

/-- **`traceDisc` is a positive integer on realised orders.**  Hasse gives
`t² ≤ 4p`; equality `t² = 4p` would exhibit the prime `p` as a perfect square,
which is impossible.  Hence `4p - t² > 0`. -/
theorem traceDisc_pos_of_hasseBound {p : ℕ → ℕ} {orderCount : ℕ → ℕ → ℕ}
    (hhasse : HasseBound p orderCount) (hp : ∀ n, (p n).Prime)
    {n j : ℕ} (hne : orderCount n j ≠ 0) :
    0 < traceDisc (p n) (hasseTrace (p n) j) := by
  have hbound := hhasse n j hne
  set t : ℤ := hasseTrace (p n) j with ht
  have htR : (t : ℝ) = (p n : ℝ) + 1 - (j : ℝ) := by
    simp [t, hasseTrace]
  have hneg : (t : ℝ) = -((j : ℝ) - ((p n : ℝ) + 1)) := by
    rw [htR]; ring
  have habs : |(t : ℝ)| ≤ 2 * Real.sqrt (p n) := by
    rw [hneg, abs_neg]; exact hbound
  have hsqR : (t : ℝ) ^ 2 ≤ 4 * (p n : ℝ) := by
    have h2 : (t : ℝ) ^ 2 ≤ (2 * Real.sqrt (p n)) ^ 2 := by
      rw [sq_le_sq]
      calc |(t : ℝ)| ≤ 2 * Real.sqrt (p n) := habs
        _ = |2 * Real.sqrt (p n)| := (abs_of_nonneg (by positivity)).symm
    have h3 : (2 * Real.sqrt (p n)) ^ 2 = 4 * (p n : ℝ) := by
      have hsp : Real.sqrt (p n) * Real.sqrt (p n) = (p n : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      nlinarith
    linarith
  have hsqZ : t ^ 2 ≤ 4 * (p n : ℤ) := by
    have hcast : ((t ^ 2 : ℤ) : ℝ) ≤ ((4 * (p n : ℤ) : ℤ) : ℝ) := by
      push_cast
      exact hsqR
    exact_mod_cast hcast
  unfold traceDisc
  by_contra h
  push Not at h
  have hge : 4 * (p n : ℤ) ≤ t ^ 2 := by linarith
  have heq : t ^ 2 = 4 * (p n : ℤ) := le_antisymm hsqZ hge
  -- `t² = 4p` forces `p` to be a perfect square.
  have hz : ((t.natAbs ^ 2 : ℕ) : ℤ) = 4 * (p n : ℤ) := by
    rw [Nat.cast_pow, Int.natAbs_sq, heq]
  have hnat : t.natAbs ^ 2 = 4 * (p n) := by exact_mod_cast hz
  have hdvd : 2 ∣ t.natAbs := by
    apply Nat.Prime.dvd_of_dvd_pow Nat.prime_two
    rw [hnat]
    exact ⟨2 * (p n), by ring⟩
  obtain ⟨s, hs⟩ := hdvd
  have hs2 : s ^ 2 = p n := by
    have h4 : (2 * s) ^ 2 = 4 * (p n) := by rw [← hs]; exact hnat
    nlinarith
  have hcon := (hp n).pow_eq_iff (a := s) (k := 2) |>.mp hs2
  norm_num at hcon

/-- The integral form of the positivity: `t² ≤ 4p - 1` on realised orders. -/
theorem hasseTrace_sq_le_four_p_sub_one {p : ℕ → ℕ}
    {orderCount : ℕ → ℕ → ℕ} (hhasse : HasseBound p orderCount)
    (hp : ∀ n, (p n).Prime) {n j : ℕ} (hne : orderCount n j ≠ 0) :
    (hasseTrace (p n) j) ^ 2 ≤ 4 * (p n : ℤ) - 1 := by
  have hpos := traceDisc_pos_of_hasseBound hhasse hp hne
  unfold traceDisc at hpos
  omega

/-! ## 2. The window from the scalar budget `θ p ≤ 1` -/

/-- **Pointwise central window from a positive trace discriminant.**  If
`traceDisc p t > 0` (so `t² ≤ 4p - 1`) and the budget condition `θ p ≤ 1` holds,
then `t² ≤ (4 - θ)p`. -/
theorem inCentralWindow_of_traceDisc_pos_theta_mul_le_one {p : ℕ → ℕ} {θ : ℝ}
    {n j : ℕ} (hpos : 0 < traceDisc (p n) (hasseTrace (p n) j))
    (hθp : θ * (p n : ℝ) ≤ 1) :
    InCentralWindow p θ n j := by
  unfold InCentralWindow
  have hz : (hasseTrace (p n) j) ^ 2 ≤ 4 * (p n : ℤ) - 1 := by
    unfold traceDisc at hpos
    omega
  have hle : ((hasseTrace (p n) j : ℤ) : ℝ) ^ 2 ≤ 4 * (p n : ℝ) - 1 := by
    have hcast : (((hasseTrace (p n) j) ^ 2 : ℤ) : ℝ) ≤
        ((4 * (p n : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast hz
    push_cast at hcast
    linarith
  have htarget : (4 - θ) * (p n : ℝ) = 4 * (p n : ℝ) - θ * (p n : ℝ) := by ring
  linarith

/-- **The central window from `HasseBound`, primality and `θ p ≤ 1`.**

The `θ p ≤ 1` budget is the only scalar input; Hasse's interval, the primality
of `p`, and the smoothness realisation of the order supply the integrality of
`traceDisc`. -/
theorem centralTraceWindow_of_hasseBound_theta_mul_le_one
    {p : ℕ → ℕ} {orderCount : ℕ → ℕ → ℕ} {smooth : ℕ → ℕ → Bool} {θ : ℝ}
    (hhasse : HasseBound p orderCount) (hp : ∀ n, (p n).Prime)
    (hreal : ∀ n j, smooth n j = true → orderCount n j ≠ 0)
    (hbudget : ∀ n, θ * (p n : ℝ) ≤ 1) :
    CentralTraceWindow p smooth θ := by
  intro n j hs
  exact inCentralWindow_of_traceDisc_pos_theta_mul_le_one
    (traceDisc_pos_of_hasseBound hhasse hp (hreal n j hs)) (hbudget n)

/-- **The `1/p` form of the threshold.**  If `θ ≤ 1/p` for every `n`, the
central window holds.  This is the sufficient condition named in the task. -/
theorem centralTraceWindow_of_hasseBound_theta_le_inv
    {p : ℕ → ℕ} {orderCount : ℕ → ℕ → ℕ} {smooth : ℕ → ℕ → Bool} {θ : ℝ}
    (hhasse : HasseBound p orderCount) (hp : ∀ n, (p n).Prime)
    (hp_pos : ∀ n, (0 : ℝ) < (p n : ℝ))
    (hreal : ∀ n j, smooth n j = true → orderCount n j ≠ 0)
    (hθ : ∀ n, θ ≤ 1 / (p n : ℝ)) :
    CentralTraceWindow p smooth θ := by
  refine centralTraceWindow_of_hasseBound_theta_mul_le_one hhasse hp hreal ?_
  intro n
  calc θ * (p n : ℝ) ≤ (1 / (p n : ℝ)) * (p n : ℝ) :=
        mul_le_mul_of_nonneg_right (hθ n) (hp_pos n).le
    _ = 1 := by
        rw [one_div, inv_mul_cancel₀ (hp_pos n).ne']

/-- **The exact pointwise condition.**  For a fixed trace, the central window is
equivalent to `θ p ≤ traceDisc p t`.  The uniform budget `θ p ≤ 1` of the
previous theorem is the worst case allowed by integrality. -/
theorem centralWindow_iff_theta_mul_le_traceDisc {p : ℕ → ℕ} {θ : ℝ} {n j : ℕ} :
    InCentralWindow p θ n j ↔
      θ * (p n : ℝ) ≤ (traceDisc (p n) (hasseTrace (p n) j) : ℝ) := by
  unfold InCentralWindow
  have hcast : ((traceDisc (p n) (hasseTrace (p n) j) : ℤ) : ℝ) =
      4 * (p n : ℝ) - ((hasseTrace (p n) j : ℝ)) ^ 2 := by
    unfold traceDisc
    push_cast
    ring
  rw [hcast]
  constructor <;> intro h <;> linarith

/-! ## 3. The threshold is not automatic for `wave60Theta` -/

/-- `wave60Theta` is the value of the scalar formula
`(κ / (classNumberFormulaConstant · l))²`. -/
theorem wave60Theta_eq_scalar (J : L27_1SupportInputs) (R : OrderPicTreeResiduals) :
    wave60Theta J R =
      (J.κ / (classNumberFormulaConstant * R.siegel.l)) ^ 2 := rfl

/-- The defining formula of `wave60Theta` attains every positive value: it is a
free scalar independent of `p`, `y`, or the curve data. -/
theorem exists_wave60Theta_formula_value (T : ℝ) (hT : 0 < T) :
    ∃ κ l : ℝ, 0 < κ ∧ 0 < l ∧
      (κ / (classNumberFormulaConstant * l)) ^ 2 = T := by
  refine ⟨Real.sqrt T * classNumberFormulaConstant, 1, ?_, one_pos, ?_⟩
  · exact mul_pos (Real.sqrt_pos.mpr hT) classNumberFormulaConstant_pos
  · have hc : classNumberFormulaConstant ≠ 0 := classNumberFormulaConstant_pos.ne'
    field_simp
    rw [Real.sq_sqrt hT.le]

/-- For a prime target the value `θ = 1` already exceeds the threshold `1/p`
(`p = 5`); this value is of the `wave60Theta` form (`κ = c`, `l = 1`). -/
theorem wave60Theta_formula_exceeds_inv_p :
    ∃ (κ l : ℝ) (p : ℕ), 0 < κ ∧ 0 < l ∧ p.Prime ∧
      1 < (κ / (classNumberFormulaConstant * l)) ^ 2 * (p : ℝ) := by
  refine ⟨classNumberFormulaConstant, 1, 5, classNumberFormulaConstant_pos,
    one_pos, by norm_num, ?_⟩
  have hc : classNumberFormulaConstant ≠ 0 := classNumberFormulaConstant_pos.ne'
  field_simp
  norm_num

/-- **Hasse + primality + integrality + smoothness do not give the window at
`θ = 1`.**  The prime `p = 5` and the smooth order `j = 2` realise the trace
`t = 4` with `t² = 16 > 15 = 3p`, while `traceDisc 5 (4) = 4 > 0`.  This is the
prime-target analogue of `hasseBound_not_imply_hurwitzDiscriminantScale`
(whose witness `p = 4` is not prime). -/
theorem thetaMulP_counterexample :
    ∃ (p : ℕ → ℕ) (orderCount : ℕ → ℕ → ℕ) (smooth : ℕ → ℕ → Bool),
      (∀ n, (p n).Prime) ∧ HasseBound p orderCount ∧
      (∀ n j, smooth n j = true → orderCount n j ≠ 0) ∧
      0 < traceDisc 5 (hasseTrace 5 2) ∧
      ¬ CentralTraceWindow p smooth 1 := by
  refine ⟨fun _ => 5, fun _ j => if j = 2 then 1 else 0,
    fun _ j => if j = 2 then true else false, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; norm_num
  · intro n j hj
    by_cases h : j = 2
    · subst j
      norm_num
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num),
        Real.sqrt_nonneg (5 : ℝ)]
    · simp [h] at hj
  · intro n j hs
    by_cases h : j = 2
    · subst j; norm_num
    · simp [h] at hs
  · norm_num [traceDisc, hasseTrace]
  · intro h
    have h2 := h 0 2 (by simp)
    unfold InCentralWindow at h2
    norm_num [hasseTrace] at h2

/-- **The window at a `wave60Theta`-shaped scalar is not a consequence of the
Hasse input.**  There is no proof of `CentralTraceWindow p smooth θ` from
primality, `HasseBound`, smoothness realisation, and the mere fact that `θ` is
of the form `(κ / (c · l))²`.  This is the precise sense in which the Wave-60
`central_trace` field is not derivable from the Hasse interval and integrality
alone: the scalar budget `θ p ≤ 1` is genuinely additional. -/
theorem not_hasseBound_imp_centralTraceWindow_wave60Theta_form :
    ¬ ∀ (θ : ℝ) (p : ℕ → ℕ) (orderCount : ℕ → ℕ → ℕ) (smooth : ℕ → ℕ → Bool),
      (∀ n, (p n).Prime) → HasseBound p orderCount →
      (∀ n j, smooth n j = true → orderCount n j ≠ 0) →
      (∃ κ l : ℝ, 0 < κ ∧ 0 < l ∧
        θ = (κ / (classNumberFormulaConstant * l)) ^ 2) →
      CentralTraceWindow p smooth θ := by
  intro h
  have hdata := thetaMulP_counterexample
  obtain ⟨p, orderCount, smooth, hprime, hhasse, hreal, -, hnot⟩ := hdata
  have hform : ∃ κ l : ℝ, 0 < κ ∧ 0 < l ∧
      (1 : ℝ) = (κ / (classNumberFormulaConstant * l)) ^ 2 := by
    refine ⟨classNumberFormulaConstant, 1, classNumberFormulaConstant_pos,
      one_pos, ?_⟩
    rw [mul_one, div_self classNumberFormulaConstant_pos.ne', one_pow]
  exact hnot (h 1 p orderCount smooth hprime hhasse hreal hform)

/-! ## 4. The Wave-60 block with the budget replacing `central_trace` -/

/-- **The Wave-60 L27 block with `central_trace` replaced by the scalar budget
`θ p ≤ 1`.**  Every other field is verbatim; the window is derived in
`centralTraceWindow`. -/
structure Wave60TraceBudget (C : L27_1HasseCore) where
  /-- The gcd-exit probability is the concrete singular-curve fraction. -/
  gcdFailCount : ∀ n, C.gcdFail n = singularCurveFraction C.p n
  /-- Number of curves in the no-factor event. -/
  noFac : ℕ → ℕ
  /-- The no-factor probability is the no-factor curve fraction. -/
  noFac_eq : ∀ n, 1 - C.success n =
    (noFac n : ℝ) / (singularCurveTotal C.p n : ℝ)
  /-- Every singular curve produces no factor. -/
  bad_le_noFac : ∀ n, singularCurveCount C.p n ≤ noFac n
  /-- The log-free full-kill point mass is contained in the success mass. -/
  fullKill : FullKillSupportMass C.toSupport
  /-- The stage-one cutoff satisfies `e ≤ y`. -/
  cutoff : StageOneCutoffExpOne C.y
  /-- The decomposed class-number residuals. -/
  residuals : OrderPicTreeResiduals
  /-- **The scalar budget replacing the central window**: `θ p ≤ 1`, where
  `θ` is the derived Wave-60 fraction. -/
  theta_budget : ∀ n, wave60Theta C.toSupport residuals * (C.p n : ℝ) ≤ 1
  /-- The explicit finite raw equation-count form of Deuring/Waterhouse. -/
  waterhouse_model : ∀ n, WaterhouseWeightedModelCount (C.p n) (C.p_prime n)
    (hurwitzDefined residuals.classNumber residuals.effectiveWeight)
  /-- The abstract order count dominates the raw finite curve count. -/
  orderCount_dominates_raw : ∀ n j,
    rawCurveOrderCount C.p C.p_prime n j ≤ C.orderCount n j
  /-- The explicit curve-count and cofactor budget parameters. -/
  budget : L27BudgetSupportInputs C.toSupport

namespace Wave60TraceBudget

variable {C : L27_1HasseCore}

/-- **The central window is derived from the budget.** -/
theorem centralTraceWindow (W : Wave60TraceBudget C) :
    CentralTraceWindow C.p C.smooth (wave60Theta C.toSupport W.residuals) :=
  centralTraceWindow_of_hasseBound_theta_mul_le_one C.hasse C.p_prime
    C.smooth_realized W.theta_budget

/-- **Reassemble the Wave-60 block** by substituting the derived window. -/
noncomputable def toWave60L27Inputs (W : Wave60TraceBudget C) :
    Wave60L27Inputs C where
  gcdFailCount := W.gcdFailCount
  noFac := W.noFac
  noFac_eq := W.noFac_eq
  bad_le_noFac := W.bad_le_noFac
  fullKill := W.fullKill
  cutoff := W.cutoff
  residuals := W.residuals
  central_trace := W.centralTraceWindow
  waterhouse_model := W.waterhouse_model
  orderCount_dominates_raw := W.orderCount_dominates_raw
  budget := W.budget

/-- The reconstructed block uses the derived window. -/
theorem toWave60L27Inputs_central_trace (W : Wave60TraceBudget C) :
    W.toWave60L27Inputs.central_trace = W.centralTraceWindow := rfl

/-- The reconstructed block keeps the original residuals. -/
theorem toWave60L27Inputs_residuals (W : Wave60TraceBudget C) :
    W.toWave60L27Inputs.residuals = W.residuals := rfl

/-- **The loss is unchanged**: the reconstructed block still carries the parent
ECM deficit `C.toSupport.loss`. -/
theorem toWave60L27Inputs_loss (W : Wave60TraceBudget C) (n : ℕ) :
    W.toWave60L27Inputs.toRatedLeaf.loss n = C.toSupport.loss n := rfl

/-- The loss written with the core's joint failure probability. -/
theorem toWave60L27Inputs_loss_eq (W : Wave60TraceBudget C) (n : ℕ) :
    W.toWave60L27Inputs.toRatedLeaf.loss n =
      ((C.cofactor n).log2 : ℝ) * C.jointFail n := rfl

/-- The `θ` used by the reconstructed block is the derived `wave60Theta`. -/
theorem toWave60L27Inputs_theta (W : Wave60TraceBudget C) :
    W.toWave60L27Inputs.theta = wave60Theta C.toSupport W.residuals := rfl

end Wave60TraceBudget

/-- The fields of `Wave60L27Inputs` that the budget record replaces. -/
def wave60TraceReplacedFieldNames : List String := ["central_trace"]

theorem wave60TraceReplacedFieldNames_length :
    wave60TraceReplacedFieldNames.length = 1 := rfl

/-- The residual list of the budget record: the Wave-60 list with
`central_trace` replaced by `theta_budget`. -/
def wave60TraceRemainingFieldNames : List String :=
  wave60RemainingFieldNames.map
    (fun s => if s = "central_trace" then "theta_budget" else s)

/-- **The budget list is the Wave-60 residual list with `central_trace` replaced
by `theta_budget`.** -/
theorem wave60TraceRemainingFieldNames_exact :
    wave60TraceRemainingFieldNames =
      ["zetaRH", "localCount",
       "orderPicSurjective", "orderRelativePicIndex", "siegelLower",
       "theta_budget", "p_prime", "waterhouse_model",
       "orderCount_dominates_raw", "hasseBound",
       "gcdFailCount", "noFac", "noFac_eq", "bad_le_noFac", "fullKill", "cutoff",
       "budgetArithmetic",
       "l19", "l20_2", "l20_4", "c1", "c2", "c3", "c4", "concrete", "p1"] := by
  rw [wave60TraceRemainingFieldNames, wave60RemainingFieldNames_exact]
  decide

/-- `theta_budget` occurs in the reduced residual list. -/
theorem wave60Trace_theta_budget_residual :
    wave60TraceRemainingFieldNames.contains "theta_budget" = true := by
  rw [wave60TraceRemainingFieldNames_exact]
  decide

/-- `central_trace` is absent from the reduced residual list. -/
theorem wave60Trace_no_central_trace_residual :
    wave60TraceRemainingFieldNames.contains "central_trace" = false := by
  rw [wave60TraceRemainingFieldNames_exact]
  decide

/-! ## 5. The Wave-60 ledger and combined record with the budget -/

/-- **The budget ledger.**  It is the Wave-60 ledger at the reconstructed
block. -/
noncomputable def wave60TraceSlots (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_core : L27_1HasseCore)
    (l27_finish : Wave60TraceBudget l27_core)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) : C5LossSlots :=
  wave60Slots line l19 l20_2 l20_4 l21 l27_core
    l27_finish.toWave60L27Inputs l30 l34 p1

/-- The budget ledger is the Wave-60 ledger at the reconstructed block. -/
theorem wave60TraceSlots_eq_wave60Slots (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_core : L27_1HasseCore)
    (l27_finish : Wave60TraceBudget l27_core)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) :
    wave60TraceSlots line l19 l20_2 l20_4 l21 l27_core l27_finish l30 l34 p1 =
      wave60Slots line l19 l20_2 l20_4 l21 l27_core
        l27_finish.toWave60L27Inputs l30 l34 p1 := rfl

/-- The budget ledger's total is the reconstructed Wave-60 total. -/
theorem wave60TraceSlots_total_eq (line : DirichletLZerosOnLine)
    {K : Type u} [Field K] [NumberField K]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {χ : ∀ i, DirichletCharacter ℂ (N i)}
    (l19 : Wave15L19Inputs)
    (l20_2 : SaddleConcentrationSource) (l20_4 : Wave14L20_4Source)
    (l21 : Wave27L21Inputs) (l27_core : L27_1HasseCore)
    (l27_finish : Wave60TraceBudget l27_core)
    (l30 : Wave52L30Inputs) (l34 : Wave57L34Inputs line K ι N χ)
    (p1 : SubexpPrepassInput) (n : ℕ) :
    (wave60TraceSlots line l19 l20_2 l20_4 l21 l27_core l27_finish
        l30 l34 p1).total n =
      (wave60Slots line l19 l20_2 l20_4 l21 l27_core
        l27_finish.toWave60L27Inputs l30 l34 p1).total n := rfl

/-- **The budget slot is literally the parent ECM deficit.** -/
theorem wave60TraceSlots_l27_loss_eq {C : L27_1HasseCore}
    (l27_finish : Wave60TraceBudget C) (n : ℕ) :
    l27_finish.toWave60L27Inputs.toRatedLeaf.loss n = C.toSupport.loss n := rfl

/-- **The combined residual record with the budget in place of
`central_trace`.**  Every other field is the Wave-60 record. -/
structure PaperResidualFor60Trace (line : DirichletLZerosOnLine)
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
  /-- The L21.2 analytic input. -/
  l21 : Wave27L21Inputs
  /-- **The L27 core with support derived from the Hasse interval.** -/
  l27_core : L27_1HasseCore
  /-- **L27 with the scalar fields derived and the budget replacing the
  central window.** -/
  l27_finish : Wave60TraceBudget l27_core
  /-- **L30 with only the H.3 failure data.** -/
  l30 : Wave52L30Inputs
  /-- **L34 specialised to the conductor-3 case.** -/
  l34 : Wave57L34Inputs line K ι N χ
  /-- P1: the explicit `exp (o(H))`-cost prepass. -/
  p1 : SubexpPrepassInput
  /-- C1: the public congruence check. -/
  c1 : C1Inputs E
  /-- C2: conditional hidden-sign uniformity. -/
  c2 : C2Inputs E
  /-- C3: the ideal/actual total-variation budget. -/
  c3 : C3Inputs E
  /-- C4: the expected public-work budget. -/
  c4 : C4Inputs E D
  /-- The concrete epoch family. -/
  concrete : ∀ n, 3 ≤ n → ConcreteEpochData n
  /-- Adapter to the ambient epoch. -/
  concrete_eq : ∀ n (hN : 3 ≤ n), E n hN = (concrete n hN).toHardEpochData
  /-- The C5 data. -/
  c5Data : Wave15C5Data concrete
  /-- Adapter: the C5 loss is dominated by the budget ledger. -/
  loss_le : ∀ n (hN : 3 ≤ n),
    c5TotalLoss hN (concrete n hN) (c5Data.toC5 n hN) ≤
      (wave60TraceSlots line l19 l20_2 l20_4 l21 l27_core l27_finish
        l30 l34 p1).total n

namespace PaperResidualFor60Trace

variable {line : DirichletLZerosOnLine}
variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {N : ι → ℕ} [∀ i, NeZero (N i)]
variable {χ : ∀ i, DirichletCharacter ℂ (N i)}
variable {E : ∀ n, 3 ≤ n → HardEpochData n} {D : ℝ}

/-- **Transport to the Wave-60 record**: the budget block is replaced by the
reconstructed Wave-60 block, whose window is the derived one. -/
noncomputable def toPaperResidualFor60
    (I : PaperResidualFor60Trace line K ι N χ E D) :
    PaperResidualFor60 line K ι N χ E D where
  l19 := I.l19
  l20_2 := I.l20_2
  l20_4 := I.l20_4
  l21 := I.l21
  l27_core := I.l27_core
  l27_finish := I.l27_finish.toWave60L27Inputs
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
    simpa only [wave60TraceSlots] using I.loss_le n hN

/-- The transport uses the reconstructed L27 block. -/
theorem toPaperResidualFor60_l27_finish
    (I : PaperResidualFor60Trace line K ι N χ E D) :
    I.toPaperResidualFor60.l27_finish = I.l27_finish.toWave60L27Inputs := rfl

/-- **`PaperResidualFor60Trace → FullyDischargedInputs`.** -/
noncomputable def toFullyDischargedInputs
    (I : PaperResidualFor60Trace line K ι N χ E D) : FullyDischargedInputs E D :=
  I.toPaperResidualFor60.toFullyDischargedInputs

/-- The transported L27 leaf is the reconstructed block's leaf. -/
theorem toFullyDischargedInputs_l27
    (I : PaperResidualFor60Trace line K ι N χ E D) :
    I.toFullyDischargedInputs.l27_1 =
      I.l27_finish.toWave60L27Inputs.toRatedLeaf := rfl

/-- **The L27 loss of the record is exactly the parent ECM deficit.** -/
theorem l27_loss_eq (I : PaperResidualFor60Trace line K ι N χ E D) (n : ℕ) :
    I.l27_finish.toWave60L27Inputs.toRatedLeaf.loss n =
      I.l27_core.toSupport.loss n := rfl

/-- **The central window is derived, not assumed, in the record.** -/
theorem l27_centralTraceWindow (I : PaperResidualFor60Trace line K ι N χ E D) :
    CentralTraceWindow I.l27_core.p I.l27_core.smooth
      (wave60Theta I.l27_core.toSupport I.l27_finish.residuals) :=
  I.l27_finish.centralTraceWindow

/-- The record is nonempty as a `FullyDischargedInputs`. -/
theorem nonempty_fullyDischargedInputs
    (I : PaperResidualFor60Trace line K ι N χ E D) :
    Nonempty (FullyDischargedInputs E D) :=
  ⟨I.toFullyDischargedInputs⟩

end PaperResidualFor60Trace

/-! ## 6. The endpoint with the budget residual -/

/-- **Wave-60 paper endpoint with `central_trace` replaced by `theta_budget`.**

Relative to `serialized_assembled_balancedEnvelopeInfimum_from_wave60Inputs`,
the only change in the L27 residual is that `central_trace` becomes the scalar
budget `wave60Theta · p ≤ 1`, from which the window is derived. -/
theorem serialized_assembled_balancedEnvelopeInfimum_from_wave60TraceInputs
    (line : DirichletLZerosOnLine) :
    ∃ (k : ℕ) (sound : ∀ n ≥ 2, (RandomizedPreprocessing.run k n).1.Sound n),
    ∀ (K : Type u) [Field K] [NumberField K],
    ∀ (ι : Type v) [Fintype ι] [DecidableEq ι] (N : ι → ℕ) [∀ i, NeZero (N i)]
      (χ : ∀ i, DirichletCharacter ℂ (N i)),
    ∀ (E : ∀ (_s : BalancedRationalSchedule) (n : ℕ), 3 ≤ n → HardEpochData n),
      (∀ (s : BalancedRationalSchedule) (D : ℝ), s.Valid D →
        PaperResidualFor60Trace line K ι N χ (E s) D) →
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
    serialized_assembled_balancedEnvelopeInfimum_from_wave60Inputs line
  refine ⟨k, sound, ?_⟩
  intro K instK instNF ι instF instDec N instN χ E hI
  exact hmain K ι N χ E fun s D hvalid => (hI s D hvalid).toPaperResidualFor60

/-! ## Axiom audit -/

#print axioms traceDisc_pos_of_hasseBound
#print axioms hasseTrace_sq_le_four_p_sub_one
#print axioms inCentralWindow_of_traceDisc_pos_theta_mul_le_one
#print axioms centralTraceWindow_of_hasseBound_theta_mul_le_one
#print axioms centralTraceWindow_of_hasseBound_theta_le_inv
#print axioms centralWindow_iff_theta_mul_le_traceDisc
#print axioms wave60Theta_eq_scalar
#print axioms exists_wave60Theta_formula_value
#print axioms wave60Theta_formula_exceeds_inv_p
#print axioms thetaMulP_counterexample
#print axioms not_hasseBound_imp_centralTraceWindow_wave60Theta_form
#print axioms Wave60TraceBudget.centralTraceWindow
#print axioms Wave60TraceBudget.toWave60L27Inputs
#print axioms Wave60TraceBudget.toWave60L27Inputs_loss
#print axioms wave60TraceRemainingFieldNames_exact
#print axioms wave60TraceSlots
#print axioms PaperResidualFor60Trace.toPaperResidualFor60
#print axioms PaperResidualFor60Trace.toFullyDischargedInputs
#print axioms PaperResidualFor60Trace.l27_centralTraceWindow
#print axioms serialized_assembled_balancedEnvelopeInfimum_from_wave60TraceInputs

end

end Cogentic.RandomizedL27CentralTraceProof
