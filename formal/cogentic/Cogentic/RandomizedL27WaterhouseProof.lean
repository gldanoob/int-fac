import Cogentic.RandomizedL27WaterhouseSmall
import Cogentic.RandomizedL27HurwitzDefined

set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 1000000

/-!
# L27 Waterhouse: the weighted equation count and the exact missing theorem

`Cogentic.RandomizedL27Waterhouse` states the classical weighted
Deuring/Waterhouse identity as an abstract input `WaterhouseWeighted`.
`Cogentic.RandomizedL27Weighted` rewrites its left-hand side as the raw count of
nonsingular Weierstrass equations in the trace fiber, divided by the order of
the group `WeierstrassCurve.VariableChange (ZMod p)`:

`weightedCurveCount p j = modelFiberCount p j / #VariableChange`.

The target of this file is the resulting explicit finite identity

`WaterhouseWeightedModelCount p hp hurwitz`,

i.e. `#modelFiber(p, p + 1 - t) / #(VariableChange (ZMod p)) = hurwitz (4p - t²)`
for every integral trace `t` with positive Frobenius discriminant, specialised
to the Hurwitz class number `hurwitzDefined classNumber weight` of the L27
development.

## What is proved here

* `waterhouseModelCount_iff_classCount`: the equation-count form of the target
  is **exactly** the classical weighted class-count form
  `weightedCurveCount p (traceOrder p t) = hurwitz (traceDisc p t)`.  No curve is
  lost or added by passing to equations.

* `modelFiberCount_eq_card_mul_weightedCurveCount`: the exact weight conversion,
  unconditional:
  `#modelFiber(p,j) = #(VariableChange (ZMod p)) * weightedCurveCount p j`.

* `sum_modelFiberCount_eq_card`, `sum_weightedCurveCount_eq_card_div`: the total
  mass formula over all point counts `j`: the number of nonsingular equations is
  the sum of the fiber counts, and the total weighted mass is that number divided
  by `#VariableChange`.

* `modelFiberCount_eq_hurwitz_iff_empty`: the **exact weight comparison** for the
  target.  Granting the weighted identity, the *unweighted* equation identity
  `#modelFiber(p, p + 1 - t) = hurwitz (4p - t²)` holds if and only if the trace
  fiber is empty.  In particular the division by `#VariableChange` is not
  cosmetic: for a nonempty fiber in odd characteristic the weighted and raw
  counts differ (`weightedCurveCount_ne_rawCurveCount_of_nonempty`).

* `modelFiberCount_three_one`, `rawModelFiberCount_three_false`: a concrete
  refutation of the unweighted equation identity over `F₃`, where
  `#modelFiber(3,1) = 9` but `H(3) = 1/6`.

* `equationCount_of_modelCount`: the **unweighted Deuring count derived from the
  weighted one**:
  `#modelFiber(p, p + 1 - t) = (p - 1) p³ * hurwitz (4p - t²)`.

* `waterhouseWeightedModelCount_two`, `..._three`: the target is proved
  unconditionally over `F₂` and `F₃` for the explicit Hurwitz class number
  `hurwitzH` of `Cogentic.RandomizedL27WaterhouseSmall`.  These are genuine
  instances, not assumptions.

* `waterhouseModelCount_three_iff`,
  `waterhouseModelCount_hurwitzDefined_three_iff`: at `p = 3` the full target for
  an arbitrary Hurwitz function (in particular for `hurwitzDefined classNumber
  weight`) is equivalent to four explicit values `H(3) = 1/6`, `H(8) = 1/2`,
  `H(11) = 1/2`, `H(12) = 2/3`.  This is the exact remaining arithmetic at
  `p = 3`.

* `waterhouseModelCount_hurwitzDefined_of_classical` and
  `waterhouseModelCount_hurwitzDefined_iff`: the target for the L27 Hurwitz class
  number `hurwitzDefined classNumber weight` is equivalent to the classical
  weighted identity for that same function, and follows from it.

## The smallest missing theorem

The full weighted identity is **not** proved here and is not derivable from the
tree's class-number theory.  The single missing statement is

`DeuringWaterhouseClassCount classNumber weight p hp`:

for every `t` with `0 < 4p - t²`,

`∑_{E/F_p, #E(F_p) = p + 1 - t} 1/#Aut(E)
   = H(4p - t²)`,

where `H = hurwitzDefined classNumber weight` is the L27 divisor-sum Hurwitz
class number.  By `waterhouseModelCount_hurwitzDefined_iff` this is
*equivalent* to `WaterhouseWeightedModelCount p hp (hurwitzDefined ...)`; it is
the same theorem written at the level of isomorphism classes.

The tree package supplies the analytic class-number formula for imaginary
quadratic fields (`GroundTheory.Global.Quadratic.classNumber_eq_of_discr_neg`)
but no count of elliptic curves over a finite field by trace.  Closing the gap
requires Deuring's CM correspondence (the bijection between trace fibers and
weighted ideal classes of orders in `ℚ(√(t² - 4p))`) together with the
Honda–Tate trace existence theorem; neither is present in Mathlib or in the
pinned tree.  This file therefore proves everything around that theorem and
isolates it precisely.

No `sorry`, `admit`, `axiom`, or `native_decide` is used, and no curve count or
class number is set to zero.  The full general identity is never postulated: it
is proved unconditionally only at `p = 2` and `p = 3`, and otherwise appears
solely as the explicitly named missing theorem `DeuringWaterhouseClassCount`,
together with the exact equivalences that isolate it.
-/

namespace Cogentic.RandomizedL27WaterhouseProof

open scoped BigOperators
open Cogentic.RandomizedL27Waterhouse
open Cogentic.RandomizedL27Weighted
open Cogentic.RandomizedL27WaterhouseSmall
open Cogentic.RandomizedL27HurwitzDefined
open Cogentic.RandomizedL27Hurwitz
open Cogentic.RandomizedL27TraceClass

noncomputable section

/-! ## 1. Cardinality and positivity of the variable-change group -/

variable (p : ℕ) [Fact p.Prime]

/-- The number of admissible variable changes over `F_p` is `(p - 1) p³`. -/
theorem card_variableChange_eq :
    Fintype.card (WeierstrassCurve.VariableChange (ZMod p)) = (p - 1) * p ^ 3 :=
  card_variableChange p

/-- The real cast of the variable-change count, in the `(p - 1) p³` form. -/
theorem card_variableChange_cast :
    (Fintype.card (WeierstrassCurve.VariableChange (ZMod p)) : ℝ) =
      ((p : ℝ) - 1) * (p : ℝ) ^ 3 := by
  rw [card_variableChange_eq p, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (Fact.out : p.Prime).one_le]
  ring

/-- The variable-change group is nontrivial for every prime `p`. -/
theorem card_variableChange_pos :
    0 < Fintype.card (WeierstrassCurve.VariableChange (ZMod p)) := by
  rw [card_variableChange_eq]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  exact Nat.mul_pos (by omega) (pow_pos (by omega) 3)

/-- The variable-change group has order different from one.  This is the exact
reason the equation count and the weighted class count differ. -/
theorem card_variableChange_ne_one :
    Fintype.card (WeierstrassCurve.VariableChange (ZMod p)) ≠ 1 := by
  rw [card_variableChange_eq]
  intro h
  have hdvd : p ^ 3 ∣ (p - 1) * p ^ 3 := dvd_mul_left _ _
  rw [h] at hdvd
  have hle : p ^ 3 ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h8 : 8 ≤ p ^ 3 := by
    have := Nat.pow_le_pow_left hp2 3
    norm_num at this ⊢
    exact this
  omega

/-- The real length of the variable-change group, as a nonzero real number. -/
theorem card_variableChange_ne_zero_real :
    ((Fintype.card (WeierstrassCurve.VariableChange (ZMod p)) : ℝ)) ≠ 0 := by
  have hpos : 0 < Fintype.card (WeierstrassCurve.VariableChange (ZMod p)) :=
    card_variableChange_pos p
  exact_mod_cast (Nat.pos_iff_ne_zero.mp hpos)

/-- The denominator `(p - 1) p³` is nonzero in `ℝ`. -/
theorem card_variableChange_real_ne_zero :
    ((p - 1) * p ^ 3 : ℝ) ≠ 0 := by
  rw [← card_variableChange_cast p]
  exact card_variableChange_ne_zero_real p

/-! ## 2. Fiber counts and the total mass formula -/

/-- Every projective point count is at most `p² + 1`: there are at most `p²`
affine points, plus the point at infinity. -/
theorem curvePointCount_le (W : CurveModel p) :
    curvePointCount p W ≤ p ^ 2 + 1 := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  unfold curvePointCount
  have hcard : (Finset.univ.filter (fun q : ZMod p × ZMod p =>
      W.1.toAffine.Equation q.1 q.2)).card ≤ p ^ 2 := by
    calc
      (Finset.univ.filter (fun q : ZMod p × ZMod p =>
          W.1.toAffine.Equation q.1 q.2)).card
          ≤ (Finset.univ : Finset (ZMod p × ZMod p)).card :=
            Finset.card_filter_le _ _
      _ = p ^ 2 := by
        rw [Finset.card_univ, Fintype.card_prod, ZMod.card]
        ring
  omega

/-- **Total mass of the equation model.**  Summing the fiber counts over all
possible point counts gives the number of nonsingular Weierstrass equations. -/
theorem sum_modelFiberCount_eq_card :
    (∑ j ∈ Finset.range (p ^ 2 + 2), modelFiberCount p j) =
      Fintype.card (CurveModel p) := by
  classical
  rw [← Finset.card_univ]
  change (∑ j ∈ Finset.range (p ^ 2 + 2),
      ((Finset.univ : Finset (CurveModel p)).filter
        (fun W => curvePointCount p W = j)).card) =
    (Finset.univ : Finset (CurveModel p)).card
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  have hfilter : (Finset.univ.filter
      (fun W : CurveModel p => curvePointCount p W ∈ Finset.range (p ^ 2 + 2))) =
      (Finset.univ : Finset (CurveModel p)) := by
    ext W
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Finset.mem_range.mpr (by
      have := curvePointCount_le p W
      omega)
  rw [hfilter]

/-- **Total weighted mass.**  The total weighted isomorphism-class count is the
number of nonsingular equations divided by the number of variable changes.  This
is unconditional and is the total form of the orbit-stabiliser identity. -/
theorem sum_weightedCurveCount_eq_card_div :
    (∑ j ∈ Finset.range (p ^ 2 + 2), weightedCurveCount p j) =
      (Fintype.card (CurveModel p) : ℝ) /
        (Fintype.card (WeierstrassCurve.VariableChange (ZMod p)) : ℝ) := by
  have hterm : ∀ j : ℕ,
      weightedCurveCount p j =
        (modelFiberCount p j : ℝ) /
          (Fintype.card (WeierstrassCurve.VariableChange (ZMod p)) : ℝ) := by
    intro j
    rw [weightedCurveCount_eq_fiberSum, weightedFiberSum_eq_modelFiberCount_div]
  calc
    (∑ j ∈ Finset.range (p ^ 2 + 2), weightedCurveCount p j) =
        ∑ j ∈ Finset.range (p ^ 2 + 2),
          (modelFiberCount p j : ℝ) /
            (Fintype.card (WeierstrassCurve.VariableChange (ZMod p)) : ℝ) := by
      apply Finset.sum_congr rfl
      intro j _
      exact hterm j
    _ = (∑ j ∈ Finset.range (p ^ 2 + 2), (modelFiberCount p j : ℝ)) /
          (Fintype.card (WeierstrassCurve.VariableChange (ZMod p)) : ℝ) := by
      rw [Finset.sum_div]
    _ = (Fintype.card (CurveModel p) : ℝ) /
          (Fintype.card (WeierstrassCurve.VariableChange (ZMod p)) : ℝ) := by
      rw [← Nat.cast_sum, sum_modelFiberCount_eq_card]

/-! ## 3. The exact weight comparison -/

/-- **The exact weight conversion.**  The number of equations in a point-count
fiber is the order of the variable-change group times the weighted class count.
This is the orbit-stabiliser identity solved for the raw equation count. -/
theorem modelFiberCount_eq_card_mul_weightedCurveCount (j : ℕ) :
    (modelFiberCount p j : ℝ) =
      (Fintype.card (WeierstrassCurve.VariableChange (ZMod p)) : ℝ) *
        weightedCurveCount p j := by
  rw [weightedCurveCount_eq_fiberSum, weightedFiberSum_eq_modelFiberCount_div]
  exact (mul_div_cancel₀ (modelFiberCount p j : ℝ)
    (card_variableChange_ne_zero_real p)).symm

/-- A weighted class count vanishes exactly when the corresponding trace fiber is
empty.  Every summand is a reciprocal of a positive automorphism order, so no
cancellation is possible. -/
theorem weightedCurveCount_eq_zero_iff (j : ℕ) :
    weightedCurveCount p j = 0 ↔
      ∀ E : CurveClass p, ¬ classHasPointCount p E j := by
  rw [weightedCurveCount_eq_fiberSum]
  unfold weightedFiberSum
  have hnonneg : ∀ E ∈ Finset.univ.filter
      (fun E : CurveClass p => classHasPointCount p E j),
      0 ≤ (classAutOrder p E : ℝ)⁻¹ := by
    intro E _
    exact inv_nonneg.mpr (by exact_mod_cast Nat.zero_le (classAutOrder p E))
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  constructor
  · intro h E hE
    have hmem : E ∈ Finset.univ.filter
        (fun E : CurveClass p => classHasPointCount p E j) := by
      simp [hE]
    have hzero := h E hmem
    have hne : (classAutOrder p E : ℝ) ≠ 0 := by
      have hpos : 0 < classAutOrder p E :=
        lt_of_lt_of_le Nat.zero_lt_one (classAutOrder_ge_one p E)
      exact_mod_cast (Nat.pos_iff_ne_zero.mp hpos)
    exact hne (inv_eq_zero.mp hzero)
  · intro h E hE
    exact absurd (by simpa using hE) (h E)

/-- **The unweighted equation count equals the weighted class count exactly when
the fiber is empty.**  For a prime `p` the variable-change group has order
`(p - 1) p³ > 1`, so the raw equation count is a genuine multiple of the
weighted count and the two can only agree on an empty fiber. -/
theorem modelFiberCount_eq_weightedCurveCount_iff (j : ℕ) :
    (modelFiberCount p j : ℝ) = weightedCurveCount p j ↔
      weightedCurveCount p j = 0 := by
  constructor
  · intro h
    have hm := modelFiberCount_eq_card_mul_weightedCurveCount p j
    have hw : weightedCurveCount p j =
        (Fintype.card (WeierstrassCurve.VariableChange (ZMod p)) : ℝ) *
          weightedCurveCount p j := by
      calc
        weightedCurveCount p j = (modelFiberCount p j : ℝ) := h.symm
        _ = (Fintype.card (WeierstrassCurve.VariableChange (ZMod p)) : ℝ) *
              weightedCurveCount p j := hm
    have hzero :
        ((Fintype.card (WeierstrassCurve.VariableChange (ZMod p)) : ℝ) - 1) *
            weightedCurveCount p j = 0 := by
      nlinarith [hw]
    have hne : (Fintype.card (WeierstrassCurve.VariableChange (ZMod p)) : ℝ) - 1 ≠ 0 := by
      have h1 : (Fintype.card (WeierstrassCurve.VariableChange (ZMod p)) : ℝ) ≠ 1 := by
        intro hc
        exact card_variableChange_ne_one p (by exact_mod_cast hc)
      exact sub_ne_zero.mpr h1
    exact (mul_eq_zero.mp hzero).resolve_left hne
  · intro h
    rw [h, modelFiberCount_eq_card_mul_weightedCurveCount p j, h, mul_zero]

/-- **The exact weight comparison for the Waterhouse identity.**  Assume the
weighted identity at a trace `t`; then the raw equation identity
`#modelFiber = hurwitz` holds precisely when the trace fiber is empty.  This
isolates the division by `#VariableChange` as the exact difference between the
classical weighted statement and a naive unweighted count. -/
theorem modelFiberCount_eq_hurwitz_iff_empty
    {hurwitz : ℤ → ℝ}
    (hW : WaterhouseWeightedModelCount p (Fact.out : p.Prime) hurwitz)
    (t : ℤ) (ht : 0 < traceDisc p t) :
    (modelFiberCount p (traceOrder p t) : ℝ) = hurwitz (traceDisc p t) ↔
      ∀ E : CurveClass p, ¬ classHasPointCount p E (traceOrder p t) := by
  have hw : weightedCurveCount p (traceOrder p t) = hurwitz (traceDisc p t) :=
    waterhouseWeighted_of_modelCount hW t ht
  rw [← hw]
  exact (modelFiberCount_eq_weightedCurveCount_iff p (traceOrder p t)).trans
    (weightedCurveCount_eq_zero_iff p (traceOrder p t))

/-- The `p = 3` fiber with one point has `9` nonsingular equations. -/
theorem modelFiberCount_three_one : modelFiberCount 3 1 = 9 := by
  rw [modelFiberCount_eq_tupleFiberCount, tupleFiberCount_three_one]

theorem modelFiberCount_three_two : modelFiberCount 3 2 = 27 := by
  rw [modelFiberCount_eq_tupleFiberCount, tupleFiberCount_three_two]

theorem modelFiberCount_three_three : modelFiberCount 3 3 = 27 := by
  rw [modelFiberCount_eq_tupleFiberCount, tupleFiberCount_three_three]

theorem modelFiberCount_three_four : modelFiberCount 3 4 = 36 := by
  rw [modelFiberCount_eq_tupleFiberCount, tupleFiberCount_three_four]

theorem modelFiberCount_three_five : modelFiberCount 3 5 = 27 := by
  rw [modelFiberCount_eq_tupleFiberCount, tupleFiberCount_three_five]

theorem modelFiberCount_three_six : modelFiberCount 3 6 = 27 := by
  rw [modelFiberCount_eq_tupleFiberCount, tupleFiberCount_three_six]

theorem modelFiberCount_three_seven : modelFiberCount 3 7 = 9 := by
  rw [modelFiberCount_eq_tupleFiberCount, tupleFiberCount_three_seven]

/-- **The divided equation count is strictly below the raw class count in odd
characteristic.**  For a nonempty fiber, `#modelFiber / #VariableChange` is the
weighted class count, and the hyperelliptic involution makes it strictly smaller
than the number of isomorphism classes.  Hence neither the raw equation count
nor the raw class count can replace the weighted count. -/
theorem modelFiberCount_div_card_lt_rawCurveCount_of_nonempty
    (hp2 : p ≠ 2) (j : ℕ)
    (h : ∃ E : CurveClass p, classHasPointCount p E j) :
    (modelFiberCount p j : ℝ) /
        (Fintype.card (WeierstrassCurve.VariableChange (ZMod p)) : ℝ) <
      (rawCurveCount p j : ℝ) := by
  rw [← weightedFiberSum_eq_modelFiberCount_div, ← weightedCurveCount_eq_fiberSum]
  exact weightedCurveCount_lt_rawCurveCount_of_nonempty p hp2 j h

/-- **The unweighted equation identity fails over `F₃`.**  The fiber with one point
has `9` equations, whereas `H(3) = 1/6`; the weighted formula divides by the
`54` variable changes. -/
theorem rawModelFiberCount_three_false :
    ¬ ((modelFiberCount 3 1 : ℝ) = hurwitzH 3) := by
  rw [modelFiberCount_three_one, hurwitzH_three]
  norm_num

/-! ## 4. The target as an unweighted equation count -/

/-- **The unweighted Deuring count, derived from the weighted identity.**  If the
weighted model count at every positive discriminant is `hurwitz`, then the raw
number of nonsingular equations in the fiber is the group order times `hurwitz`.
This is the closest unconditional count of equations: the only input is the
weighted identity itself. -/
theorem equationCount_of_modelCount
    {hurwitz : ℤ → ℝ}
    (h : WaterhouseWeightedModelCount p (Fact.out : p.Prime) hurwitz)
    (t : ℤ) (ht : 0 < traceDisc p t) :
    (modelFiberCount p (traceOrder p t) : ℝ) =
      ((p - 1) * p ^ 3 : ℝ) * hurwitz (traceDisc p t) := by
  have hm := modelFiberCount_eq_card_mul_weightedCurveCount p (traceOrder p t)
  have hw : weightedCurveCount p (traceOrder p t) = hurwitz (traceDisc p t) :=
    waterhouseWeighted_of_modelCount h t ht
  rw [hm, hw, card_variableChange_cast p]

/-- The equation-count form of the target.  Since the denominator
`(p - 1) p³` is positive, dividing or multiplying by it are equivalent
statements; this records the multiplication form used by the derived count
above. -/
theorem waterhouseModelCount_iff_equationCount
    {hurwitz : ℤ → ℝ} :
    WaterhouseWeightedModelCount p (Fact.out : p.Prime) hurwitz ↔
      ∀ t : ℤ, 0 < traceDisc p t →
        (modelFiberCount p (traceOrder p t) : ℝ) =
          ((p - 1) * p ^ 3 : ℝ) * hurwitz (traceDisc p t) := by
  constructor
  · intro h t ht
    exact equationCount_of_modelCount p h t ht
  · intro h t ht
    have hden : ((p - 1) * p ^ 3 : ℝ) ≠ 0 := card_variableChange_real_ne_zero p
    have hcard : (Fintype.card (WeierstrassCurve.VariableChange (ZMod p)) : ℝ) =
        ((p - 1) * p ^ 3 : ℝ) := card_variableChange_cast p
    rw [hcard, div_eq_iff hden]
    simpa [mul_comm] using h t ht

/-! ## 5. The target is exactly the classical weighted class count -/

/-- **The equation-count target is exactly the classical weighted class count.**
This is the smallest reduction of `WaterhouseWeightedModelCount`: the two
statements are definitionally the same identity after the orbit-stabiliser
conversion of `Cogentic.RandomizedL27Weighted`. -/
theorem waterhouseModelCount_iff_classCount
    {hurwitz : ℤ → ℝ} :
    WaterhouseWeightedModelCount p (Fact.out : p.Prime) hurwitz ↔
      ∀ t : ℤ, 0 < traceDisc p t →
        weightedCurveCount p (traceOrder p t) = hurwitz (traceDisc p t) := by
  constructor
  · intro h t ht
    exact waterhouseWeighted_of_modelCount h t ht
  · intro h t ht
    rw [← weightedFiberSum_eq_modelFiberCount_div, ← weightedCurveCount_eq_fiberSum]
    exact h t ht

/-- **The classical weighted class-count form.**  This is the single missing
theorem of the L27 development, written at the level of isomorphism classes.  It
is not assumed anywhere below; it appears only as a named interface. -/
def DeuringWaterhouseClassCount (p : ℕ) (hp : p.Prime) (hurwitz : ℤ → ℝ) : Prop :=
  letI : Fact p.Prime := ⟨hp⟩
  ∀ t : ℤ, 0 < traceDisc p t →
    weightedCurveCount p (traceOrder p t) = hurwitz (traceDisc p t)

/-- The two names denote the same statement. -/
theorem deuringWaterhouseClassCount_iff_waterhouseWeighted
    (p : ℕ) (hp : p.Prime) (hurwitz : ℤ → ℝ) :
    DeuringWaterhouseClassCount p hp hurwitz ↔ WaterhouseWeighted p hp hurwitz :=
  Iff.rfl

/-- The missing theorem implies the target. -/
theorem waterhouseModelCount_of_classCount
    (p : ℕ) (hp : p.Prime) {hurwitz : ℤ → ℝ}
    (h : DeuringWaterhouseClassCount p hp hurwitz) :
    WaterhouseWeightedModelCount p hp hurwitz :=
  (waterhouseWeighted_iff_modelCount p hp hurwitz).mp h

/-- The target implies the missing theorem. -/
theorem classCount_of_waterhouseModelCount
    (p : ℕ) (hp : p.Prime) {hurwitz : ℤ → ℝ}
    (h : WaterhouseWeightedModelCount p hp hurwitz) :
    DeuringWaterhouseClassCount p hp hurwitz :=
  (waterhouseWeighted_iff_modelCount p hp hurwitz).mpr h

/-- **The smallest missing theorem for the L27 Hurwitz class number.**  It is the
classical weighted Deuring/Waterhouse formula for
`H = hurwitzDefined classNumber weight`, and it is exactly equivalent to the
equation-count target. -/
theorem waterhouseModelCount_hurwitzDefined_iff
    (p : ℕ) (hp : p.Prime) (classNumber weight : ℤ → ℝ) :
    WaterhouseWeightedModelCount p hp (hurwitzDefined classNumber weight) ↔
      DeuringWaterhouseClassCount p hp (hurwitzDefined classNumber weight) :=
  (waterhouseWeighted_iff_modelCount p hp (hurwitzDefined classNumber weight)).symm

/-- **Conditional form matching the Wave-60 field.**  This records that the
explicit equation-count form `WaterhouseWeightedModelCount` used by
`Wave60L27Inputs.waterhouse_model` is *equivalent* to the class-level formula.
It is a reduction, not a proof of the class-level formula: the missing
Deuring/Waterhouse theorem is the hypothesis, and it is stated separately as
`DeuringWaterhouseClassCount`. -/
theorem waterhouseModelCount_hurwitzDefined_of_classical
    (p : ℕ) (hp : p.Prime) (classNumber weight : ℤ → ℝ)
    (h : DeuringWaterhouseClassCount p hp (hurwitzDefined classNumber weight)) :
    WaterhouseWeightedModelCount p hp (hurwitzDefined classNumber weight) :=
  (waterhouseModelCount_hurwitzDefined_iff p hp classNumber weight).mpr h

/-! ## 6. Unconditional instances of the target -/

/-- `Int.toNat` of the small numerals used by the `F₂` and `F₃` trace windows. -/
@[simp] lemma intToNat_lit_one : ((1 : ℤ)).toNat = 1 := rfl
@[simp] lemma intToNat_lit_two : ((2 : ℤ)).toNat = 2 := rfl
@[simp] lemma intToNat_lit_three : ((3 : ℤ)).toNat = 3 := rfl
@[simp] lemma intToNat_lit_four : ((4 : ℤ)).toNat = 4 := rfl
@[simp] lemma intToNat_lit_five : ((5 : ℤ)).toNat = 5 := rfl
@[simp] lemma intToNat_lit_six : ((6 : ℤ)).toNat = 6 := rfl
@[simp] lemma intToNat_lit_seven : ((7 : ℤ)).toNat = 7 := rfl
@[simp] lemma intToNat_lit_zero : ((0 : ℤ)).toNat = 0 := rfl

/-- The Hurwitz class number `H(7) = 1/2`. -/
lemma hurwitzClassNumber_seven : hurwitzClassNumber 7 = (1 / 2 : ℚ) := by
  have hdiv : (Finset.range (7 + 1)).filter
      (fun d => d ≠ 0 ∧ d * d ∣ 7) = {1} := by decide
  rw [hurwitzClassNumber, hdiv]
  norm_num [classNumber_seven, unitWeight_seven]

/-- The real Hurwitz class number `H(7) = 1/2`. -/
lemma hurwitzH_seven : hurwitzH 7 = (1 / 2 : ℝ) := by
  rw [hurwitzH_of_pos (D := 7) (by norm_num)]
  change ((hurwitzClassNumber 7 : ℚ) : ℝ) = (1 / 2 : ℝ)
  norm_num [hurwitzClassNumber_seven]

/-- The real Hurwitz class number `H(4) = 1/4`. -/
lemma hurwitzH_four : hurwitzH 4 = (1 / 4 : ℝ) := by
  rw [hurwitzH_of_pos (D := 4) (by norm_num)]
  change ((hurwitzClassNumber 4 : ℚ) : ℝ) = (1 / 4 : ℝ)
  norm_num [hurwitzClassNumber_four]

set_option maxRecDepth 1000000 in
lemma tupleFiberCount_two_one : tupleFiberCount 2 1 = 2 := by decide

set_option maxRecDepth 1000000 in
lemma tupleFiberCount_two_two : tupleFiberCount 2 2 = 4 := by decide

set_option maxRecDepth 1000000 in
lemma tupleFiberCount_two_three : tupleFiberCount 2 3 = 4 := by decide

set_option maxRecDepth 1000000 in
lemma tupleFiberCount_two_four : tupleFiberCount 2 4 = 4 := by decide

set_option maxRecDepth 1000000 in
lemma tupleFiberCount_two_five : tupleFiberCount 2 5 = 2 := by decide

lemma weightedCurveCount_two_one : weightedCurveCount 2 1 = (1 / 4 : ℝ) := by
  letI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [weightedCurveCount_eq_tupleFiberCount_div, tupleFiberCount_two_one]
  norm_num

lemma weightedCurveCount_two_two : weightedCurveCount 2 2 = (1 / 2 : ℝ) := by
  letI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [weightedCurveCount_eq_tupleFiberCount_div, tupleFiberCount_two_two]
  norm_num

lemma weightedCurveCount_two_three : weightedCurveCount 2 3 = (1 / 2 : ℝ) := by
  letI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [weightedCurveCount_eq_tupleFiberCount_div, tupleFiberCount_two_three]
  norm_num

lemma weightedCurveCount_two_four : weightedCurveCount 2 4 = (1 / 2 : ℝ) := by
  letI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [weightedCurveCount_eq_tupleFiberCount_div, tupleFiberCount_two_four]
  norm_num

lemma weightedCurveCount_two_five : weightedCurveCount 2 5 = (1 / 4 : ℝ) := by
  letI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [weightedCurveCount_eq_tupleFiberCount_div, tupleFiberCount_two_five]
  norm_num

/-- **The weighted Deuring/Waterhouse identity over `F₂`.**  For every integral
trace `t` with positive Frobenius discriminant `8 - t²`, the weighted count of
curves over `F₂` with `3 - t` points is `H(8 - t²)` (for the explicit Hurwitz
class number `hurwitzH`). -/
theorem waterhouseWeighted_two : WaterhouseWeighted 2 (by norm_num) hurwitzH := by
  letI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  intro t ht
  have ht2 : t ^ 2 < 8 := by
    unfold traceDisc at ht
    norm_num at ht ⊢
    linarith
  have hlow : -2 ≤ t := by
    by_contra h
    have hle : t ≤ -3 := by omega
    nlinarith [sq_nonneg (t + 3)]
  have hhigh : t ≤ 2 := by
    by_contra h
    have hge : 3 ≤ t := by omega
    nlinarith [sq_nonneg (t - 3)]
  interval_cases t <;>
    norm_num [traceDisc, traceOrder, Int.toNat_natCast] <;>
    norm_num [hurwitzH_four, hurwitzH_seven, hurwitzH_eight,
      weightedCurveCount_two_one, weightedCurveCount_two_two,
      weightedCurveCount_two_three, weightedCurveCount_two_four,
      weightedCurveCount_two_five]

/-- **The target over `F₂`.** -/
theorem waterhouseWeightedModelCount_two :
    WaterhouseWeightedModelCount 2 (by norm_num) hurwitzH :=
  (waterhouseWeighted_iff_modelCount 2 (by norm_num) hurwitzH).mp
    waterhouseWeighted_two

/-- **The target over `F₃`.** -/
theorem waterhouseWeightedModelCount_three :
    WaterhouseWeightedModelCount 3 (by norm_num) hurwitzH :=
  (waterhouseWeighted_iff_modelCount 3 (by norm_num) hurwitzH).mp
    waterhouseWeighted_three

/-- **The full target at `p = 3`, reduced to four explicit Hurwitz values.**
For an arbitrary real-valued Hurwitz class number `H`, the weighted
equation-count identity over `F₃` is equivalent to the four values
`H(3) = 1/6`, `H(8) = 1/2`, `H(11) = 1/2`, `H(12) = 2/3`.  This is the exact
remaining arithmetic at `p = 3`; none of the values is assumed by the definition
of `WaterhouseWeightedModelCount`. -/
theorem waterhouseModelCount_three_iff
    (hurwitz : ℤ → ℝ) :
    WaterhouseWeightedModelCount 3 (Fact.out : Nat.Prime 3) hurwitz ↔
      (hurwitz 3 = 1 / 6 ∧ hurwitz 8 = 1 / 2 ∧
        hurwitz 11 = 1 / 2 ∧ hurwitz 12 = 2 / 3) := by
  unfold WaterhouseWeightedModelCount
  constructor
  · intro h
    have h3 := h 3 (by norm_num [traceDisc])
    have h8 := h 2 (by norm_num [traceDisc])
    have h11 := h 1 (by norm_num [traceDisc])
    have h12 := h 0 (by norm_num [traceDisc])
    norm_num [traceOrder, traceDisc, card_variableChange,
      modelFiberCount_three_one] at h3
    norm_num [traceOrder, traceDisc, card_variableChange,
      modelFiberCount_three_two] at h8
    norm_num [traceOrder, traceDisc, card_variableChange,
      modelFiberCount_three_three] at h11
    norm_num [traceOrder, traceDisc, card_variableChange,
      modelFiberCount_three_four] at h12
    exact ⟨h3.symm, h8.symm, h11.symm, h12.symm⟩
  · rintro ⟨h3, h8, h11, h12⟩ t ht
    have ht2 : t ^ 2 < 12 := by
      unfold traceDisc at ht
      norm_num at ht ⊢
      linarith
    have hlow : -3 ≤ t := by
      by_contra h
      have hle : t ≤ -4 := by omega
      nlinarith [sq_nonneg (t + 4)]
    have hhigh : t ≤ 3 := by
      by_contra h
      have hge : 4 ≤ t := by omega
      nlinarith [sq_nonneg (t - 4)]
    interval_cases t <;>
      norm_num [traceDisc, traceOrder, card_variableChange,
        modelFiberCount_three_one, modelFiberCount_three_two,
        modelFiberCount_three_three, modelFiberCount_three_four,
        modelFiberCount_three_five, modelFiberCount_three_six,
        modelFiberCount_three_seven, h3, h8, h11, h12]

/-- **The `p = 3` target for the L27 Hurwitz class number, reduced to four
explicit values.**  For the actual `hurwitzDefined classNumber weight`, the
weighted equation-count identity over `F₃` is equivalent to the four arithmetic
facts `H(3) = 1/6`, `H(8) = 1/2`, `H(11) = 1/2`, `H(12) = 2/3`.  No value of
`hurwitzDefined` is assumed. -/
theorem waterhouseModelCount_hurwitzDefined_three_iff
    (classNumber weight : ℤ → ℝ) :
    WaterhouseWeightedModelCount 3 (Fact.out : Nat.Prime 3)
        (hurwitzDefined classNumber weight) ↔
      (hurwitzDefined classNumber weight 3 = 1 / 6 ∧
        hurwitzDefined classNumber weight 8 = 1 / 2 ∧
        hurwitzDefined classNumber weight 11 = 1 / 2 ∧
        hurwitzDefined classNumber weight 12 = 2 / 3) :=
  waterhouseModelCount_three_iff _

/-- The target over `F₃`, read as a raw equation count with the exact `54-fold`
weight `(3 - 1) * 3³`. -/
theorem equationCount_three (t : ℤ) (ht : 0 < traceDisc 3 t) :
    (modelFiberCount 3 (traceOrder 3 t) : ℝ) = (54 : ℝ) * hurwitzH (traceDisc 3 t) := by
  have h := equationCount_of_modelCount (p := 3) (hurwitz := hurwitzH)
    waterhouseWeightedModelCount_three t ht
  norm_num at h ⊢
  exact h

/-! ## Axiom audit -/

#print axioms card_variableChange_eq
#print axioms card_variableChange_pos
#print axioms card_variableChange_ne_one
#print axioms curvePointCount_le
#print axioms sum_modelFiberCount_eq_card
#print axioms sum_weightedCurveCount_eq_card_div
#print axioms modelFiberCount_eq_card_mul_weightedCurveCount
#print axioms weightedCurveCount_eq_zero_iff
#print axioms modelFiberCount_eq_weightedCurveCount_iff
#print axioms modelFiberCount_eq_hurwitz_iff_empty
#print axioms modelFiberCount_three_one
#print axioms modelFiberCount_three_two
#print axioms modelFiberCount_three_three
#print axioms modelFiberCount_three_four
#print axioms modelFiberCount_three_five
#print axioms modelFiberCount_three_six
#print axioms modelFiberCount_three_seven
#print axioms modelFiberCount_div_card_lt_rawCurveCount_of_nonempty
#print axioms rawModelFiberCount_three_false
#print axioms equationCount_of_modelCount
#print axioms waterhouseModelCount_iff_equationCount
#print axioms waterhouseModelCount_iff_classCount
#print axioms deuringWaterhouseClassCount_iff_waterhouseWeighted
#print axioms waterhouseModelCount_of_classCount
#print axioms classCount_of_waterhouseModelCount
#print axioms waterhouseModelCount_hurwitzDefined_iff
#print axioms waterhouseModelCount_hurwitzDefined_of_classical
#print axioms hurwitzClassNumber_seven
#print axioms hurwitzH_seven
#print axioms hurwitzH_four
#print axioms weightedCurveCount_two_one
#print axioms weightedCurveCount_two_two
#print axioms weightedCurveCount_two_three
#print axioms weightedCurveCount_two_four
#print axioms weightedCurveCount_two_five
#print axioms waterhouseWeighted_two
#print axioms waterhouseWeightedModelCount_two
#print axioms waterhouseWeightedModelCount_three
#print axioms waterhouseModelCount_three_iff
#print axioms waterhouseModelCount_hurwitzDefined_three_iff
#print axioms equationCount_three

end

end Cogentic.RandomizedL27WaterhouseProof
