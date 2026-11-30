/-
Copyright (c) 2026 Cogentic contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.Rat.Defs
import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-!
# Exact r44 ledger certificate

This file records the binding numerical rows of round `r44` as a self-contained
rational certificate.  It is deliberately independent of the external Lean
ledger: the arithmetic is replayed over `ℚ` with `norm_num`.

The r44 ledger has

* `38` auxiliary (ideal-box) rows which all tie at the cap `19431417 / 10 ^ 7`;
* one rational-entry row with the same value;
* a second residual timer (`timerTwo` in the external ledger) whose exact value
  is `893139415465061059536399992763884381 /
  459636810853649745130291200000000000`, i.e. `1.9431416161083763…`;
* the previous-round runner-up ceilings `7773 / 4000` (r42) and `38863 / 20000`
  (r43);
* the exclusion floor `3886273 / 2000000`.

The results below prove that the maximum row is exactly the cap, that the
residual timer is strictly below it, and that the exclusion gap is
`13 / 2500000`.  The `38`-fold tie is stated for a replicated list rather than
as `38` separate numerals.

`R44LedgerInput` packages the numerical premises that a later analytic
endpoint proof must supply, and `R44LedgerInput.bound_shape` derives the
`1.9431417` bound shape from them.

No `sorry`, `admit`, `axiom`, or `native_decide` is used.
-/

namespace Cogentic.RandomizedR44Ledger

/-! ## The exact constants -/

/-- The r44 cap, `1.9431417`. -/
def r44Cap : ℚ := 19431417 / 10 ^ 7

/-- The second residual timer of the r44 ledger (`timerTwo`), exactly.  Its
decimal expansion starts `1.9431416161083763`. -/
def r44Timer : ℚ :=
  893139415465061059536399992763884381 /
    459636810853649745130291200000000000

/-- The r44 exclusion floor, `1.9431365`. -/
def r44Exclusion : ℚ := 3886273 / 2000000

/-- The r42 runner-up ceiling, `1.94325`. -/
def r42RunnerUp : ℚ := 7773 / 4000

/-- The r43 runner-up ceiling, `1.94315`. -/
def r43RunnerUp : ℚ := 38863 / 20000

/-! ## The tied rows -/

/-- The common value of the `38` auxiliary rows and of the rational entry. -/
def r44RowValue : ℚ := r44Cap

/-- The `38` auxiliary rows, represented generically as a list of equal values. -/
def r44AuxiliaryRows : List ℚ := List.replicate 38 r44RowValue

/-- The rational-entry row. -/
def r44RationalEntry : ℚ := r44RowValue

/-- The `38` auxiliary rows together with the rational entry: `39` tied rows. -/
def r44EntryRows : List ℚ := r44AuxiliaryRows ++ [r44RationalEntry]

/-- The full r44 row list, including the second residual timer. -/
def r44Rows : List ℚ := r44EntryRows ++ [r44Timer]

theorem r44AuxiliaryRows_length : r44AuxiliaryRows.length = 38 := rfl

/-- The `38`-fold tie, proved generically for every member of the replicated
list. -/
theorem r44AuxiliaryRows_tie :
    ∀ x ∈ r44AuxiliaryRows, x = r44Cap := by
  intro x hx
  simpa [r44AuxiliaryRows, r44RowValue] using hx

theorem r44AuxiliaryRows_eq :
    r44AuxiliaryRows = List.replicate 38 r44Cap := rfl

theorem r44RationalEntry_tie : r44RationalEntry = r44Cap := rfl

theorem r44EntryRows_length : r44EntryRows.length = 39 := by
  simp [r44EntryRows, r44AuxiliaryRows]

theorem r44Rows_length : r44Rows.length = 40 := by
  simp [r44Rows, r44EntryRows, r44AuxiliaryRows]

/-- The `38` auxiliary rows and the rational entry all tie at the cap. -/
theorem r44EntryRows_tie :
    ∀ x ∈ r44EntryRows, x = r44Cap := by
  intro x hx
  simp only [r44EntryRows, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false] at hx
  rcases hx with hx | rfl
  · exact r44AuxiliaryRows_tie x hx
  · rfl

/-! ## Generic maximum lemmas -/

/-- If every entry of a rational list is at most `c` and `c` is nonnegative,
then its running maximum is at most `c`. -/
theorem foldr_max_le {l : List ℚ} {c : ℚ}
    (h : ∀ x ∈ l, x ≤ c) (h0 : 0 ≤ c) : l.foldr max 0 ≤ c := by
  induction l with
  | nil => exact h0
  | cons a t ih =>
      simp only [List.foldr_cons]
      apply max_le
      · exact h a (by simp)
      · exact ih (fun x hx => h x (by simp [hx]))

/-- A member of a rational list is at most its running maximum. -/
theorem le_foldr_max {l : List ℚ} {c : ℚ} (h : c ∈ l) :
    c ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons a t ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | hx
      · exact le_max_left _ _
      · exact (ih hx).trans (le_max_right _ _)

/-! ## Numeric comparisons -/

theorem r44Timer_lt_cap : r44Timer < r44Cap := by
  norm_num [r44Timer, r44Cap]

/-- The exact timer lies in the decimal interval beginning
`1.943141616108376`. -/
theorem r44Timer_decimal_bracket :
    (1943141616108376 / 10 ^ 15 : ℚ) < r44Timer ∧
      r44Timer < (1943141616108377 / 10 ^ 15 : ℚ) := by
  constructor <;> norm_num [r44Timer]

theorem r44Exclusion_gap :
    r44Cap - r44Exclusion = 13 / 2500000 := by
  norm_num [r44Cap, r44Exclusion]

theorem r44Exclusion_lt_timer : r44Exclusion < r44Timer := by
  norm_num [r44Exclusion, r44Timer]

theorem r44Cap_lt_r43RunnerUp : r44Cap < r43RunnerUp := by
  norm_num [r44Cap, r43RunnerUp]

theorem r43RunnerUp_lt_r42RunnerUp : r43RunnerUp < r42RunnerUp := by
  norm_num [r43RunnerUp, r42RunnerUp]

theorem r43RunnerUp_sub_r44Cap :
    r43RunnerUp - r44Cap = 83 / 10 ^ 7 := by
  norm_num [r43RunnerUp, r44Cap]

theorem r42RunnerUp_sub_r43RunnerUp :
    r42RunnerUp - r43RunnerUp = 1 / 10000 := by
  norm_num [r42RunnerUp, r43RunnerUp]

theorem r42RunnerUp_sub_r44Cap :
    r42RunnerUp - r44Cap = 1083 / 10 ^ 7 := by
  norm_num [r42RunnerUp, r44Cap]

theorem r44Timer_lt_r43RunnerUp : r44Timer < r43RunnerUp :=
  r44Timer_lt_cap.trans r44Cap_lt_r43RunnerUp

/-! ## The row maximum -/

theorem r44Rows_bound : ∀ x ∈ r44Rows, x ≤ r44Cap := by
  intro x hx
  simp only [r44Rows, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false] at hx
  rcases hx with hx | rfl
  · exact le_of_eq (r44EntryRows_tie x hx)
  · exact r44Timer_lt_cap.le

theorem r44Cap_mem_rows : r44Cap ∈ r44Rows := by
  simp [r44Rows, r44EntryRows, r44AuxiliaryRows, r44RationalEntry, r44RowValue]

/-- The maximum row is exactly the r44 cap. -/
theorem r44Rows_max : r44Rows.foldr max 0 = r44Cap := by
  apply le_antisymm
  · exact foldr_max_le r44Rows_bound (by norm_num [r44Cap])
  · exact le_foldr_max r44Cap_mem_rows

/-- The maximum row, written as the decimal cap `1.9431417`. -/
theorem r44_max_row_eq :
    r44Rows.foldr max 0 = (19431417 : ℚ) / 10 ^ 7 :=
  r44Rows_max

/-! ## The bound shape -/

/-- The numerical shape of the r44 endpoint certificate: a maximum row at the
cap, every row below it, a strictly smaller residual timer, and an exclusion
floor whose distance to the cap is `13 / 2500000`. -/
def R44BoundShape (rows : List ℚ) (timer exclusion : ℚ) : Prop :=
  rows.foldr max 0 = r44Cap ∧
    (∀ x ∈ rows, x ≤ r44Cap) ∧
      timer < r44Cap ∧
        r44Cap - exclusion = 13 / 2500000 ∧
          exclusion < timer

theorem r44_bound_shape : R44BoundShape r44Rows r44Timer r44Exclusion :=
  ⟨r44Rows_max, r44Rows_bound, r44Timer_lt_cap, r44Exclusion_gap,
    r44Exclusion_lt_timer⟩

/-! ## The ledger interface -/

/-- The analytic and numerical premises of a ledger-level r44 endpoint.

A later endpoint proof supplies the complete row list, the second residual
timer and the exclusion floor, together with the fact that the cap is attained
and bounds every row.  The ledger then checks the arithmetic consequences. -/
structure R44LedgerInput where
  /-- The complete list of r44 cost rows. -/
  rows : List ℚ
  /-- Every row is at most the r44 cap. -/
  rows_bound : ∀ x ∈ rows, x ≤ r44Cap
  /-- The cap is attained by one of the rows. -/
  rows_has_cap : r44Cap ∈ rows
  /-- The second residual timer. -/
  timer : ℚ
  /-- The timer is strictly below the cap. -/
  timer_lt_cap : timer < r44Cap
  /-- The exclusion floor. -/
  exclusion : ℚ
  /-- The exclusion gap is `13 / 2500000`. -/
  exclusion_gap : r44Cap - exclusion = 13 / 2500000
  /-- The exclusion floor is below the residual timer. -/
  exclusion_lt_timer : exclusion < timer
  /-- The r42 runner-up ceiling. -/
  runnerUp42 : ℚ
  runnerUp42_eq : runnerUp42 = 7773 / 4000
  /-- The r43 runner-up ceiling. -/
  runnerUp43 : ℚ
  runnerUp43_eq : runnerUp43 = 38863 / 20000

namespace R44LedgerInput

/-- The input already determines the maximum row. -/
theorem max_eq_cap (I : R44LedgerInput) : I.rows.foldr max 0 = r44Cap :=
  le_antisymm
    (foldr_max_le I.rows_bound (by norm_num [r44Cap]))
    (le_foldr_max I.rows_has_cap)

/-- The `1.9431417` bound shape follows from the ledger input. -/
theorem bound_shape (I : R44LedgerInput) :
    R44BoundShape I.rows I.timer I.exclusion :=
  ⟨I.max_eq_cap, I.rows_bound, I.timer_lt_cap, I.exclusion_gap,
    I.exclusion_lt_timer⟩

/-- The explicit numerical bound shape, including the r42/r43 runner-up
ordering. -/
theorem bound_shape_explicit (I : R44LedgerInput) :
    I.rows.foldr max 0 = (19431417 : ℚ) / 10 ^ 7 ∧
      (∀ x ∈ I.rows, x ≤ (19431417 : ℚ) / 10 ^ 7) ∧
        I.timer < (19431417 : ℚ) / 10 ^ 7 ∧
          I.runnerUp43 = (38863 : ℚ) / 20000 ∧
            I.runnerUp42 = (7773 : ℚ) / 4000 ∧
              I.timer < I.runnerUp43 ∧ I.runnerUp43 < I.runnerUp42 := by
  have hmax : I.rows.foldr max 0 = (19431417 : ℚ) / 10 ^ 7 := by
    simpa [r44Cap] using I.max_eq_cap
  have hbound : ∀ x ∈ I.rows, x ≤ (19431417 : ℚ) / 10 ^ 7 := by
    simpa [r44Cap] using I.rows_bound
  have htimer : I.timer < (19431417 : ℚ) / 10 ^ 7 := by
    simpa [r44Cap] using I.timer_lt_cap
  have hcap_lt : (19431417 : ℚ) / 10 ^ 7 < I.runnerUp43 := by
    rw [I.runnerUp43_eq]
    simpa [r44Cap, r43RunnerUp] using r44Cap_lt_r43RunnerUp
  have hrunner : I.runnerUp43 < I.runnerUp42 := by
    rw [I.runnerUp43_eq, I.runnerUp42_eq]
    exact r43RunnerUp_lt_r42RunnerUp
  exact ⟨hmax, hbound, htimer, I.runnerUp43_eq, I.runnerUp42_eq,
    htimer.trans hcap_lt, hrunner⟩

end R44LedgerInput

/-- The concrete r44 ledger satisfies the interface. -/
def r44LedgerInput : R44LedgerInput where
  rows := r44Rows
  rows_bound := r44Rows_bound
  rows_has_cap := r44Cap_mem_rows
  timer := r44Timer
  timer_lt_cap := r44Timer_lt_cap
  exclusion := r44Exclusion
  exclusion_gap := r44Exclusion_gap
  exclusion_lt_timer := r44Exclusion_lt_timer
  runnerUp42 := r42RunnerUp
  runnerUp42_eq := rfl
  runnerUp43 := r43RunnerUp
  runnerUp43_eq := rfl

/-- The concrete r44 ledger yields the `1.9431417` bound shape. -/
theorem r44_ledger_bound_shape :
    R44BoundShape r44Rows r44Timer r44Exclusion :=
  r44LedgerInput.bound_shape

/-- The concrete r44 ledger yields the explicit numerical bound, with the
runner-up ceilings of r42 and r43 above the new cap. -/
theorem r44_ledger_bound_shape_explicit :
    r44Rows.foldr max 0 = (19431417 : ℚ) / 10 ^ 7 ∧
      (∀ x ∈ r44Rows, x ≤ (19431417 : ℚ) / 10 ^ 7) ∧
        r44Timer < (19431417 : ℚ) / 10 ^ 7 ∧
          r43RunnerUp = (38863 : ℚ) / 20000 ∧
            r42RunnerUp = (7773 : ℚ) / 4000 ∧
              r44Timer < r43RunnerUp ∧ r43RunnerUp < r42RunnerUp := by
  have h := r44LedgerInput.bound_shape_explicit
  simpa [r44LedgerInput] using h

#print axioms r44Rows_max
#print axioms r44_bound_shape
#print axioms R44LedgerInput.bound_shape_explicit

end Cogentic.RandomizedR44Ledger
