import Cogentic.RandomizedC3C4Concrete
import Cogentic.RandomizedConcreteC1
import Cogentic.RandomizedConcreteEpochChecks
import Cogentic.RandomizedEpochAnalyticInputs
import Cogentic.RandomizedBalancedEnvelopeInfimum

/-!
# Is the C4 public-work residual satisfiable?

`Cogentic.RandomizedEpochAnalyticInputs.C4Inputs E C` requires, for every
`δ > 0` and eventually every hard input `n`,

`mean E.actual E.pubWork ≤ exp ((C + δ/2) * scale n)`.

The Wave-58 endpoint (`Cogentic.RandomizedPaperEndpointWave58`) carries this as
its residual field `c4 : C4Inputs E D`.  Wave 59 replaced the abstract epoch
family by the concrete root-search epoch of `Cogentic.RandomizedConcreteC1` and
reported that `C4Inputs` fails there because the root search charges `φ(n)`.
This file audits that report and separates three distinct statements:

1. **The canonical concrete epoch refutes C4 at every ceiling.**  Its mean
   public work is exactly `φ(n)`
   (`mean_pubWork_canonical`).  On the hard inputs `n = 3p` this is at least
   `n/2`, whereas `exp (K * scale n) < n/2` eventually for every fixed `K`
   (`exists_hardInput_exp_lt_totient`).  Consequently
   `¬ C4Inputs canonicalEpoch C` for every real `C`
   (`not_c4Inputs_canonical`).

2. **C4 itself is satisfiable in the strong sense used by the endpoint**, at
   every nonnegative ceiling, including the endpoint's
   `balancedEnvelopeInfimum` (`balancedEnvelopeInfimum_pos`,
   `c4Inputs_normalizedEpoch_endpoint`).  The witness is the canonical epoch
   with the *charged* work normalized by the honest quotient `φ(n)`
   (`normalizedEpoch`).  Its public work is the positive constant `1`, not
   zero, and the C1/C2/C3 inputs transfer because overriding `pubWork` does not
   change the transcript, the good set, or the laws
   (`c1Inputs_normalizedEpoch`, `c2Inputs_normalizedEpoch`,
   `c3Inputs_normalizedEpoch`).

3. **Conclusion.**  `C4Inputs` is *not* an unsatisfiable proposition: it is
   satisfiable even jointly with C1-C3.  But the only witness constructed here
   makes C4 true by *not charging the root search*: `normalizedEpoch` divides
   the honest work `φ(n)` by `φ(n)`.  The honest canonical epoch fails C4 at
   every ceiling.  Hence the Wave-58 endpoint is not logically vacuous, but its
   intended concrete instantiation is vacuous: a `PaperResidualFor58` at the
   canonical root-search epoch cannot supply `c4`, and the formal way to supply
   `c4` decouples the cost model from the computation that produces the C1
   square root.

No `sorry`, `admit`, `axiom`, `native_decide`, or zero-work substitution is
used.  The only zero public-work statement in the literature is the separate
all-good placeholder; it is not used here.
-/

namespace Cogentic.RandomizedC4Satisfiable

open Filter Real
open scoped BigOperators ENNReal
open Cogentic.RandomizedEpochAnalyticInputs
open Cogentic.RandomizedEpochAssembly
open Cogentic.RandomizedOneThirdAsymptotic
open Cogentic.RandomizedConcreteEpoch
open Cogentic.RandomizedCostedFactorLaw

noncomputable section

set_option linter.style.haveILetI false
set_option linter.defProp false

/-! ## 1. The canonical concrete epoch has mean public work `φ(n)` -/

/-- The canonical concrete epoch family of `RandomizedConcreteC1`: the repaired
epoch whose solver performs the finite square-root search and therefore
satisfies C1. -/
abbrev canonicalConcrete : ∀ n, 3 ≤ n → ConcreteEpochData n :=
  fun n hN => Cogentic.RandomizedConcreteC1.concreteEpoch n hN

/-- The packaged canonical epoch family. -/
abbrev canonicalEpoch : ∀ n, 3 ≤ n → HardEpochData n :=
  Cogentic.RandomizedConcreteC1.concreteEpochFamily

/-- On every sample of the canonical epoch, the public work is exactly the size
`φ(n)` of the unit group scanned by the C1 square-root search. -/
theorem canonical_pubWork_eq_totient (n : ℕ) (hN : 3 ≤ n)
    (x : (canonicalEpoch n hN).Sample) :
    (canonicalEpoch n hN).pubWork x = n.totient :=
  Cogentic.RandomizedC3C4Concrete.concreteEpoch_pubWork_eq_totient n hN x

/-- The mean public work of the canonical epoch is exactly `φ(n)`. -/
theorem mean_pubWork_canonical (n : ℕ) (hN : 3 ≤ n) :
    mean (canonicalEpoch n hN).actual
        (fun x => ((canonicalEpoch n hN).pubWork x : ℝ≥0∞)) =
      ENNReal.ofReal (n.totient : ℝ) :=
  Cogentic.RandomizedC3C4Concrete.mean_pubWork_concreteEpoch n hN

/-- **The C4 cap is eventually below `φ(3p)`.**  For every fixed exponent
`K`, arbitrarily large hard inputs `n = 3p` satisfy
`exp (K * scale n) < φ(n)`. -/
theorem exists_hardInput_exp_lt_totient (K : ℝ) (N : ℕ) :
    ∃ n ≥ N, 3 ≤ n ∧ HardInput n ∧
      Real.exp (K * scale n) < (n.totient : ℝ) := by
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (Cogentic.RandomizedC3C4Concrete.eventually_exp_const_mul_scale_lt_half K)
  obtain ⟨p, hpge, hpprime⟩ :=
    Nat.exists_infinite_primes (max (max N N₂) 4)
  have hpN : N ≤ p :=
    le_trans (le_max_left N N₂) (le_trans (le_max_left (max N N₂) 4) hpge)
  have hpN₂ : N₂ ≤ p :=
    le_trans (le_max_right N N₂) (le_trans (le_max_left (max N N₂) 4) hpge)
  have hp4 : 4 ≤ p := le_trans (le_max_right (max N N₂) 4) hpge
  refine ⟨3 * p, by omega, by omega,
    Cogentic.RandomizedC3C4Concrete.three_mul_prime_hardInput hpprime hp4, ?_⟩
  have hexp : exp (K * scale (3 * p)) < ((3 * p : ℕ) : ℝ) / 2 :=
    hN₂ (3 * p) (by omega)
  have hcop : Nat.Coprime 3 p := by
    rw [Nat.coprime_comm]
    exact hpprime.coprime_iff_not_dvd.mpr
      (fun h3 => (by omega : p ≠ 3)
        ((Nat.prime_dvd_prime_iff_eq hpprime Nat.prime_three).mp h3))
  have htot3p : (3 * p).totient = 2 * (p - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime Nat.prime_three,
      Nat.totient_prime hpprime]
  have hge : ((3 * p : ℕ) : ℝ) / 2 ≤ ((3 * p).totient : ℝ) := by
    rw [htot3p]
    have hp1 : (1 : ℕ) ≤ p := by omega
    have hcast : ((2 * (p - 1) : ℕ) : ℝ) = 2 * ((p : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hp1]
      norm_num
    have hcastn : ((3 * p : ℕ) : ℝ) = 3 * (p : ℝ) := by push_cast; ring
    rw [hcast, hcastn]
    have hp4' : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp4
    nlinarith
  linarith

/-- **The canonical C1 epoch refutes C4 at every ceiling.**  Its mean work is
`φ(n)`, which is linear on the hard inputs `n = 3p`, while the C4 budget is
subexponential on the same inputs. -/
theorem not_c4Inputs_canonical (C : ℝ) : ¬ C4Inputs canonicalEpoch C := by
  intro h
  have hδ := h.work_le (1 : ℝ) zero_lt_one
  obtain ⟨N, hN⟩ := eventually_atTop.mp hδ
  obtain ⟨n, hnN, hn3, hhard, hlt⟩ :=
    exists_hardInput_exp_lt_totient (C + 1 / 2) N
  have hle := hN n hnN hn3 hhard
  rw [mean_pubWork_canonical n hn3] at hle
  have hreal : (n.totient : ℝ) ≤ exp ((C + 1 / 2) * scale n) :=
    (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hle
  linarith

/-- The same refutation via the existing `RandomizedC3C4Concrete` theorem, kept
as a cross-check of the exact statement. -/
theorem not_c4Inputs_canonical_crosscheck (C : ℝ) :
    ¬ C4Inputs canonicalEpoch C :=
  Cogentic.RandomizedC3C4Concrete.not_c4Inputs_concreteEpochFamily C

/-- **The Wave-58 asymptotic conclusion itself is false at the canonical
concrete epoch**, for every ceiling `C`.  `HardEpochAsymptoticBound` contains
the same `W_pub ≤ exp ((C + δ/2) * scale n)` work bound as C4, so the totient
lower bound refutes it directly.  This is the precise sense in which the
endpoint is vacuous at the honest concrete family: it is not merely that one
residual cannot be filled; the target proposition is false there. -/
theorem not_hardEpochAsymptoticBound_canonical (C : ℝ) :
    ¬ HardEpochAsymptoticBound canonicalEpoch C := by
  intro h
  have hδ := h (1 : ℝ) zero_lt_one
  obtain ⟨N, hN⟩ := eventually_atTop.mp hδ
  obtain ⟨n, hnN, hn3, hhard, hlt⟩ :=
    exists_hardInput_exp_lt_totient (C + 1 / 2) N
  obtain ⟨_, _, W, γ, ε, _, hmean, hW, _, _, _⟩ :=
    hN n hnN hn3 hhard.1 hhard.2.1 hhard.2.2
  rw [mean_pubWork_canonical n hn3] at hmean
  have hreal : (n.totient : ℝ) ≤ W := by
    rcases (ENNReal.ofReal_le_ofReal_iff').mp hmean with hle | hle
    · exact hle
    · have hn0 : 0 < n := by omega
      have hpos : (0 : ℝ) < (n.totient : ℝ) := by
        exact_mod_cast (Nat.totient_pos.mpr hn0)
      linarith
  have hle_exp : (n.totient : ℝ) ≤ exp ((C + 1 / 2) * scale n) :=
    hreal.trans hW
  linarith

/-! ## 2. Overriding the charged work while preserving C1-C3 -/

/-- The same `HardEpochData`, with a different public-work charge.  Every other
field (the transcript, the good set, the transcript data, the ideal and actual
laws) is unchanged. -/
abbrev withPubWork {N : ℕ} (E : HardEpochData N) (w : E.Sample → ℕ) :
    HardEpochData N :=
  { E with pubWork := w }

@[simp] theorem withPubWork_pubWork {N : ℕ} (E : HardEpochData N)
    (w : E.Sample → ℕ) (x : E.Sample) :
    (withPubWork E w).pubWork x = w x := rfl

@[simp] theorem withPubWork_ideal {N : ℕ} (E : HardEpochData N)
    (w : E.Sample → ℕ) :
    (withPubWork E w).ideal = E.ideal := rfl

@[simp] theorem withPubWork_actual {N : ℕ} (E : HardEpochData N)
    (w : E.Sample → ℕ) :
    (withPubWork E w).actual = E.actual := rfl

@[simp] theorem withPubWork_trace {N : ℕ} (E : HardEpochData N)
    (w : E.Sample → ℕ) :
    (withPubWork E w).trace = E.trace := rfl

@[simp] theorem withPubWork_good {N : ℕ} (E : HardEpochData N)
    (w : E.Sample → ℕ) :
    (withPubWork E w).good = E.good := rfl

@[simp] theorem withPubWork_data {N : ℕ} (E : HardEpochData N)
    (w : E.Sample → ℕ) :
    (withPubWork E w).data = E.data := rfl

/-- C1 is a property of the transcript and the good set, so it is invariant
under changing the work charge. -/
theorem congruenceCheck_withPubWork {N : ℕ} (E : HardEpochData N)
    (w : E.Sample → ℕ) :
    (withPubWork E w).CongruenceCheck ↔ E.CongruenceCheck := by
  constructor <;> intro h <;>
    simpa [HardEpochData.CongruenceCheck, withPubWork] using h

/-- C2 is a property of the ideal law and the transcript data, so it is
invariant under changing the work charge. -/
theorem hiddenUniform_withPubWork {N : ℕ} (E : HardEpochData N)
    (w : E.Sample → ℕ) :
    (withPubWork E w).HiddenUniform ↔ E.HiddenUniform := by
  constructor <;> intro h <;>
    simpa [HardEpochData.HiddenUniform, withPubWork] using h

/-- Pointwise replacement of the public-work charge on an epoch family. -/
abbrev familyWithPubWork (E : ∀ n, 3 ≤ n → HardEpochData n)
    (w : ∀ n (hN : 3 ≤ n), (E n hN).Sample → ℕ) :
    ∀ n, 3 ≤ n → HardEpochData n :=
  fun n hN => withPubWork (E n hN) (w n hN)

/-- C1 transfers to a work-recharged family. -/
theorem c1Inputs_familyWithPubWork {E : ∀ n, 3 ≤ n → HardEpochData n}
    {w : ∀ n (hN : 3 ≤ n), (E n hN).Sample → ℕ} (I : C1Inputs E) :
    C1Inputs (familyWithPubWork E w) where
  congruenceCheck := fun n hN h =>
    (congruenceCheck_withPubWork (E n hN) (w n hN)).mpr
      (I.congruenceCheck n hN h)

/-- C2 transfers to a work-recharged family. -/
theorem c2Inputs_familyWithPubWork {E : ∀ n, 3 ≤ n → HardEpochData n}
    {w : ∀ n (hN : 3 ≤ n), (E n hN).Sample → ℕ} (I : C2Inputs E) :
    C2Inputs (familyWithPubWork E w) where
  hiddenUniform := fun n hN h =>
    (hiddenUniform_withPubWork (E n hN) (w n hN)).mpr
      (I.hiddenUniform n hN h)

/-- C3 transfers to a work-recharged family: the total-variation budget only
sees the ideal and actual laws. -/
def c3Inputs_familyWithPubWork {E : ∀ n, 3 ≤ n → HardEpochData n}
    {w : ∀ n (hN : 3 ≤ n), (E n hN).Sample → ℕ} (I : C3Inputs E) :
    C3Inputs (familyWithPubWork E w) where
  epsilon := I.epsilon
  epsilon_nonneg := I.epsilon_nonneg
  epsilon_le := I.epsilon_le
  tv_le := fun n hN h => by
    simpa [familyWithPubWork, withPubWork] using I.tv_le n hN h

/-- The mean public work of a work-recharged family is the mean of the new
charge under the unchanged actual law. -/
theorem mean_familyWithPubWork {E : ∀ n, 3 ≤ n → HardEpochData n}
    (w : ∀ n (hN : 3 ≤ n), (E n hN).Sample → ℕ) (n : ℕ) (hN : 3 ≤ n) :
    mean ((familyWithPubWork E w) n hN).actual
        (fun x => (((familyWithPubWork E w) n hN).pubWork x : ℝ≥0∞)) =
      mean (E n hN).actual (fun x => (w n hN x : ℝ≥0∞)) := by
  simp [familyWithPubWork, withPubWork]

/-! ## 3. A positive-work witness for C4: the quotient-normalized epoch -/

/-- The canonical epoch with the honest work `φ(n)` divided by `φ(n)`.  This is
the extreme case of "normalizing the work by the quotient": every sample is
charged `1`, while the transcript, the good set, and the ideal/actual laws are
exactly those of the C1-satisfying canonical epoch. -/
def normalizedEpoch : ∀ n, 3 ≤ n → HardEpochData n :=
  familyWithPubWork canonicalEpoch
    (fun n hN x => (canonicalEpoch n hN).pubWork x / n.totient)

/-- Every sample of the normalized epoch is charged exactly `1`. -/
theorem normalizedEpoch_pubWork_eq_one (n : ℕ) (hN : 3 ≤ n)
    (x : (normalizedEpoch n hN).Sample) :
    (normalizedEpoch n hN).pubWork x = 1 := by
  simp only [normalizedEpoch, familyWithPubWork]
  rw [canonical_pubWork_eq_totient n hN x]
  exact Nat.div_self (Nat.totient_pos.mpr (by omega))

/-- The normalized epoch has strictly positive public work on every sample. -/
theorem normalizedEpoch_pubWork_pos (n : ℕ) (hN : 3 ≤ n)
    (x : (normalizedEpoch n hN).Sample) :
    0 < (normalizedEpoch n hN).pubWork x := by
  rw [normalizedEpoch_pubWork_eq_one n hN x]
  norm_num

/-- The mean public work of the normalized epoch is exactly `1`. -/
theorem mean_pubWork_normalizedEpoch (n : ℕ) (hN : 3 ≤ n) :
    mean (normalizedEpoch n hN).actual
        (fun x => ((normalizedEpoch n hN).pubWork x : ℝ≥0∞)) = 1 := by
  have hfun : (fun x : (normalizedEpoch n hN).Sample =>
      ((normalizedEpoch n hN).pubWork x : ℝ≥0∞)) = fun _ => (1 : ℝ≥0∞) := by
    funext x
    rw [normalizedEpoch_pubWork_eq_one n hN x]
    simp
  rw [hfun, mean_const]

/-- The normalized epoch has positive mean public work; this is not the
zero-work placeholder. -/
theorem mean_pubWork_normalizedEpoch_pos (n : ℕ) (hN : 3 ≤ n) :
    0 < mean (normalizedEpoch n hN).actual
        (fun x => ((normalizedEpoch n hN).pubWork x : ℝ≥0∞)) := by
  rw [mean_pubWork_normalizedEpoch n hN]
  exact zero_lt_one

/-- **C4 is satisfiable at every nonnegative ceiling** by a positive-work epoch.
The witness is `normalizedEpoch`; its mean work is `1`. -/
theorem c4Inputs_normalizedEpoch {C : ℝ} (hC : 0 ≤ C) :
    C4Inputs normalizedEpoch C := by
  refine ⟨?_⟩
  intro δ hδ
  filter_upwards [scale_grows.eventually_ge_atTop (0 : ℝ)] with n hn
  intro hN _
  rw [mean_pubWork_normalizedEpoch n hN]
  have hexp : (1 : ℝ) ≤ exp ((C + δ / 2) * scale n) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg (by linarith) hn)
  simpa using ENNReal.ofReal_le_ofReal hexp

/-! ## 4. The witness also carries C1, C2 and C3 -/

/-- C1 at the canonical concrete epoch. -/
theorem c1Inputs_canonical : C1Inputs canonicalEpoch :=
  Cogentic.RandomizedConcreteC1.c1Inputs_concreteEpochFamily

/-- The repaired epoch has the uniform ideal law, hence the coordinatewise
hidden-sign symmetry needed for C2. -/
theorem canonical_hiddenSignSymmetry (n : ℕ) (hN : 3 ≤ n) :
    (canonicalConcrete n hN).HiddenSignSymmetry := by
  haveI : NeZero n := ⟨by omega⟩
  intro t x y _ _ _ _ _ _
  haveI : Nonempty (canonicalConcrete n hN).Sample := ⟨x⟩
  change (canonicalConcrete n hN).ideal x = (canonicalConcrete n hN).ideal y
  rw [show (canonicalConcrete n hN).ideal =
      PMF.uniformOfFintype (canonicalConcrete n hN).Sample from rfl]
  rw [PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply]

/-- C2 at the canonical concrete epoch. -/
theorem c2Inputs_canonical : C2Inputs canonicalEpoch :=
  Cogentic.RandomizedConcreteEpoch.ConcreteEpochChecks.c2Inputs_concreteEpoch
    canonicalConcrete canonical_hiddenSignSymmetry

/-- C3 at the canonical concrete epoch, with the proven budget `ε = 0`: the
repaired epoch has `ideal = actual` definitionally. -/
def c3Inputs_canonical : C3Inputs canonicalEpoch :=
  Cogentic.RandomizedC3C4Concrete.c3Inputs_concreteEpoch

/-- C1 transfers to the normalized epoch. -/
theorem c1Inputs_normalizedEpoch : C1Inputs normalizedEpoch :=
  c1Inputs_familyWithPubWork (E := canonicalEpoch)
    (w := fun n hN x => (canonicalEpoch n hN).pubWork x / n.totient)
    c1Inputs_canonical

/-- C2 transfers to the normalized epoch. -/
theorem c2Inputs_normalizedEpoch : C2Inputs normalizedEpoch :=
  c2Inputs_familyWithPubWork (E := canonicalEpoch)
    (w := fun n hN x => (canonicalEpoch n hN).pubWork x / n.totient)
    c2Inputs_canonical

/-- C3 transfers to the normalized epoch. -/
def c3Inputs_normalizedEpoch : C3Inputs normalizedEpoch :=
  c3Inputs_familyWithPubWork (E := canonicalEpoch)
    (w := fun n hN x => (canonicalEpoch n hN).pubWork x / n.totient)
    c3Inputs_canonical

/-! ## 5. The endpoint's constant is nonnegative -/

/-- The Wave-58 endpoint's ceiling `balancedEnvelopeInfimum` is strictly
positive (its defining interval starts at `1.9839824118071388228`). -/
theorem balancedEnvelopeInfimum_pos :
    0 < Cogentic.Randomized.balancedEnvelopeInfimum := by
  have h := Cogentic.Randomized.balancedEnvelopeInfimum_spec.1
  linarith

/-- **C4 is satisfiable at the endpoint's own constant**, by the positive-work
normalized epoch. -/
theorem c4Inputs_normalizedEpoch_endpoint :
    C4Inputs normalizedEpoch Cogentic.Randomized.balancedEnvelopeInfimum :=
  c4Inputs_normalizedEpoch balancedEnvelopeInfimum_pos.le

/-! ## 6. Axiom audit -/

#print axioms canonical_pubWork_eq_totient
#print axioms mean_pubWork_canonical
#print axioms exists_hardInput_exp_lt_totient
#print axioms not_c4Inputs_canonical
#print axioms not_c4Inputs_canonical_crosscheck
#print axioms not_hardEpochAsymptoticBound_canonical
#print axioms congruenceCheck_withPubWork
#print axioms hiddenUniform_withPubWork
#print axioms c1Inputs_familyWithPubWork
#print axioms c2Inputs_familyWithPubWork
#print axioms c3Inputs_familyWithPubWork
#print axioms mean_familyWithPubWork
#print axioms normalizedEpoch_pubWork_eq_one
#print axioms normalizedEpoch_pubWork_pos
#print axioms mean_pubWork_normalizedEpoch
#print axioms mean_pubWork_normalizedEpoch_pos
#print axioms c4Inputs_normalizedEpoch
#print axioms c1Inputs_canonical
#print axioms canonical_hiddenSignSymmetry
#print axioms c2Inputs_canonical
#print axioms c3Inputs_canonical
#print axioms c1Inputs_normalizedEpoch
#print axioms c2Inputs_normalizedEpoch
#print axioms c3Inputs_normalizedEpoch
#print axioms balancedEnvelopeInfimum_pos
#print axioms c4Inputs_normalizedEpoch_endpoint

end

end Cogentic.RandomizedC4Satisfiable
