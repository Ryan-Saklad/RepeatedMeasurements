module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsPrefixMoments
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

@[expose] public section

/-! # A centered score with the effective information at zero -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

namespace RepeatUrn

open RepeatedMeasurements.Foundations.Choice

variable {r : ℝ} {k : ℕ}

/-- The score is written using the relative mass. This also assigns
finite values to words outside the support at perfect correlation. -/
def score (r : ℝ) (k : ℕ) (x : ℝ) (y : Fin k → Bool) : ℝ :=
  (first r k (signs y) + 2 * x * second r k (signs y)) / relative r x k (signs y)

def information (r : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  expectation (mass r k x) fun y => score r k x y ^ 2

theorem derivative {x : ℝ} {y : Fin k → Bool}
    (h : 0 < relative r x k (signs y)) :
    HasDerivAt (fun t => mass r k t y) (mass r k x y * score r k x y) x := by
  let a := first r k (signs y)
  let b := second r k (signs y)
  have ht := (((hasDerivAt_id' x).mul_const a).const_add 1).add
    (((hasDerivAt_id' x).pow 2).mul_const b)
  have he : mass r k x y * score r k x y = base r k y * (a + 2 * x * b) := by
    rw [mass, score, mul_assoc, mul_div_cancel₀ _ h.ne']
  rw [he]
  simpa [mass, relative, a, b] using ht.const_mul (base r k y)

theorem centered (hr : 0 ≤ r) {x : ℝ}
    (h : ∀ y : Fin k → Bool, 0 < relative r x k (signs y)) :
    expectation (mass r k x) (score r k x) = 0 := by
  have ht : HasDerivAt (fun t => ∑ y, mass r k t y) (expectation (mass r k x) (score r k x)) x :=
    HasDerivAt.fun_sum (fun y _ => derivative (h y))
  simp_rw [normalized hr] at ht
  exact ht.unique (hasDerivAt_const x 1)

theorem information_at_zero (hr : 0 ≤ r) (k : ℕ) :
    information r k 0 = effectiveCount r k := by
  have hs : information r k 0 = expectation (base r k) (fun y => (signs y) ^ 2) /
      effect r k ^ 2 := by
    simp [information, score, expectation, first, div_pow, ← sum_div, ← mul_div_assoc]
  rw [hs, sum_second hr]
  by_cases hk : k = 0
  · simp [hk]
  have h := effect_pos hr (Nat.pos_of_ne_zero hk)
  change (k : ℝ) * effect r k / effect r k ^ 2 = k / effect r k
  field_simp

open scoped Topology

theorem info_continuous (r : ℝ) (k : ℕ) : ContinuousAt (information r k) 0 := by
  have hs (y : Fin k → Bool) : ContinuousAt (fun x => score r k x y) 0 := by
    unfold score
    apply ContinuousAt.div
    · fun_prop
    · unfold relative; fun_prop
    · simp
  have hm (y : Fin k → Bool) : ContinuousAt (fun x => mass r k x y) 0 := by
    unfold mass relative
    fun_prop
  exact tendsto_finsetSum _ fun y _ => (hm y).mul ((hs y).pow 2)

theorem information_bound (hr : 0 ≤ r) {η : ℝ} (hη : 0 < η) (hη' : η < 1) (k : ℕ) :
    ∀ᶠ x in 𝓝 (0 : ℝ), information r k x ≤ effectiveCount r k / η := by
  by_cases hk : k = 0
  · subst k
    exact .of_forall fun x => by simp [information, expectation, score, signs, first, second]
  have ht : information r k 0 < effectiveCount r k / η := by
    rw [information_at_zero hr, lt_div_iff₀ hη]
    exact mul_lt_of_lt_one_right (effectiveCount_pos hr (Nat.pos_of_ne_zero hk)) hη'
  exact ((info_continuous r k).eventually (gt_mem_nhds ht)).mono fun _ h => le_of_lt h

theorem admissible (hr : 0 ≤ r) {η : ℝ} (hη : 0 < η) (hη' : η < 1) (K : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ {k : ℕ} {x : ℝ}, k ≤ K → |x| ≤ δ →
      (∀ y : Fin k → Bool, 0 < relative r x k (signs y)) ∧
      information r k x ≤ effectiveCount r k / η := by
  have ht (k : ℕ) (y : Fin k → Bool) :
      ∀ᶠ x in 𝓝 (0 : ℝ), 0 < relative r x k (signs y) := by
    have hc : ContinuousAt (fun x => relative r x k (signs y)) 0 := by unfold relative; fun_prop
    exact continuousAt_const.eventually_lt hc (by simp)
  have hall : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ i : Fin (K + 1),
      (∀ y : Fin i.val → Bool, 0 < relative r x i.val (signs y)) ∧
      information r i.val x ≤ effectiveCount r i.val / η :=
    eventually_all.mpr fun i => (eventually_all.mpr (ht i.val)).and
      (information_bound hr hη hη' i.val)
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨min 1 (ε / 2), by positivity, min_le_left _ _, ?_⟩
  intro k x hk hx
  exact he (by rw [Real.dist_eq, sub_zero]; linarith [hx.trans (min_le_right _ _)]) ⟨k, Nat.lt_succ_of_le hk⟩

end RepeatUrn
end

end RepeatedMeasurements.Statistics.Estimation
