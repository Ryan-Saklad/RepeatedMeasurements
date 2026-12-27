module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerSizes
import Mathlib.Tactic

@[expose] public section

/-! # Finite sample sizes for the effective-count comparison

Reserve two strict margins, one for the local information bound and one
for the mean value theorem. Rounding the desired sample size then costs
at most one at every label. The two margins can be chosen equal.
-/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation

open Finset
open RepeatedMeasurements.Foundations.Probability RepeatedMeasurements.Foundations.Decision

namespace RepeatLower


variable {τ : Type*} [Fintype τ]

/-- Choose one efficiency parameter that works at every label. -/
theorem joint_margin [Nonempty τ] {f : τ → ℝ} (gap : ∀ t, f t < 1) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ t, f t < η * η := by
  obtain ⟨j, _, hj⟩ := exists_max_image univ f univ_nonempty
  let a := max 0 (f j)
  have ha : a < 1 := max_lt zero_lt_one (gap j)
  have h0 : 0 ≤ a := le_max_left _ _
  refine ⟨(1 + a) / 2, by linarith, by linarith, fun t => ?_⟩
  have ht : f t ≤ a := (hj t (mem_univ t)).trans (le_max_right _ _)
  linarith only [ht, sq_pos_of_pos (sub_pos.mpr ha)]

/-- The raw exact-sample error is strictly beaten by the target multiple of the
conditional inverse information, after either rounding of the size. -/
private theorem effective_comparison {C v η q : ℝ} {N m : ℕ}
    (hC : 1 ≤ C) (hv : 1 ≤ v) (hN : 1 < N) (hm0 : 0 < m)
    (close : N * q - 1 < (m : ℝ))
    (large : C * v + η * η < N * (η * η - C * v * (1 - q))) :
    C * ((N - m : ℝ) / (m * (N - 1 : ℝ))) < η * (η / (m * v)) := by
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hn : 0 < (N - 1 : ℝ) := sub_pos.mpr hN'
  have hv' : 0 < v := by linarith
  have hC' : 0 < C := by linarith
  have close' := mul_lt_mul_of_pos_left close (mul_pos hC' hv')
  have h : C * v * (N - m : ℝ) < η * η * (N - 1 : ℝ) := by linarith only [close', large]
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_left h (show 0 < (m : ℝ) by positivity)]

/-- A single population size works for all the finitely many labels and all
rounding outcomes, with any prescribed positive cap on inverse information. -/
theorem effective_sizes {C η cap : ℝ} {q v : τ → ℝ}
    (hC : 1 ≤ C) (hv : ∀ t, 1 ≤ v t) (hη : 0 < η) (hcap : 0 < cap)
    (hq : ∀ t, 0 < q t ∧ q t ≤ 1)
    (gap : ∀ t, C * v t * (1 - q t) < η * η) :
    ∃ N : ℕ, 1 < N ∧ ∀ t z,
      let m := rounded (N * q t) z
      0 < m ∧ m ≤ N ∧ η / (m * v t) ≤ cap ∧
        C * ((N - m : ℝ) / (m * (N - 1 : ℝ))) < η * (η / (m * v t)) := by
  let B (t : τ) := max ((η / cap + 1) / q t)
    ((C * v t + η * η) / (η * η - C * v t * (1 - q t)))
  obtain ⟨b, hb⟩ := (Set.finite_range B).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 b)
  have hN' : 1 < N := by exact_mod_cast (le_max_left (1 : ℝ) b).trans_lt hN
  refine ⟨N, hN', fun t z => ?_⟩
  let m := rounded (N * q t) z
  have big : B t < N := (hb (Set.mem_range_self t)).trans_lt ((le_max_right _ _).trans_lt hN)
  have h₁ := (div_lt_iff₀ (hq t).1).mp ((max_lt_iff.mp big).1)
  have h₂ := (div_lt_iff₀ (sub_pos.mpr (gap t))).mp ((max_lt_iff.mp big).2)
  have close : N * q t - 1 < (m : ℝ) := rounded_lower _ _
  have cap' : η / cap < m := by linarith only [h₁, close]
  have hm0 : 0 < m := by exact_mod_cast (div_pos hη hcap).trans cap'
  have hm : m ≤ N := rounded_upper (by have := (hq t).1; positivity)
    (mul_le_of_le_one_right (by positivity) (hq t).2) z
  refine ⟨hm0, hm, ?_, effective_comparison hC (hv t) hN' hm0 close h₂⟩
  have hm' : 0 < (m : ℝ) := by positivity
  have mul : (m : ℝ) ≤ m * v t := le_mul_of_one_le_right hm'.le (hv t)
  rw [div_le_iff₀ (hm'.trans_le mul), mul_comm]
  exact (div_le_iff₀ hcap).mp (cap'.le.trans mul)

end RepeatLower

end RepeatedMeasurements.Statistics.Estimation
