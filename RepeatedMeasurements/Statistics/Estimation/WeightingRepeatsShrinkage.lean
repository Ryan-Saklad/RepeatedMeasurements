module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsShrinkageStatement
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsClasses
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

@[expose] public section

/-! # The finite-design improvement from shrinkage -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

namespace RepeatAnalysis

open RepeatedMeasurements.Foundations.Choice (boolSign)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Complete the square in the conditional bias. -/
theorem shrink_intercept {C : ℝ} (hC : 1 < C) (s x t : ℝ) :
    (s * x + (s - 1) * t) ^ 2 ≤ s ^ 2 * C * x ^ 2 + C / (C - 1) * (1 - s) ^ 2 * t ^ 2 := by
  have hd : 0 < C - 1 := sub_pos.mpr hC
  field_simp
  nlinarith only [sq_nonneg (s * (C - 1) * x + (1 - s) * t)]

theorem shrink_identity {C M R : ℝ} (hC : 1 < C) (hM : 0 < M) (hR : 0 ≤ R) :
    let s := M / (M + (C - 1) * R)
    s ^ 2 * C * R + C / (C - 1) * (1 - s) ^ 2 * M = C * R / (1 + (C - 1) * R / M) := by
  have hd : 0 < C - 1 := sub_pos.mpr hC
  have ht : 0 < M + (C - 1) * R := by positivity
  rw [show 1 + (C - 1) * R / M = (M + (C - 1) * R) / M by field_simp]
  dsimp
  field_simp
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem mean_cube {P : ι → Measure ℝ} (hP : P ∈ outcomeLawsBelow {fun _ => 1}) (i : ι) :
    |∫ t, t ∂P i| ≤ 1 := by
  obtain ⟨R, hR⟩ := comparison_laws hP
  have hs := (ProbabilityTheory.variance_nonneg _ _).trans (hR i).2.2.2.2
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

end RepeatAnalysis

open RepeatAnalysis

/-- Shrinking a transferred method improves the universal factor whenever
the exact risk bound is strictly positive and the factor exceeds one. -/
theorem weightingRepeatsShrinkage : WeightingRepeatsShrinkage := by
  intro Ω ι _ _ _ p A b k C hp h hk hC Q R M hR hM he hm
  let s := M / (M + (C - 1) * R)
  have hc : 0 < C := zero_lt_one.trans hC
  have hd : 0 < C - 1 := sub_pos.mpr hC
  refine ⟨fun ω => continuous_const.mul (continuous_repeated (Q ω)), ?_, ?_⟩
  · intro P hP
    have ht := scaled_transfer hp.nonneg h hk hC.le Q he (shrink_intercept hC s) hP
    exact ⟨ht.1, ht.2.trans ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hm _ (mean_cube hP))
        (show 0 ≤ C / (C - 1) * (1 - s) ^ 2 by positivity))).trans_eq (shrink_identity hC hM hR))⟩
  · intro hR'
    exact div_lt_self (by positivity) (lt_add_of_pos_right _ (by positivity))

end

end RepeatedMeasurements.Statistics.Estimation
