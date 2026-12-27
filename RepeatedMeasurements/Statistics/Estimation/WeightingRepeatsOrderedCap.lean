module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedMoments
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsDependentVector
import Mathlib.Tactic

@[expose] public section

/-! # Risk comparison for generalized least squares summaries -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

open RepeatAnalysis RepeatDirections

theorem weightingRepeatsOrdered : WeightingRepeatsOrdered := by
  intro Ω ι X _ _ _ _ p A b k K hk G C hp h hpos hG hd hC Q R he P Y m hP
  have h0 (x t : ℝ) : ((1 : ℝ) * x + (1 - 1) * t) ^ 2 ≤ 1 ^ 2 * C * x ^ 2 + 0 * t ^ 2 := by
    simpa using le_mul_of_one_le_left (sq_nonneg x) hC
  simpa only [one_mul, one_pow, zero_mul, add_zero] using
    RepeatAnalysis.summarized hp.nonneg h hk hpos hC Q he h0 (hP.scored hG hd)

theorem weightingRepeatsOrderedVector : WeightingRepeatsOrderedVector := by
  intro Ω ι κ X _ _ _ _ _ p A B L k K hk G C hp hL h hpos hG hd hC Q R he P Y m hP
  have h0 (x t : ℝ) : ((1 : ℝ) * x + (1 - 1) * t) ^ 2 ≤ 1 ^ 2 * C * x ^ 2 + 0 * t ^ 2 := by
    simpa using le_mul_of_one_le_left (sq_nonneg x) hC
  simpa only [one_smul, one_mul, one_pow, zero_mul, add_zero] using
    summarized_scaled hp.nonneg hL h hk hpos hC Q he h0 (hP.scored hG hd)

theorem weightingRepeatsOrderedVectorShrinkage : WeightingRepeatsOrderedVectorShrinkage := by
  intro Ω ι κ X _ _ _ _ _ p A B L k K hk G C hp hL h hpos hG hd hC Q R M hR hM he hm
    s T P Y m hP
  have hc : 0 < C := zero_lt_one.trans hC
  have hd' : 0 < C - 1 := sub_pos.mpr hC
  have ht := summarized_scaled hp.nonneg hL h hk hpos hC.le Q he (shrink_intercept hC s)
    (hP.scored hG hd)
  exact ⟨ht.1, ht.2.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hm _ hP.unit)
      (show 0 ≤ C / (C - 1) * (1 - s) ^ 2 by positivity))).trans_eq (shrink_identity hC hM hR))⟩

end

end RepeatedMeasurements.Statistics.Estimation
