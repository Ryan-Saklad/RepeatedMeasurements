module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsRecords
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsCovariance
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsPlan
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

@[expose] public section

/-! # Variance budget for the repeated method on one draw -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

namespace RepeatPlan

variable {ι : Type*} [Fintype ι] {P : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (P i)]
    {A : Finset ι} {Q : (↥A → ℝ) → ℝ}

/-- A square completion. The excess is d times the nonnegative variance
of F minus the auxiliary target. No division by d occurs. -/
private theorem error_decomposition (hP : ∀ i, MemLp (fun t => t) 2 (P i))
    (hm : Measurable Q) (hQ : MemLp (fun y : ι → ℝ => Q fun j => y j) 2 (Measure.pi P))
    {b u : ι → ℝ} {d : ℝ} (h : ∀ i ∈ A, b i = d * u i) :
    (∫ y, (Q (fun j => y j) - ∑ i, b i * y i) ^ 2 ∂Measure.pi P) +
      ∑ i, (d * u i ^ 2 - b i ^ 2) * Var[fun t => t; P i] =
      ((∫ y, Q (fun j => y j) ∂Measure.pi P) - ∑ i, b i * ∫ t, t ∂P i) ^ 2 +
      (1 - d) * Var[fun y => Q (fun j => y j); Measure.pi P] +
      d * Var[fun y => Q (fun j => y j) - ∑ i, u i * y i; Measure.pi P] := by
  have hv := variance_eq_sub (X := fun y : ι → ℝ => Q (fun j => y j) - ∑ i, b i * y i)
    (hQ.sub (target_lp hP b))
  rw [variance_fun_sub hQ (target_lp hP b), covariance_factor hP hm hQ h,
    integral_sub (hQ.integrable one_le_two) ((target_lp hP b).integrable one_le_two),
    target_mean hP, target_variance hP b] at hv
  simp only [Pi.pow_apply] at hv
  have hs :
      (∑ i, (d * u i ^ 2 - b i ^ 2) * Var[fun t => t; P i]) =
        d * (∑ i, u i ^ 2 * Var[fun t => t; P i]) -
          ∑ i, b i ^ 2 * Var[fun t => t; P i] := by
    simp only [sub_mul, mul_assoc, sum_sub_distrib, mul_sum]
  rw [hs, variance_fun_sub hQ (target_lp hP u), target_variance hP u]
  linarith only [hv]

/-- The signed correction at a draw need not be nonpositive. It will
cancel across draws by the design inequalities, separately at each site. -/
theorem comparison_at_draw (hP : ∀ i, MemLp (fun t => t) 2 (P i))
    (hm : Measurable Q) (hQ : MemLp (fun y : ι → ℝ => Q fun j => y j) 2 (Measure.pi P))
    {b u : ι → ℝ} {d C : ℝ} (h : ∀ i ∈ A, b i = d * u i)
    {k : ℕ} (hk : 0 < k) (hC : 1 ≤ C) (hd : 0 ≤ d)
    (hc : 1 / (k : ℝ) ≤ C * (1 - d)) :
    (∫ y, ((∑ s : Fin k, (1 / (k : ℝ)) * Q (fun j => y (j, s))) -
      ∑ i, b i * ∫ t, t ∂P i) ^ 2 ∂(Measure.pi fun l : ↥A × Fin k => P l.1)) ≤
    C * ((∫ y, (Q (fun j => y j) - ∑ i, b i * y i) ^ 2 ∂Measure.pi P) +
      ∑ i, (d * u i ^ 2 - b i ^ 2) * Var[fun t => t; P i]) := by
  rw [repeated_error hm hQ hk, error_decomposition hP hm hQ h, mul_add, mul_add C]
  refine le_trans (add_le_add (le_mul_of_one_le_left (sq_nonneg _) hC) ?_)
    (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hC)
      (mul_nonneg hd (variance_nonneg _ _))))
  rw [← mul_assoc C]
  exact mul_le_mul_of_nonneg_right hc (variance_nonneg _ _)

end RepeatPlan

end

end RepeatedMeasurements.Statistics.Estimation
