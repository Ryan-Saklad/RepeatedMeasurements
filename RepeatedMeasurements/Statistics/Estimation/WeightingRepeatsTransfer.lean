module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsComparison
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

@[expose] public section

/-! # Repeated readings compared with a random exact population -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

namespace RepeatPlan

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] {p : Ω → ℝ} {A : Ω → Finset ι}
    {b : Ω → ι → ℝ} {P : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (P i)]
    {Q : Method fun ω => ↥(A ω)}

/-- The exact loss may be integrated one draw at a time. No integrability
of the method is assumed on zero-probability draws. -/
theorem sampling_integral (hp : IsProbVec p) (b : Ω → ι → ℝ)
    (hP : ∀ i, MemLp (fun t => t) 2 (P i))
    (hQ : ∀ ω, 0 < p ω → MemLp (fun y : ι → ℝ => Q ω (fun j => y j)) 2 (Measure.pi P)) :
    Integrable (samplingError p A b Q) (Measure.pi P) ∧
    (∫ y, samplingError p A b Q y ∂Measure.pi P) =
      expectation p fun ω => ∫ y, (Q ω (fun j => y j) - ∑ i, b ω i * y i) ^ 2 ∂Measure.pi P := by
  let f (ω : Ω) (y : ι → ℝ) := p ω * (Q ω (fun j => y j) - ∑ i, b ω i * y i) ^ 2
  have hi (ω : Ω) (_ : ω ∈ univ) : Integrable (f ω) (Measure.pi P) := by
    rcases (hp.nonneg ω).eq_or_lt with h | h
    · simp [f, ← h]
    · exact ((hQ ω h).sub (target_lp hP (b ω))).integrable_sq.const_mul _
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  change (∫ y, ∑ ω, f ω y ∂Measure.pi P) = _
  rw [integral_finsetSum _ hi]
  exact sum_congr rfl fun ω _ => integral_const_mul _ _

/-- Cancel the variance corrections using a separate budget at each site. -/
theorem correction_nonpos {d : Ω → ℝ} {u : Ω → ι → ℝ}
    (h : ∀ i, expectation p (fun ω => d ω * u ω i ^ 2) ≤ expectation p (fun ω => b ω i ^ 2))
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (expectation p fun ω => ∑ i, (d ω * u ω i ^ 2 - b ω i ^ 2) * v i) ≤ 0 := by
  rw [expectation_sum univ p (fun i ω => (d ω * u ω i ^ 2 - b ω i ^ 2) * v i)]
  refine sum_nonpos fun i _ => ?_
  rw [expectation_mul_const, expectation_sub]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h i)) (hv i)

end RepeatPlan

/-- Repeated readings never cost more than C times the expected error on
the full random population. No restriction on the support of the laws is needed. -/
theorem weightingRepeatsTransfer : WeightingRepeatsTransfer := by
  intro Ω ι _ _ p A b k C hp h Q P hP hQ
  obtain ⟨hC, hk, d, u, hd, hu, hbudget⟩ := h
  have hprob (i : ι) := (hP i).1
  have hM (i : ι) : MemLp (fun t => t) 2 (P i) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr (hP i).2
  let L (ω : Ω) := ∫ y, (Q ω (fun j => y j) - ∑ i, b ω i * y i) ^ 2 ∂Measure.pi P
  let D (ω : Ω) := ∑ i, (d ω * u ω i ^ 2 - b ω i ^ 2) * Var[fun t => t; P i]
  have hs := (RepeatPlan.sampling_integral (Q := Q) hp b hM
    (fun ω hω => (hQ ω hω).2)).2
  have hc : expectation p D ≤ 0 :=
    RepeatPlan.correction_nonpos hbudget _ fun i => ProbabilityTheory.variance_nonneg _ _
  calc
    _ ≤ expectation p (fun ω => C * (L ω + D ω)) := by
      apply sum_le_sum
      intro ω _
      rcases (hp.nonneg ω).eq_or_lt with hω | hω
      · simp only [← hω, zero_mul, le_refl]
      · simp only [repeatMean, expectation, uniformVec_apply, Fintype.card_fin]
        exact mul_le_mul_of_nonneg_left
          (RepeatPlan.comparison_at_draw hM (hQ ω hω).1 (hQ ω hω).2 (hu ω hω)
            (hk ω) hC (hd ω).1 (hd ω).2) hω.le
    _ = C * (expectation p L + expectation p D) := by
      rw [expectation_const_mul, expectation_add]
    _ ≤ _ := by
      rw [hs]
      exact mul_le_mul_of_nonneg_left (add_le_of_nonpos_right hc) (zero_le_one.trans hC)

end

end RepeatedMeasurements.Statistics.Estimation
