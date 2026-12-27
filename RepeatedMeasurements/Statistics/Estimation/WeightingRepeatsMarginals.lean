module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsSiteMeans
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

@[expose] public section

/-! # A sign comparison law with the prescribed means -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

namespace RepeatAnalysis

open RepeatedMeasurements.Foundations.Choice (boolSign)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A sign law of any prescribed mean in the unit interval in modulus,
including either endpoint. -/
theorem exists_sign_law {m : ℝ} (h : |m| ≤ 1) :
    ∃ R : Measure ℝ, IsProbabilityMeasure R ∧ R {1, -1} = 1 ∧
      (∫ t, t ∂R) = m ∧ (∫ t, (t - m) ^ 2 ∂R) = 1 - m ^ 2 := by
  have hm := abs_le.mp h
  let p : unitInterval := ⟨(1 + m) / 2, by constructor <;> linarith⟩
  refine ⟨bernoulliMeasure 1 (-1) p, inferInstance, ?_, ?_, ?_⟩
  · exact bernoulliMeasure_apply_of_mem_of_mem p (Set.toFinite _).measurableSet
      (by simp) (by simp)
  · rw [integral_bernoulliMeasure]
    simp only [p, smul_eq_mul]
    ring
  · rw [integral_bernoulliMeasure]
    simp only [p, smul_eq_mul]
    ring

omit [Fintype ι] [DecidableEq ι] in
/-- Unit second moments yield a sign population with the same means
and at least the original variance in every coordinate. -/
theorem comparison_laws {P : ι → Measure ℝ} (hp : P ∈ outcomeLawsBelow {fun _ => 1}) :
    ∃ R : ι → Measure ℝ, ∀ i, IsProbabilityMeasure (R i) ∧ R i {1, -1} = 1 ∧
      (∫ t, t ∂R i) = (∫ t, t ∂P i) ∧
      (∫ t, (t - ∫ y, y ∂P i) ^ 2 ∂R i) = 1 - (∫ t, t ∂P i) ^ 2 ∧
      Var[fun t => t; P i] ≤ 1 - (∫ t, t ∂P i) ^ 2 := by
  obtain ⟨hp, _, rfl, hb⟩ := hp
  have prob (i : ι) := (hp i).1
  have hl (i : ι) : MemLp (fun t => t) 2 (P i) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr (hp i).2
  have hv (i : ι) : Var[fun t => t; P i] ≤ 1 - (∫ t, t ∂P i) ^ 2 := by
    rw [ProbabilityTheory.variance_eq_sub (hl i)]
    exact sub_le_sub (hb i) le_rfl
  have hm (i : ι) : |∫ t, t ∂P i| ≤ 1 := by
    have hs := (ProbabilityTheory.variance_nonneg _ _).trans (hv i)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  choose R hr using fun i => exists_sign_law (hm i)
  exact ⟨R, fun i => ⟨(hr i).1, (hr i).2.1, (hr i).2.2.1, (hr i).2.2.2, hv i⟩⟩

end RepeatAnalysis

end

end RepeatedMeasurements.Statistics.Estimation
