module

public import RepeatedMeasurements.Statistics.Estimation.WeightingOutcomes
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

@[expose] public section

/-! # Only the observed target coefficients contribute to covariance -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

namespace RepeatPlan

variable {ι : Type*} [Fintype ι] {P : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (P i)]
    (hP : ∀ i, MemLp (fun t => t) 2 (P i))

include hP

theorem coordinate_lp (i : ι) :
    MemLp (fun y : ι → ℝ => y i) 2 (Measure.pi P) :=
  (hP i).comp_measurePreserving (measurePreserving_eval P i)

theorem target_lp (b : ι → ℝ) :
    MemLp (fun y : ι → ℝ => ∑ i, b i * y i) 2 (Measure.pi P) :=
  memLp_finsetSum _ fun i _ => (coordinate_lp hP i).const_mul _

theorem target_mean (b : ι → ℝ) :
    (∫ y, ∑ i, b i * y i ∂Measure.pi P) = ∑ i, b i * ∫ t, t ∂P i := by
  rw [integral_finsetSum _ fun i _ =>
    ((coordinate_lp hP i).const_mul (b i)).integrable one_le_two]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  exact congrArg (b i * ·) (integral_comp_eval (μ := P) (i := i)
    (f := fun t => t) (hP i).aestronglyMeasurable)

theorem target_variance (b : ι → ℝ) :
    Var[fun y => ∑ i, b i * y i; Measure.pi P] =
      ∑ i, b i ^ 2 * Var[fun t => t; P i] := by
  have hv := variance_sum_pi (μ := P) (X := fun i t => b i * t)
    (fun i => (hP i).const_mul _)
  have hs : (∑ i, fun y : ι → ℝ => b i * y i) = fun y => ∑ i, b i * y i := by
    ext y
    simp
  rw [hs] at hv
  exact hv.trans <| sum_congr rfl fun i _ => variance_const_mul (b i) (fun t => t) (P i)

variable {A : Finset ι} {Q : (↥A → ℝ) → ℝ}

theorem covariance_unseen (hm : Measurable Q)
    (hQ : MemLp (fun y : ι → ℝ => Q fun j => y j) 2 (Measure.pi P))
    {i : ι} (hi : i ∉ A) :
    cov[fun y => Q (fun j => y j), fun y => y i; Measure.pi P] = 0 := by
  classical
  have h : iIndepFun (fun (i : ι) (y : ι → ℝ) => y i) (Measure.pi P) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hdis : Disjoint A ({i} : Finset ι) := disjoint_singleton_right.mpr hi
  have he := h.indepFun_finset A {i} hdis (fun j => measurable_pi_apply j)
  have hh := he.comp hm
    (measurable_pi_apply (⟨i, mem_singleton_self i⟩ : ↥({i} : Finset ι)))
  exact hh.covariance_eq_zero hQ (coordinate_lp hP i)

/-- The unobserved summands are independent of the entire input to Q.
No linearity or smoothness of Q is used. -/
theorem covariance_factor (hm : Measurable Q)
    (hQ : MemLp (fun y : ι → ℝ => Q fun j => y j) 2 (Measure.pi P))
    {b u : ι → ℝ} {d : ℝ} (h : ∀ i ∈ A, b i = d * u i) :
    cov[fun y => Q (fun j => y j), fun y => ∑ i, b i * y i; Measure.pi P] =
      d * cov[fun y => Q (fun j => y j), fun y => ∑ i, u i * y i; Measure.pi P] := by
  rw [covariance_fun_sum_right (X := fun i (y : ι → ℝ) => b i * y i)
    (fun i => (coordinate_lp hP i).const_mul _) hQ,
    covariance_fun_sum_right (X := fun i (y : ι → ℝ) => u i * y i)
    (fun i => (coordinate_lp hP i).const_mul _) hQ, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [covariance_const_mul_right, covariance_const_mul_right]
  by_cases hi : i ∈ A
  · rw [h i hi, mul_assoc]
  · rw [covariance_unseen hP hm hQ hi]
    simp

end RepeatPlan

end

end RepeatedMeasurements.Statistics.Estimation
