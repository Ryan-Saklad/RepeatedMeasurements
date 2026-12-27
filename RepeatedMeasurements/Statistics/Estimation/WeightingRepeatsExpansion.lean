module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsInterpolation
import Mathlib.Tactic

@[expose] public section

/-! # Expansion about a vector of means, with no division by variances -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

namespace RepeatAnalysis

open RepeatedMeasurements.Foundations.Choice (boolSign)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Interpolation on an observed face of the cube has a multilinear
expansion in centered full-population coordinates. All coefficients
involving an unobserved coordinate vanish. -/
theorem expansion (A : Finset ι) (q : (↥A → ℝ) → ℝ) (m : ι → ℝ) :
    ∃ a : Finset ι → ℝ, (∀ s, ¬ s ⊆ A → a s = 0) ∧
      ∀ z : ι → ℝ, signInterpolate q (fun j => m j + z j) = evaluate a z := by
  let intercept (σ : ↥A → Bool) (i : ι) :=
    if hi : i ∈ A then bernoulliVec ((1 + m i) / 2) (σ ⟨i, hi⟩) else 1
  let slope (σ : ↥A → Bool) (i : ι) :=
    if hi : i ∈ A then (boolSign (σ ⟨i, hi⟩) : ℝ) / 2 else 0
  let entry (σ : ↥A → Bool) (s : Finset ι) :=
    (∏ i ∈ s, slope σ i) * ∏ i ∈ sᶜ, intercept σ i
  let val (σ : ↥A → Bool) := q (fun j => boolSign (σ j))
  let a (s : Finset ι) := ∑ σ : ↥A → Bool, val σ * entry σ s
  refine ⟨a, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, hi, ha⟩ := not_subset.mp hs
    refine sum_eq_zero fun σ _ => ?_
    have hz : (∏ i ∈ s, slope σ i) = 0 :=
      prod_eq_zero hi (by simp [slope, ha])
    simp [entry, hz]
  intro z
  let mass (σ : ↥A → Bool) :=
    tensor (fun j : ↥A => bernoulliVec ((1 + (m j + z j)) / 2)) σ
  have hw (σ : ↥A → Bool) :
      mass σ = ∏ i, (slope σ i * z i + intercept σ i) := by
    let H (i : ι) := slope σ i * z i + intercept σ i
    have hh : (∏ j : ↥A, H j) = ∏ i, H i := by
      rw [prod_coe_sort]
      exact prod_subset (subset_univ A) fun i _ hi => by simp [H, slope, intercept, hi]
    refine Eq.trans ?_ hh
    refine prod_congr rfl fun j _ => ?_
    simp only [H, slope, intercept, j.property, dite_true, Subtype.coe_eta]
    cases σ j <;> simp [bernoulliVec] <;> ring

  calc
    _ = ∑ σ, mass σ * val σ := rfl
    _ = ∑ σ, ∑ s : Finset ι, val σ * entry σ s * ∏ i ∈ s, z i := by
      refine sum_congr rfl fun σ _ => ?_
      rw [hw, Fintype.prod_add (fun i => slope σ i * z i) (intercept σ), sum_mul]
      refine sum_congr rfl fun s _ => ?_
      rw [prod_mul_distrib]
      unfold entry
      ring
    _ = _ := by
      rw [sum_comm]
      simp only [evaluate, a, sum_mul]

/-- Subtract the centered target by changing just the singleton terms. -/
def subtractTarget (a : Finset ι → ℝ) (b : ι → ℝ) (s : Finset ι) : ℝ :=
  a s - ∑ i, if s = {i} then b i else 0

theorem evaluate_subtractTarget (a : Finset ι → ℝ) (b z : ι → ℝ) :
    evaluate (subtractTarget a b) z = evaluate a z - ∑ i, b i * z i := by
  simp only [evaluate, subtractTarget, sub_mul, sum_sub_distrib, sum_mul]
  congr 1
  rw [sum_comm]
  simp [ite_mul]

@[simp] theorem subtractTarget_singleton (a : Finset ι → ℝ) (b : ι → ℝ) (i : ι) :
    subtractTarget a b {i} = a {i} - b i := by simp [subtractTarget]

end RepeatAnalysis

end

end RepeatedMeasurements.Statistics.Estimation
