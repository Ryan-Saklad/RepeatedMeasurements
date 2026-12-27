module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsVector
import Mathlib.Tactic

@[expose] public section

/-! # A lower bound from the omitted coordinates under fair signs -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

namespace RepeatAnalysis

open RepeatedMeasurements.Foundations.Choice (boolSign)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The singleton monomials at unobserved sites alone contribute all
their squared target coefficients. -/
theorem omitted_energy {A : Finset ι} {a : Finset ι → ℝ}
    (ha : ∀ S, ¬ S ⊆ A → a S = 0) (b : ι → ℝ) :
    (∑ i, if i ∈ A then 0 else b i ^ 2) ≤ energy (subtractTarget a b) (fun _ => 1) := by
  calc
    _ ≤ ∑ i, (subtractTarget a b {i}) ^ 2 := by
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ A
      · simp only [hi, ↓reduceIte]
        exact sq_nonneg _
      · simp [hi, ha {i} (by simpa using hi)]
    _ ≤ _ := by
      let F (S : Finset ι) := subtractTarget a b S ^ 2
      let f : ι → Finset ι := fun i => {i}
      have hf : Function.Injective f := fun i j h => by simpa [f] using h
      have he : (∑ i, F (f i)) = ∑ S ∈ univ.image f, F S := (sum_image hf.injOn).symm
      simp only [energy, prod_const_one, mul_one]
      exact he.trans_le (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)

variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {A : Ω → Finset ι} {b : Ω → ι → ℝ}

/-- Average testing error over one independent fair sign per site,
the same signs for every draw and every scalar component. -/
theorem missed_le (hp : ∀ ω, 0 ≤ p ω) (Q : Method fun ω => ↥(A ω)) {R : ℝ}
    (he : ∀ x : ι → ℝ, (∀ i, |x i| = 1) → samplingError p A b Q x ≤ R) :
    expectation p (fun ω => ∑ i, if i ∈ A ω then 0 else b ω i ^ 2) ≤ R := by
  obtain ⟨μ, hμ, hs, hm, hv⟩ := exists_sign_law (m := 0) (by simp)
  let ν := Measure.pi fun _ : ι => μ
  let F (ω : Ω) (x : ι → ℝ) := (Q ω (fun j => x j) - ∑ i, b ω i * x i) ^ 2
  have hx : ∀ᵐ x ∂ν, ∀ i, |x i| = 1 :=
    ae_all_iff.2 fun i => (measurePreserving_eval (fun _ => μ) i).quasiMeasurePreserving.ae
      (RepeatPlan.abs_one_of_signs hs)
  have hr (ω : Ω) : Integrable (F ω) ν ∧
      (∑ i, if i ∈ A ω then 0 else b ω i ^ 2) ≤ ∫ x, F ω x ∂ν := by
    obtain ⟨a, ha, hq⟩ := expansion (A ω) (Q ω) (fun _ => 0)
    have hu := exact_energy (R := fun _ : ι => μ) (m := fun _ => 0) (v := fun _ => 1)
      (q := Q ω) (b := b ω) (a := a) (fun _ => hs) (fun _ => hm)
      (fun _ => by simpa using hv) (fun z => by simpa using hq z)
    exact ⟨hu.1, (omitted_energy ha (b ω)).trans_eq hu.2.symm⟩
  have hi (ω : Ω) (_ : ω ∈ univ) : Integrable (fun x => p ω * F ω x) ν :=
    (hr ω).1.const_mul _
  calc
    _ ≤ expectation p (fun ω => ∫ x, F ω x ∂ν) :=
      sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hr ω).2 (hp ω)
    _ = ∫ x, ∑ ω, p ω * F ω x ∂ν := by
      rw [integral_finsetSum _ hi]
      exact sum_congr rfl fun _ _ => (integral_const_mul _ _).symm
    _ ≤ ∫ _ : ι → ℝ, R ∂ν :=
      integral_mono_ae (integrable_finsetSum _ hi) (integrable_const R) (hx.mono he)
    _ = R := by simp [ν]

end RepeatAnalysis

end

end RepeatedMeasurements.Statistics.Estimation
