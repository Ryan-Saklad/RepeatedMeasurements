module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsStatement
import Mathlib.Tactic

@[expose] public section

/-! # Uniform inclusion and draw-dependent repeat budgets -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

variable {Ω ι : Type*} [Fintype Ω] {p : Ω → ℝ}
    {A : Ω → Finset ι} {b : Ω → ι → ℝ} {ρ C : ℝ}

/-- An observed coefficient must vanish on every possible draw when
the corresponding weighted inclusion bound is zero. -/
theorem RepeatCoverage.eq_zero [DecidableEq ι] (h : RepeatCoverage p A b 0)
    (hp : IsProbVec p) {ω : Ω} (hw : 0 < p ω) {i : ι} (hi : i ∈ A ω) : b ω i = 0 := by
  have hx := h i
  rw [zero_mul] at hx
  let F (w : Ω) := p w * (if i ∈ A w then b w i ^ 2 else 0)
  have hn (w : Ω) (_ : w ∈ univ) : 0 ≤ F w :=
    mul_nonneg (hp.nonneg w) (ite_nonneg (sq_nonneg _) le_rfl)
  have ht : F ω ≤ 0 := (single_le_sum hn (mem_univ ω)).trans hx
  dsimp only [F] at ht
  rw [ite_eq_left hi] at ht
  exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right ht hw) (sq_nonneg _))

/-- The same coverage bound suffices for every number of readings satisfying
the displayed cost condition. In particular it covers k = 1 and C = 1 at
zero coverage. -/
theorem RepeatCoverage.plan [DecidableEq ι] (h : RepeatCoverage p A b ρ)
    (hp : IsProbVec p) (hρ : 0 ≤ ρ) {k : Ω → ℕ} (hk : ∀ ω, 0 < k ω) (hC : 1 ≤ C)
    (hc : ∀ ω, 1 ≤ C * k ω * (1 - ρ)) : RepeatPlan p A b k C := by
  let u (ω : Ω) (i : ι) := if i ∈ A ω then b ω i / ρ else 0
  refine ⟨hC, hk, fun _ => ρ, u, fun ω => ⟨hρ, ?_⟩, ?_, ?_⟩
  · rw [div_le_iff₀ (by exact_mod_cast hk ω : (0 : ℝ) < k ω)]
    linarith only [hc ω]
  · intro ω hw i hi
    simp only [u, ite_eq_left hi]
    rcases hρ.eq_or_lt with rfl | hρ
    · rw [zero_mul]
      exact h.eq_zero hp hw hi
    · exact (mul_div_cancel₀ _ hρ.ne').symm
  · intro i
    rcases hρ.eq_or_lt with rfl | hρ
    · simp only [zero_mul, expectation, mul_zero, sum_const_zero]
      exact sum_nonneg fun w _ => mul_nonneg (hp.nonneg _) (sq_nonneg _)
    · apply le_of_mul_le_mul_left _ hρ
      refine le_trans ?_ (h i)
      apply le_of_eq
      unfold expectation
      rw [mul_sum]
      apply sum_congr rfl
      intro ω _
      by_cases hi : i ∈ A ω
      · simp only [u, ite_eq_left hi]
        field_simp
      · simp [u, hi]

/-- The least comparison factor allowed by a uniform coverage certificate. -/
theorem RepeatCoverage.plan_max [DecidableEq ι] (h : RepeatCoverage p A b ρ)
    (hp : IsProbVec p) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) {k : ℕ} (hk : 0 < k) :
    RepeatPlan p A b (fun _ => k) (max 1 (1 / (k * (1 - ρ)))) := by
  refine h.plan hp hρ (fun _ => hk) (le_max_left _ _) fun _ => ?_
  have hs : 0 < (k : ℝ) * (1 - ρ) := by positivity
  rw [mul_assoc]
  exact (div_le_iff₀ hs).mp (le_max_right _ _)

end

end RepeatedMeasurements.Statistics.Estimation
