module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerStatement
import Mathlib.Tactic

@[expose] public section

/-! # Drawing probabilities for a prescribed frequency profile

The omitted mass is allocated to the labels. In the regular case its allocation is
proportional to the charges `a t / (C * k t - 1)`. This produces a strict inequality
at each label before integer sample sizes are chosen.
-/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation

open Finset MeasureTheory
open RepeatedMeasurements.Foundations.Probability RepeatedMeasurements.Foundations.Decision


namespace RepeatLower

variable {τ : Type*} [Fintype τ]

/-- Under failure of the frequency test there is room for the full omitted mass. -/
theorem omission_budget_real {a : τ → ℝ} {k : τ → ℝ} {C : ℝ} (ha : ∀ t, 0 ≤ a t)
    (hA : (∑ t, a t) ≤ 1) (hk : ∀ t, 1 ≤ k t) (hC : 1 ≤ C)
    (fail : (∃ t, 0 < a t ∧ C * k t ≤ 1) ∨ 1 - ∑ t, a t < ∑ t, a t / (C * k t - 1)) :
    ∃ e : τ → ℝ, (∀ t, 0 ≤ e t) ∧ (∑ t, e t) = 1 - ∑ t, a t ∧
      (∀ t, a t = 0 → e t = 0) ∧ ∀ t, 0 < a t → e t * (C * k t - 1) < a t := by
  classical
  have hD (t : τ) : 0 ≤ C * k t - 1 :=
    sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hC (hk t))
  rcases fail with ⟨j, hj, h⟩ | exceed
  · refine ⟨fun t => if t = j then 1 - ∑ s, a s else 0, ?_, by simp, ?_, ?_⟩
    · intro t
      dsimp only
      split <;> linarith
    · intro t ht
      exact ite_eq_right (show t ≠ j by rintro rfl; exact hj.ne' ht)
    · intro t ht
      dsimp only
      split
      · subst t
        exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hA) (sub_nonpos.mpr h)).trans_lt ht
      · simpa using ht
  · let r (t : τ) := a t / (C * k t - 1)
    let R := ∑ t, r t
    have hR : 0 < R := (sub_nonneg.mpr hA).trans_lt exceed
    let u := (1 - ∑ t, a t) / R
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hA) hR.le
    have hu' : u < 1 := (div_lt_one hR).mpr exceed
    refine ⟨fun t => u * r t, fun t => mul_nonneg hu (div_nonneg (ha t) (hD t)), ?_, ?_, ?_⟩
    · rw [← mul_sum]
      exact div_mul_cancel₀ _ hR.ne'
    · intro t ht
      simp [r, ht]
    · intro t ht
      rw [mul_assoc]
      rcases (hD t).eq_or_lt with zero | pos
      · rw [← zero, mul_zero, mul_zero]
        exact ht
      · unfold r
        rw [div_mul_cancel₀ _ pos.ne']
        exact mul_lt_of_lt_one_left ht hu'

/-- Choose the law of the draw type and its conditional inclusion probability. -/
theorem choose_design_real {a : τ → ℝ} {k : τ → ℝ} {C : ℝ} (ha : ∀ t, 0 ≤ a t)
    (hA : (∑ t, a t) ≤ 1) (hk : ∀ t, 1 ≤ k t) (hC : 1 ≤ C)
    (fail : (∃ t, 0 < a t ∧ C * k t ≤ 1) ∨ 1 - ∑ t, a t < ∑ t, a t / (C * k t - 1)) :
    ∃ d q : τ → ℝ, IsProbVec d ∧ ∀ t, 0 < q t ∧ q t ≤ 1 ∧ d t * q t = a t ∧
      C * k t * (1 - q t) < 1 := by
  obtain ⟨e, he, sum, zero, margin⟩ := omission_budget_real ha hA hk hC fail
  let d (t : τ) := a t + e t
  refine ⟨d, fun t => if a t = 0 then 1 else a t / d t,
    ⟨fun t => add_nonneg (ha t) (he t), ?_⟩, fun t => ?_⟩
  · simp only [d, sum_add_distrib, sum, add_sub_cancel]
  · by_cases ht : a t = 0
    · simp [ht, d, zero t ht]
    have hp := (ha t).lt_of_ne (Ne.symm ht)
    have hd : 0 < d t := add_pos_of_pos_of_nonneg hp (he t)
    simp only [ite_eq_right ht]
    refine ⟨div_pos hp hd, (div_le_one hd).mpr (le_add_of_nonneg_right (he t)),
      mul_div_cancel₀ _ hd.ne', ?_⟩
    rw [one_sub_div hd.ne', ← mul_div_assoc]
    apply (div_lt_one hd).mpr
    unfold d
    linarith only [margin t hp]

/-- Under failure of the frequency test there is room for the full omitted mass. -/
theorem omission_budget {a : τ → ℝ} {k : τ → ℕ} {C : ℝ} (ha : ∀ t, 0 ≤ a t)
    (hA : (∑ t, a t) ≤ 1) (hk : ∀ t, 0 < k t) (hC : 1 ≤ C)
    (fail : (∃ t, 0 < a t ∧ C * k t ≤ 1) ∨ 1 - ∑ t, a t < ∑ t, a t / (C * k t - 1)) :
    ∃ e : τ → ℝ, (∀ t, 0 ≤ e t) ∧ (∑ t, e t) = 1 - ∑ t, a t ∧
      (∀ t, a t = 0 → e t = 0) ∧ ∀ t, 0 < a t → e t * (C * k t - 1) < a t :=
  omission_budget_real (k := fun t => (k t : ℝ)) ha hA (fun t => by exact_mod_cast hk t) hC fail

/-- Choose the law of the draw type and its conditional inclusion probability. -/
theorem choose_design {a : τ → ℝ} {k : τ → ℕ} {C : ℝ} (ha : ∀ t, 0 ≤ a t)
    (hA : (∑ t, a t) ≤ 1) (hk : ∀ t, 0 < k t) (hC : 1 ≤ C)
    (fail : (∃ t, 0 < a t ∧ C * k t ≤ 1) ∨ 1 - ∑ t, a t < ∑ t, a t / (C * k t - 1)) :
    ∃ d q : τ → ℝ, IsProbVec d ∧ ∀ t, 0 < q t ∧ q t ≤ 1 ∧ d t * q t = a t ∧
      C * k t * (1 - q t) < 1 :=
  choose_design_real (k := fun t => (k t : ℝ)) ha hA (fun t => by exact_mod_cast hk t) hC fail

end RepeatLower

end RepeatedMeasurements.Statistics.Estimation
