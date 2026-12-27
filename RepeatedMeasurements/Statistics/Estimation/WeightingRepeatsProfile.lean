module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsProfileStatement
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsSigns
import Mathlib.Tactic

@[expose] public section

/-! # The per-site frequency condition implies a variance budget -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

namespace RepeatProfile

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq ι] {p : Ω → ℝ} {A : Ω → Finset ι}
    {b : Ω → ι → ℝ} {k : Ω → ℕ} {C : ℝ}

/-- On a selected site, scale the target coefficient by the reciprocal of
the free variance fraction. At a zero fraction this convention gives zero. -/
theorem plan (h : RepeatProfile p A b (fun ω _ => k ω) C) (hp : IsProbVec p)
    (hk : ∀ ω, 0 < k ω) (hC : 1 ≤ C) : RepeatPlan p A b k C := by
  let d (ω : Ω) := 1 - 1 / (C * k ω)
  let u (ω : Ω) (i : ι) := if i ∈ A ω then b ω i / d ω else 0
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hg (ω : Ω) : 1 ≤ C * k ω :=
    one_le_mul_of_one_le_of_one_le hC (by exact_mod_cast hk ω)
  have hpos (ω : Ω) : 0 < C * k ω := zero_lt_one.trans_le (hg ω)
  refine ⟨hC, hk, d, u, ?_, ?_, ?_⟩
  · intro ω
    constructor
    · exact sub_nonneg.mpr ((div_le_one (hpos ω)).mpr (hg ω))
    · unfold d
      rw [sub_sub_cancel]
      have hk' := hk ω
      apply le_of_eq
      field_simp
  · intro ω hω i hi
    dsimp only [u]
    rw [ite_eq_left hi]
    by_cases hb : b ω i = 0
    · simp [hb]
    have hd : 0 < d ω :=
      sub_pos.mpr ((div_lt_one (hpos ω)).mpr ((h i).1 ω hω hi hb))
    exact (mul_div_cancel₀ _ hd.ne').symm
  · intro i
    let excess (ω : Ω) := if i ∈ A ω then b ω i ^ 2 / (C * k ω - 1) else 0
    let missing (ω : Ω) := if i ∈ A ω then 0 else b ω i ^ 2
    calc
      _ ≤ expectation p (fun ω => b ω i ^ 2 + (excess ω - missing ω)) := by
        apply sum_le_sum
        intro ω _
        rcases (hp.nonneg ω).eq_or_lt with hw | hw
        · simp [← hw]
        refine mul_le_mul_of_nonneg_left ?_ hw.le
        by_cases hi : i ∈ A ω
        · simp only [u, excess, missing, ite_eq_left hi, sub_zero]
          by_cases hb : b ω i = 0
          · simp [hb]
          have ht := (h i).1 ω hw hi hb
          change 1 < C * k ω at ht
          have hh : 0 < C * k ω - 1 := by linarith
          have he : d ω = (C * k ω - 1) / (C * k ω) := by
            unfold d
            rw [sub_div, div_self (hpos ω).ne']
          apply le_of_eq
          rw [he]
          have hk' := hk ω
          field_simp
          ring
        · simp [u, excess, missing, hi]
      _ ≤ _ := by
        rw [expectation_add, expectation_sub]
        exact add_le_of_nonpos_right (sub_nonpos.mpr (h i).2)

end RepeatProfile

theorem weightingRepeatsProfileBounded : WeightingRepeatsProfileBounded := by
  intro Ω ι _ _ _ p A b k C hp hr hk hC Q B E hm hs P hP
  have prob (i : ι) := (hP i).1
  exact (hr.plan hp hk hC).transfer_bounded hp hm hs (fun i => (hP i).2)

end

end RepeatedMeasurements.Statistics.Estimation
