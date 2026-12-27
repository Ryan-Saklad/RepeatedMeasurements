module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsMissedVector
import Mathlib.Tactic

@[expose] public section

/-! # A fixed-dimension improvement for repeated readings -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

open RepeatAnalysis

/-- A lower bound for the omission frequency under each column's
own target weighting implies the aggregate bound. In particular, this
holds for a common frequency profile with omission probability a. -/
theorem RepeatOmission.of_columns {Ω ι κ : Type*} [Fintype Ω] [Fintype ι] [Fintype κ]
    [DecidableEq ι] {p : Ω → ℝ} {A : Ω → Finset ι} {B : Ω → Matrix κ ι ℝ}
    {L : Ω → Matrix κ κ ℝ} {a : ℝ}
    (h : ∀ i, a * expectation p (fun ω => repeatColumnMass (B ω) (L ω) i) ≤
      expectation p (fun ω => if i ∈ A ω then 0 else repeatColumnMass (B ω) (L ω) i)) :
    RepeatOmission p A B L a := by
  unfold RepeatOmission
  rw [expectation_sum univ p (fun i ω => repeatColumnMass (B ω) (L ω) i),
    expectation_sum univ p (fun i ω => if i ∈ A ω then 0 else repeatColumnMass (B ω) (L ω) i),
    mul_sum]
  exact sum_le_sum fun i _ => h i

theorem RepeatAnalysis.finite_identity {C a n : ℝ} (hC : 1 < C) (ha : 0 < a) (hn : 0 < n)
    (R : ℝ) :
    let s := 1 / (1 + (C - 1) * a / n)
    s ^ 2 * C * R + C / (C - 1) * (1 - s) ^ 2 * (n * (R / a)) = s * C * R := by
  have hd : 0 < C - 1 := sub_pos.mpr hC
  have ht : 0 < 1 + (C - 1) * a / n := by positivity
  dsimp
  field_simp
  ring

/-- A scale depending only on dimension, omitted mass fraction and the
comparison factor works simultaneously for all risk bounds, including zero. -/
theorem weightingRepeatsFinite : WeightingRepeatsFinite := by
  intro Ω ι κ _ _ _ _ _ p A B L k C a hp hL h hk hC ha ho Q R he
  let n := (Fintype.card ι : ℝ)
  let s := 1 / (1 + (C - 1) * a / n)
  have hn : 0 < n := by unfold n; positivity
  have hc : 0 < C := zero_lt_one.trans hC
  have hd : 0 < C - 1 := sub_pos.mpr hC
  have hs : 0 < s := by unfold s; positivity
  have hs' : s < 1 := div_lt_self zero_lt_one (lt_add_of_pos_right _ (by positivity))
  refine ⟨hs, hs', fun ω => (continuous_vectorRepeatInterpolate (k := k) Q ω).const_smul s,
    fun P hP => ?_⟩
  have hW : expectation p (fun ω => ∑ i, repeatColumnMass (B ω) (L ω) i) ≤ R / a := by
    rw [le_div_iff₀ ha, mul_comm]
    exact le_trans ho (RepeatDirections.missed_le hp.nonneg hL Q he)
  have hm := (RepeatDirections.target_le hp.nonneg hL B _ (mean_cube hP)).trans
    (mul_le_mul_of_nonneg_left hW hn.le)
  have ht := RepeatDirections.scaled hp.nonneg hL h hk hC.le Q he (shrink_intercept hC s) hP
  exact ⟨ht.1, ht.2.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hm (show 0 ≤ C / (C - 1) * (1 - s) ^ 2 by positivity))).trans_eq
      (finite_identity hC ha hn R))⟩

end

end RepeatedMeasurements.Statistics.Estimation
