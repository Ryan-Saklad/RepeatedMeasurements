module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsClusterStatement
import Mathlib.Tactic

@[expose] public section

/-! # Basic properties of the effective number of readings under a covariance bound -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

@[simp] theorem effectiveCount_zero (r : ℝ) : effectiveCount r 0 = 0 := by
  simp [effectiveCount]

@[simp] theorem effectiveCount_independent (k : ℕ) : effectiveCount 0 k = k := by
  simp [effectiveCount]

@[simp] theorem effectiveCount_one {k : ℕ} (hk : 0 < k) : effectiveCount 1 k = 1 := by
  have hk' : (0 : ℝ) < k := by positivity
  unfold effectiveCount
  rw [show 1 + ((k : ℝ) - 1) * 1 = k by ring, div_self hk'.ne']

theorem design_effect_pos {r : ℝ} {k : ℕ} (hr : 0 ≤ r) (hk : 0 < k) :
    0 < 1 + ((k : ℝ) - 1) * r := by
  have hn : 0 ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hk)
  positivity

theorem effectiveCount_ge_one {r : ℝ} {k : ℕ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hk : 0 < k) :
    1 ≤ effectiveCount r k := by
  have hn : 0 ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hk)
  rw [effectiveCount, le_div_iff₀ (design_effect_pos hr hk)]
  nlinarith

theorem effectiveCount_pos {r : ℝ} {k : ℕ} (hr : 0 ≤ r) (hk : 0 < k) :
    0 < effectiveCount r k :=
  div_pos (by positivity) (design_effect_pos hr hk)

theorem effectiveCount_le {r : ℝ} {k : ℕ} (hr : 0 ≤ r) :
    effectiveCount r k ≤ k := by
  by_cases hk : k = 0
  · simp [hk]
  have hn : 0 ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast Nat.pos_of_ne_zero hk)
  exact div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] {p : Ω → ℝ}
    {A : Ω → Finset ι} {b : Ω → ι → ℝ} {k : Ω → ι → ℕ} {C : ℝ}

omit [Fintype ι] in
@[simp] theorem clusterProfile_zero :
    ClusterProfile p A b k 0 C ↔ RepeatProfile p A b k C := by
  simp only [ClusterProfile, RepeatProfile, effectiveCount_independent]

end

end RepeatedMeasurements.Statistics.Estimation
