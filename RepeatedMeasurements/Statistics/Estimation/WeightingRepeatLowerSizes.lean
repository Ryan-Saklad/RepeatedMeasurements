module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerStatement
public import RepeatedMeasurements.Foundations.Probability.Bernoulli
import Mathlib.Tactic

@[expose] public section

/-! # Choosing an integer sample size without changing any frequencies

For each label we randomize between adjacent integers to give the exact desired
inclusion probability. A common prior parameter and a common population size can
be chosen so that even the smaller sample size preserves the strict comparison.
-/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation

open Finset MeasureTheory
open RepeatedMeasurements.Foundations.Probability RepeatedMeasurements.Foundations.Decision


namespace RepeatLower

/-- Randomized rounding of the desired sample size. -/
def rounded (u : ℝ) (z : Bool) : ℕ :=
  if z = true ∧ (⌊u⌋₊ : ℝ) < u then ⌊u⌋₊ + 1 else ⌊u⌋₊

def roundingLaw (u : ℝ) := bernoulliVec (u - ⌊u⌋₊)

theorem rounded_lower (u : ℝ) (z : Bool) : u - 1 < (rounded u z : ℝ) := by
  have h := Nat.lt_floor_add_one u
  unfold rounded
  split <;> push_cast <;> linarith

theorem rounded_upper {u : ℝ} {N : ℕ} (hu : 0 ≤ u) (hN : u ≤ N) (z : Bool) :
    rounded u z ≤ N := by
  unfold rounded
  split
  · next h => exact Nat.succ_le_of_lt (by exact_mod_cast h.2.trans_le hN)
  · exact_mod_cast (Nat.floor_le hu).trans hN

theorem roundingLaw_prob {u : ℝ} (hu : 0 ≤ u) : IsProbVec (roundingLaw u) := by
  refine isProbVec_bernoulliVec (sub_nonneg.mpr (Nat.floor_le hu)) ?_
  linarith [Nat.lt_floor_add_one u]

theorem rounding_mean {u : ℝ} (hu : 0 ≤ u) :
    expectation (roundingLaw u) (fun z => (rounded u z : ℝ)) = u := by
  simp only [expectation, Fintype.sum_bool, roundingLaw, bernoulliVec, rounded,
    Bool.false_eq_true, false_and, true_and, ↓reduceIte]
  split
  · push_cast
    ring
  · next h =>
      have eq := (Nat.floor_le hu).antisymm (not_lt.mp h)
      rw [eq]
      ring

/-- An integer sample lying within one of the desired real size retains a positive gap
once the size is above a threshold depending on the label. -/
theorem size_comparison {C s q : ℝ} {k N m : ℕ} (hC : 1 ≤ C) (hs : 0 < s)
    (hk : 0 < k) (hN : 1 < N) (hm0 : 0 < m) (hm : m ≤ N)
    (close : N * q - 1 < (m : ℝ))
    (large : s + C * (1 + s) * (k + s) < m * (s - C * k * (1 - q) * (1 + s))) :
    C * ((N - m : ℝ) / (m * (N - 1 : ℝ))) <
      s / ((1 + s) * ((m : ℝ) * k + s)) := by
  have hC' : 0 < C := by linarith
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hn : 0 < (N - 1 : ℝ) := sub_pos.mpr hN'
  have hm' : (m : ℝ) ≤ N := by exact_mod_cast hm
  have extra : 0 ≤ C * (1 + s) * s * m := by positivity
  have h₁ := mul_lt_mul_of_pos_right large (by positivity : 0 < (N : ℝ))
  have h₂ := mul_lt_mul_of_pos_right close (by positivity : 0 < C * (1 + s) * m * k)
  have h₃ := mul_le_mul_of_nonneg_left hm'
    (by positivity : 0 ≤ s + C * (1 + s) * k)
  rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [h₁, h₂, h₃, extra]

variable {τ : Type*} [Fintype τ]

theorem choose_sizes {C : ℝ} {q : τ → ℝ} {k : τ → ℕ} (hC : 1 ≤ C) (hk : ∀ t, 0 < k t)
    (hq : ∀ t, 0 < q t ∧ q t ≤ 1) (gap : ∀ t, C * k t * (1 - q t) < 1) :
    ∃ (s : ℝ) (N : ℕ), 0 < s ∧ 1 < N ∧ ∀ t z,
      let m := rounded (N * q t) z
      0 < m ∧ m ≤ N ∧ C * ((N - m : ℝ) / (m * (N - 1 : ℝ))) <
        s / ((1 + s) * ((m : ℝ) * k t + s)) := by
  have hC' : 0 < C := by linarith
  let r (t : τ) := C * k t * (1 - q t)
  obtain ⟨b, hb⟩ := (Set.finite_range (fun t => r t / (1 - r t))).bddAbove
  let s := max 0 b + 1
  have hs : 0 < s := by unfold s; positivity
  let margin (t : τ) := s - r t * (1 + s)
  have hmarg (t : τ) : 0 < margin t := by
    have lower : r t / (1 - r t) < s := (hb (Set.mem_range_self t)).trans_lt
      (by unfold s; linarith [le_max_right (0 : ℝ) b])
    have less := (div_lt_iff₀ (sub_pos.mpr (gap t))).mp lower
    unfold margin
    change r t < s * (1 - r t) at less
    linarith
  let B (t : τ) := (s + C * (1 + s) * (k t + s)) / margin t
  obtain ⟨b', hb'⟩ := (Set.finite_range (fun t => (B t + 1) / q t)).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 b')
  have hN' : 1 < N := by exact_mod_cast (le_max_left (1 : ℝ) b').trans_lt hN
  refine ⟨s, N, hs, hN', fun t z => ?_⟩
  let m := rounded (N * q t) z
  have close := rounded_lower (N * q t) z
  have hqt := (hq t).1
  have hmt := hmarg t
  have hn : (B t + 1) / q t < N := (hb' (Set.mem_range_self t)).trans_lt
    ((le_max_right 1 b').trans_lt hN)
  have lower : B t < (m : ℝ) := lt_trans (by linarith [(div_lt_iff₀ hqt).mp hn]) close
  have hm0 : 0 < m := by
    have : 0 < B t := by unfold B; positivity
    exact_mod_cast this.trans lower
  have hm : m ≤ N := rounded_upper (by positivity)
    (mul_le_of_le_one_right (by positivity) (hq t).2) z
  exact ⟨hm0, hm, size_comparison hC hs (hk t) hN' hm0 hm close
    ((div_lt_iff₀ hmt).mp lower)⟩

end RepeatLower

end RepeatedMeasurements.Statistics.Estimation
