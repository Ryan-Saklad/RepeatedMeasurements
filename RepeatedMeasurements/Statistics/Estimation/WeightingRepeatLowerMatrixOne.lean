module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerOne
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerMatrixStatement
import Mathlib.Tactic

@[expose] public section

/-! # Omission of the single site with ordered readings

The endpoint argument in WeightingRepeatLowerClusterOne uses constant readings.
Those readings have zero covariance, so the same construction works for every
ordered covariance specification.
-/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation

open Finset
open RepeatedMeasurements.Foundations.Probability RepeatedMeasurements.Foundations.Decision

namespace RepeatLower

/-- A positive chance of omitting the sole site forces a factor of at least one. -/
theorem ordered_one_site {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {a : τ → ℝ} (k : τ → ℕ) {K : ℕ} (hk : ∀ t, k t ≤ K)
    (R : Matrix (Fin K) (Fin K) ℝ) (α : Type) [Fintype α] [Nonempty α]
    {D : Set ℝ} (one : (1 : ℝ) ∈ D) (neg : (-1 : ℝ) ∈ D)
    {C : ℝ} (ha : ∀ t, 0 ≤ a t) (hA : (∑ t, a t) < 1) (hC : C < 1) :
    ∃ (p : Option τ → ℝ) (A : Option τ → Finset (Fin 1)) (label : Option τ → τ),
      IsProbVec p ∧ (∀ (i : Fin 1) (t : τ),
        expectation p (fun ω => if label ω = t ∧ i ∈ A ω then 1 else 0) = a t) ∧
      OrderedCounterexample p A (fun ω => k (label ω)) (fun ω => hk (label ω)) R α D C := by
  obtain ⟨p, A, label, hp, hn, empty, freq, upper⟩ := one_site_plan ha hA.le
  let e := 1 - ∑ t, a t
  have he : 0 < e := sub_pos.mpr hA
  refine ⟨p, A, label, hp, freq, e, e, mul_lt_of_lt_one_left he hC,
    ⟨fun _ _ => 1, upper⟩, fun Q => ?_⟩
  let u := Q none (fun _ _ => 0)
  let x : ℝ := if u ≤ 0 then 1 else -1
  let P := uniformVec (Fin K → α)
  let Y (_ : Fin K) (_ : Fin K → α) := x
  have adverse : 1 ≤ (u - x) ^ 2 := by
    unfold x
    split <;> nlinarith
  have law : OrderedReadingLaw R D x P Y := by
    have prob : IsProbVec P := isProbVec_uniformVec
    refine ⟨prob, ?_, ?_, fun _ => expectation_const_of_sum prob.sum_eq_one x, ?_⟩
    · unfold x
      split <;> norm_num
    · intro i z
      unfold Y x
      split <;> assumption
    · intro i j
      have sq : x ^ 2 = 1 := by unfold x; split <;> norm_num
      simp [Y, sq, expectation]
  let loss (ω) := expectation (tensor fun _ : ↥(A ω) => P) fun z =>
    (Q ω (fun i j => Y (Fin.castLE (hk (label ω)) j) (z i)) - x) ^ 2
  have each (ω) : IsProbVec (tensor fun _ : ↥(A ω) => P) :=
    isProbVec_tensor fun _ => law.prob
  have miss : 1 ≤ loss none := by
    rw [← expectation_const_of_sum (each none).sum_eq_one 1]
    refine expectation_mono (each none).nonneg fun z => ?_
    have eq : (fun i j => Y (Fin.castLE (hk (label none)) j) (z i)) = (fun _ _ => 0) := by
      funext i
      have hi := i.property
      simp [empty] at hi
    rw [eq]
    exact adverse
  refine ⟨x, P, Y, law, ?_⟩
  change e ≤ expectation p loss
  rw [expectation, Fintype.sum_option, hn]
  exact le_add_of_le_of_nonneg (le_mul_of_one_le_right he.le miss)
    (sum_nonneg fun t _ => mul_nonneg (hp.nonneg _) (expectation_nonneg
      (each (some t)).nonneg fun _ => sq_nonneg _))

end RepeatLower

end RepeatedMeasurements.Statistics.Estimation
