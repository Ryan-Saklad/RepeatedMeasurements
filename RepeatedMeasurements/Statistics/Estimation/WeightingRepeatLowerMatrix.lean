module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLower
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerMatrixOne
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerMatrixMixture
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerEffectiveSizes
import Mathlib.Tactic

@[expose] public section

/-! # Sharpness for a finite population with ordered readings

The proof extends the random allocation and common local alternative of
WeightingRepeatLowerCluster to arbitrary finite innovation laws. All labels
share one population, one full-length reading law and one alternative mean.
The counts need no monotonicity assumption on their information bounds.
-/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation

open Finset
open RepeatedMeasurements.Foundations.Probability RepeatedMeasurements.Foundations.Decision

open RepeatLower

/-- A common local information witness at every efficiency below one implies
sharpness, for all prescribed frequencies and any admissible reading values. -/
theorem weightingRepeatLowerMatrix_of_witness {K : ℕ} {R : Matrix (Fin K) (Fin K) ℝ}
    {ν : ℕ → ℝ} {α : Type} [Fintype α] [Nonempty α] {D : Set ℝ}
    (one : (1 : ℝ) ∈ D) (neg : (-1 : ℝ) ∈ D)
    (precision : ∀ k : ℕ, 0 < k → k ≤ K → 1 ≤ ν k)
    (witness : OrderedWitness R ν α D) : WeightingRepeatLowerMatrix R ν α D := by
  intro τ _ _ _ a k C ha hA hk0 hk fail
  by_cases small : C < 1 ∧ (∑ t, a t) < 1
  · obtain ⟨p, A, label, hp, freq, counter⟩ :=
      ordered_one_site k hk R α one neg ha small.2 small.1
    exact ⟨Option τ, inferInstance, 1, by decide, p, A, label, hp, freq, counter⟩
  let v (t) := ν (k t)
  have hv (t) : 1 ≤ v t := precision (k t) (hk0 t) (hk t)
  obtain ⟨B, hB, hC, d, q, hd, hq⟩ :
      ∃ B : ℝ, 1 ≤ B ∧ C ≤ B ∧ ∃ d q : τ → ℝ, IsProbVec d ∧ ∀ t,
        0 < q t ∧ q t ≤ 1 ∧ d t * q t = a t ∧ B * v t * (1 - q t) < 1 := by
    rcases lt_or_ge C 1 with lt | ge
    · have total := hA.antisymm (le_of_not_gt (fun h => small ⟨lt, h⟩))
      exact ⟨1, le_rfl, lt.le, a, fun _ => 1, ⟨ha, total⟩, fun t => by simp⟩
    exact ⟨C, ge, le_rfl, choose_design_real ha hA hv ge (fail.resolve_left (not_lt.mpr ge))⟩
  obtain ⟨η, hη, hη', margin⟩ := joint_margin (fun t => (hq t).2.2.2)
  obtain ⟨δ, hδ, P, S, Y, family, values⟩ := witness η hη hη'
  have cap : 0 < (δ * (1 - η) / 2) ^ 2 := by have := sub_pos.mpr hη'; positivity
  obtain ⟨N, hN, size⟩ := effective_sizes (q := q) hB hv hη cap
    (fun t => ⟨(hq t).1, (hq t).2.1⟩) margin
  let H (t : τ) := roundingLaw (N * q t)
  have hR (t) : IsProbVec (H t) :=
    roundingLaw_prob (mul_nonneg (Nat.cast_nonneg _) (hq t).1.le)
  let m (ω : τ × Bool) := rounded (N * q ω.1) ω.2
  have gap (ω : τ × Bool) :
      C * ((N - m ω : ℝ) / (m ω * (N - 1 : ℝ))) < η * (η / (m ω * v ω.1)) := by
    have le : (m ω : ℝ) ≤ N := by exact_mod_cast (size ω.1 ω.2).2.1
    have hn : (1 : ℝ) < N := by exact_mod_cast hN
    have nn := div_nonneg (sub_nonneg.mpr le)
      (mul_nonneg (Nat.cast_nonneg (m ω)) (sub_nonneg.mpr hn.le))
    exact (mul_le_mul_of_nonneg_right hC nn).trans_lt (size ω.1 ω.2).2.2.2
  obtain ⟨p, A, hp, select, counter⟩ :=
    ordered_mixture (m := m) (k := fun ω => k ω.1) (C := C) family values hδ hη hη' hN
      (draw_prob hd hR) (fun ω => (size ω.1 ω.2).1) (fun ω => (size ω.1 ω.2).2.1)
      (fun ω => zero_lt_one.trans_le (hv ω.1)) (fun ω => hk ω.1) (fun ω => (size ω.1 ω.2).2.2.1) gap
  refine ⟨(τ × Bool) × Equiv.Perm (Fin N), inferInstance, N, by omega, p, A,
    fun ω => ω.1.1, hp, ?_, counter⟩
  intro i t
  have h := select i (fun ω => if ω.1 = t then 1 else 0)
  rw [show expectation (Function.uncurry (jointMass d H))
      (fun ω => (m ω : ℝ) / N * (if ω.1 = t then 1 else 0)) = d t * q t from
    exact_frequency d q (fun u => (hq u).1) hN t, (hq t).2.2.1] at h
  refine Eq.trans (congrArg (expectation p) ?_) h
  funext ω
  by_cases hω : i ∈ A ω <;> simp [hω]

end RepeatedMeasurements.Statistics.Estimation
