module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerMixture
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerMatrixPrefix
import Mathlib.Tactic

@[expose] public section

/-! # A mixed design for ordered readings

The allocation follows WeightingRepeatLowerClusterMixture. Here the relevant
quantity is the precision of a whole observed prefix, so the covariance need
not be exchangeable.
-/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation

open Finset
open RepeatedMeasurements.Foundations.Probability RepeatedMeasurements.Foundations.Decision

namespace RepeatLower

variable {τ : Type*} [Fintype τ]

/-- A common full-length law covers all labels and both rounding choices. -/
theorem ordered_mixture {K N : ℕ} {R : Matrix (Fin K) (Fin K) ℝ} {ν : ℕ → ℝ}
    {α : Type} [Fintype α] [Nonempty α] {U : Set ℝ} {C η δ : ℝ}
    {P S : (n : ℕ) → ℝ → (Fin n → α) → ℝ} {Y : Fin K → (Fin K → α) → ℝ}
    (family : OrderedPrefixFamily R ν η δ α P S Y) (values : ∀ i z, Y i z ∈ U)
    (hδ : 0 < δ)
    (hη : 0 < η) (hη' : η < 1) (hN : 1 < N) {d : τ → ℝ} (hd : IsProbVec d)
    {m k : τ → ℕ} (hm0 : ∀ t, 0 < m t) (hm : ∀ t, m t ≤ N)
    (hv : ∀ t, 0 < ν (k t)) (hk : ∀ t, k t ≤ K)
    (small : ∀ t, η / (m t * ν (k t)) ≤ (δ * (1 - η) / 2) ^ 2)
    (gap : ∀ t, C * ((N - m t : ℝ) / (m t * (N - 1 : ℝ))) <
      η * (η / (m t * ν (k t)))) :
    ∃ (p : τ × Equiv.Perm (Fin N) → ℝ) (A : τ × Equiv.Perm (Fin N) → Finset (Fin N)),
      IsProbVec p ∧ (∀ (i : Fin N) (f : τ → ℝ),
        expectation p (fun ω => if i ∈ A ω then f ω.1 else 0) =
          expectation d (fun t => (m t : ℝ) / N * f t)) ∧
      OrderedCounterexample p A (fun ω => k ω.1) (fun ω => hk ω.1) R α U C := by
  obtain ⟨p, A, hp, size, freq, upper⟩ := sample_plan hN hd hm0 hm
  let D (ω : τ × Equiv.Perm (Fin N)) := η / (m ω.1 * ν (k ω.1))
  have hD (ω) : 0 < D ω := div_pos hη
    (mul_pos (Nat.cast_pos.mpr (hm0 ω.1)) (hv ω.1))
  have rate (ω) :
      Fintype.card ↥(A ω) * (ν (k ω.1) / η) ≤ 1 / D ω := by
    have hm' : 0 < (m ω.1 : ℝ) := Nat.cast_pos.mpr (hm0 ω.1)
    have positive := hv ω.1
    unfold D
    rw [Fintype.card_coe, size]
    field_simp
    exact le_rfl
  refine ⟨p, A, hp, freq, _, η * expectation p D, ?_,
    ⟨fun ω _ => 1 / (m ω.1 : ℝ), upper⟩, fun Q => ?_⟩
  · rw [← expectation_const_mul, ← expectation_const_mul]
    exact strict_mixture hp fun ω => gap ω.1
  · exact ordered_floor (I := fun ω => ↥(A ω)) family values hp (fun ω => hk ω.1)
      hδ hη' hD (fun ω => small ω.1) rate Q

end RepeatLower

end RepeatedMeasurements.Statistics.Estimation
