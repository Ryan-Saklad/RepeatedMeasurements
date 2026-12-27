module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerMixture
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerPrefix
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsEffectiveCore
import Mathlib.Tactic

@[expose] public section

/-! # A strict comparison for mixed samples of correlated signs

For each label the exact estimator is the plain uniform sample mean. The
inverse-information weights used in the lower bound depend on the label
and the sample size. The adverse sequence law is common to every draw.
-/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation

open Finset
open RepeatedMeasurements.Foundations.Probability RepeatedMeasurements.Foundations.Decision

namespace RepeatLower


variable {τ : Type*} [Fintype τ]

theorem cluster_mixture {K N : ℕ} {r C η δ : ℝ}
    {P S : (n : ℕ) → ℝ → (Fin n → Bool) → ℝ}
    (family : IsPrefixFamily r η δ K P S) (hδ : 0 < δ) (hr : 0 ≤ r)
    (hη : 0 < η) (hη' : η < 1) (hN : 1 < N) {d : τ → ℝ} (hd : IsProbVec d)
    {m k : τ → ℕ} (hm0 : ∀ t, 0 < m t) (hm : ∀ t, m t ≤ N)
    (hk0 : ∀ t, 0 < k t) (hk : ∀ t, k t ≤ K)
    (small : ∀ t, η / (m t * effectiveCount r (k t)) ≤ (δ * (1 - η) / 2) ^ 2)
    (gap : ∀ t, C * ((N - m t : ℝ) / (m t * (N - 1 : ℝ))) <
      η * (η / (m t * effectiveCount r (k t)))) :
    ∃ (p : τ × Equiv.Perm (Fin N) → ℝ) (A : τ × Equiv.Perm (Fin N) → Finset (Fin N)),
      IsProbVec p ∧ (∀ (i : Fin N) (f : τ → ℝ),
        expectation p (fun ω => if i ∈ A ω then f ω.1 else 0) =
          expectation d (fun t => (m t : ℝ) / N * f t)) ∧
      ClusterCounterexample p A (fun ω => k ω.1) (fun ω => hk ω.1) r C := by
  obtain ⟨p, A, hp, size, freq, upper⟩ := sample_plan hN hd hm0 hm
  let D (ω : τ × Equiv.Perm (Fin N)) := η / (m ω.1 * effectiveCount r (k ω.1))
  have hD (ω) : 0 < D ω := div_pos hη
    (mul_pos (Nat.cast_pos.mpr (hm0 ω.1)) (effectiveCount_pos hr (hk0 ω.1)))
  have rate (ω) :
      Fintype.card ↥(A ω) * (effectiveCount r (k ω.1) / η) ≤ 1 / D ω := by
    have hm' : 0 < (m ω.1 : ℝ) := Nat.cast_pos.mpr (hm0 ω.1)
    have hv := effectiveCount_pos hr (hk0 ω.1)
    unfold D
    rw [Fintype.card_coe, size]
    field_simp
    exact le_rfl
  refine ⟨p, A, hp, freq, _, η * expectation p D, ?_,
    ⟨fun ω _ => 1 / (m ω.1 : ℝ), upper⟩, fun Q => ?_⟩
  · rw [← expectation_const_mul, ← expectation_const_mul]
    exact strict_mixture hp fun ω => gap ω.1
  · exact prefix_floor (I := fun ω => ↥(A ω)) family hp (fun ω => hk ω.1)
      hδ hη' hD (fun ω => small ω.1) rate Q

end RepeatLower

end RepeatedMeasurements.Statistics.Estimation
