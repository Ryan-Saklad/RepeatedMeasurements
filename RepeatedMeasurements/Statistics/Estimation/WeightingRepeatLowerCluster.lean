module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLower
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerClusterOne
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerClusterMixture
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerEffectiveSizes
import Mathlib.Tactic

@[expose] public section

/-! # The sharp frequency test for correlated readings

Use inverse information averaged over an exactly rounded sampling plan.
The proof is conditional only on the stated common family of sign laws.
-/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation

open Finset
open RepeatedMeasurements.Foundations.Probability RepeatedMeasurements.Foundations.Decision

open RepeatLower


/-- A simultaneous information bound for all prefixes suffices for full profile sharpness. -/
theorem weightingRepeatLowerCluster_of_prefix
    (prefixFamily : WeightingRepeatsCluster) : WeightingRepeatLowerCluster := by
  intro τ _ _ _ a k K r C ha hA hk0 hk hr hr' fail
  by_cases small : C < 1 ∧ (∑ t, a t) < 1
  · obtain ⟨p, A, label, hp, freq, counter⟩ :=
      cluster_one_site k hk r ha small.2 small.1
    exact ⟨Option τ, inferInstance, 1, by decide, p, A, label, hp, freq, counter⟩
  let v (t) := effectiveCount r (k t)
  have hv (t) : 1 ≤ v t := effectiveCount_ge_one hr hr' (hk0 t)
  obtain ⟨B, hB, hC, d, q, hd, hq⟩ :
      ∃ B : ℝ, 1 ≤ B ∧ C ≤ B ∧ ∃ d q : τ → ℝ, IsProbVec d ∧ ∀ t,
        0 < q t ∧ q t ≤ 1 ∧ d t * q t = a t ∧ B * v t * (1 - q t) < 1 := by
    rcases lt_or_ge C 1 with lt | ge
    · have total := hA.antisymm (le_of_not_gt (fun h => small ⟨lt, h⟩))
      exact ⟨1, le_rfl, lt.le, a, fun _ => 1, ⟨ha, total⟩, fun t => by simp⟩
    exact ⟨C, ge, le_rfl, choose_design_real ha hA hv ge (fail.resolve_left (not_lt.mpr ge))⟩
  obtain ⟨η, hη, hη', margin⟩ := joint_margin (fun t => (hq t).2.2.2)
  obtain ⟨δ, hδ, P, S, family⟩ := prefixFamily r η K hr hr' hη hη'
  have cap : 0 < (δ * (1 - η) / 2) ^ 2 := by have := sub_pos.mpr hη'; positivity
  obtain ⟨N, hN, size⟩ := effective_sizes (q := q) hB hv hη cap
    (fun t => ⟨(hq t).1, (hq t).2.1⟩) margin
  let R (t : τ) := roundingLaw (N * q t)
  have hR (t) : IsProbVec (R t) :=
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
    cluster_mixture (m := m) (k := fun ω => k ω.1) (C := C) family hδ hr hη hη' hN
      (draw_prob hd hR) (fun ω => (size ω.1 ω.2).1) (fun ω => (size ω.1 ω.2).2.1)
      (fun ω => hk0 ω.1) (fun ω => hk ω.1) (fun ω => (size ω.1 ω.2).2.2.1) gap
  refine ⟨(τ × Bool) × Equiv.Perm (Fin N), inferInstance, N, by omega, p, A,
    fun ω => ω.1.1, hp, ?_, counter⟩
  intro i t
  have h := select i (fun ω => if ω.1 = t then 1 else 0)
  rw [show expectation (Function.uncurry (jointMass d R))
      (fun ω => (m ω : ℝ) / N * (if ω.1 = t then 1 else 0)) = d t * q t from
    exact_frequency d q (fun u => (hq u).1) hN t, (hq t).2.2.1] at h
  refine Eq.trans (congrArg (expectation p) ?_) h
  funext ω
  by_cases hω : i ∈ A ω <;> simp [hω]

end RepeatedMeasurements.Statistics.Estimation
