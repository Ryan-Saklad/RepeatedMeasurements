module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerOne
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerProfile
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerSizes
import Mathlib.Tactic

@[expose] public section

/-! # Sharpness for any prescribed repetition frequencies

Each unit has the specified unconditional frequency at every repetition count.
We separate one fixed exact weighted rule from every estimator of the repeated
outcomes. Even the hard outcome law can be chosen equal across all sites.
-/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation

open Finset MeasureTheory
open RepeatedMeasurements.Foundations.Probability RepeatedMeasurements.Foundations.Decision


namespace RepeatLower

theorem exact_frequency {τ : Type} [Fintype τ] [DecidableEq τ]
    (d q : τ → ℝ) (hq : ∀ t, 0 < q t) {N : ℕ} (hN : 1 < N) (t : τ) :
    expectation (Function.uncurry (jointMass d (fun u => roundingLaw (N * q u))))
      (fun ω => (rounded (N * q ω.1) ω.2 : ℝ) / N * (if ω.1 = t then 1 else 0)) =
      d t * q t := by
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hN
  have cond (u : τ) :
      expectation (roundingLaw (N * q u))
        (fun z => (rounded (N * q u) z : ℝ) / N * (if u = t then 1 else 0)) =
        if u = t then q t else 0 := by
    by_cases h : u = t
    · subst u
      have hu : 0 ≤ N * q t := (mul_pos hn (hq t)).le
      simp only [↓reduceIte, mul_one, div_eq_mul_inv, expectation_mul_const, rounding_mean hu]
      field_simp
    · simp [h, expectation]
  rw [iterated]
  simp only [cond]
  simp [expectation]

end RepeatLower

open RepeatLower

theorem weightingRepeatLowerProfile : WeightingRepeatLowerProfile := by
  intro τ _ _ _ a k C ha hA hk fail
  rcases lt_or_ge C 1 with small | hC
  · obtain ⟨p, A, label, hp, freq, counter⟩ := one_site k ha hA small
    exact ⟨Option τ, inferInstance, 1, by decide, p, A, label, hp, freq, counter⟩
  obtain ⟨d, q, hd, hq⟩ := choose_design ha hA hk hC (fail.resolve_left (not_lt.mpr hC))
  obtain ⟨s, N, hs, hN, size⟩ := choose_sizes (q := q) hC hk
    (fun t => ⟨(hq t).1, (hq t).2.1⟩) (fun t => (hq t).2.2.2)
  let R (t : τ) := roundingLaw (N * q t)
  have hR (t) : IsProbVec (R t) :=
    roundingLaw_prob (mul_nonneg (Nat.cast_nonneg _) (hq t).1.le)
  let m (ω : τ × Bool) := rounded (N * q ω.1) ω.2
  obtain ⟨p, A, hp, select, counter⟩ := mixture_counterexample (m := m)
    (k := fun ω => k ω.1) (C := C) hN (draw_prob hd hR)
    (fun ω => (size ω.1 ω.2).1) (fun ω => (size ω.1 ω.2).2.1) hs
    (fun ω => (size ω.1 ω.2).2.2)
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

theorem weightingRepeatLower : WeightingRepeatLower := by
  intro k hk ρ h0 h1 C hC
  have fail : C < 1 ∨ (∃ _ : Unit, 0 < ρ ∧ C * k ≤ 1) ∨
      1 - (∑ _ : Unit, ρ) < ∑ _ : Unit, ρ / (C * k - 1) := by
    by_cases small : C < 1
    · exact Or.inl small
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hD := one_le_mul_of_one_le_of_one_le (le_of_not_gt small) hk'
    have h := (lt_div_iff₀ (mul_pos (by positivity) (sub_pos.mpr h1))).mp
      ((lt_max_iff.mp hC).resolve_left small)
    rcases hD.eq_or_lt with zero | pos
    · exact Or.inr (Or.inl ⟨(), by nlinarith, zero.ge⟩)
    · right
      right
      simp only [Fintype.sum_unique]
      apply (lt_div_iff₀ (sub_pos.mpr pos)).mpr
      linarith
  obtain ⟨Ω, f, N, hN, p, A, label, hp, freq, counter⟩ :=
    weightingRepeatLowerProfile (fun _ : Unit => ρ) (fun _ => k) C (fun _ => h0)
      (by simpa using h1.le) (fun _ => hk) fail
  exact ⟨Ω, f, N, hN, p, A, hp, fun i => by simpa using freq i (), counter⟩

end RepeatedMeasurements.Statistics.Estimation
