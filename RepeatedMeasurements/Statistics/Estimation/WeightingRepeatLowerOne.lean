module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerMixture
import Mathlib.Tactic

@[expose] public section

/-! # One site and arbitrary repetition frequencies

Observing the site gives zero error for exact data. If the site is omitted, estimating
zero costs at most one. A common prior of sufficiently small concentration yields a
strict counterexample at every factor below one.
-/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation

open Finset MeasureTheory
open RepeatedMeasurements.Foundations.Probability RepeatedMeasurements.Foundations.Decision


namespace RepeatLower

/-- One retained site is read exactly, with the zero estimate on an omitted site. -/
theorem one_site_plan {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {a : τ → ℝ} (ha : ∀ t, 0 ≤ a t) (hA : (∑ t, a t) ≤ 1) :
    ∃ (p : Option τ → ℝ) (A : Option τ → Finset (Fin 1)) (label : Option τ → τ),
      IsProbVec p ∧ p none = 1 - ∑ t, a t ∧ A none = ∅ ∧
      (∀ (i : Fin 1) (t : τ),
        expectation p (fun ω => if label ω = t ∧ i ∈ A ω then 1 else 0) = a t) ∧
      ∀ x : Fin 1 → ℝ, (∀ i, |x i| ≤ 1) →
        samplingError p A (fun _ => uniformVec (Fin 1)) (weighting fun _ _ => 1) x ≤
          1 - ∑ t, a t := by
  classical
  let e := 1 - ∑ t, a t
  have he : 0 ≤ e := sub_nonneg.mpr hA
  let p (ω : Option τ) := ω.elim e a
  let A (ω : Option τ) : Finset (Fin 1) := ω.elim ∅ fun _ => univ
  let label (ω : Option τ) := ω.elim (Classical.arbitrary τ) id
  have hp : IsProbVec p := by
    constructor
    · rintro (_ | t)
      · exact he
      · exact ha t
    · rw [Fintype.sum_option]
      change e + (∑ t, a t) = 1
      exact sub_add_cancel _ _
  refine ⟨p, A, label, hp, rfl, rfl, ?_, ?_⟩
  · intro i t
    rw [Subsingleton.elim i 0]
    simp [expectation, Fintype.sum_option, A, label, p]
  · intro x hx
    have bound : (x 0) ^ 2 ≤ 1 := by
      nlinarith [(abs_le.mp (hx 0)).1, (abs_le.mp (hx 0)).2]
    have target : ∑ i, uniformVec (Fin 1) i * x i = x 0 := by simp
    have risk (ω : Option τ) :
        (weighting (S := fun t => ↥(A t)) (fun _ _ => 1) ω (fun j => x j) -
          ∑ i, uniformVec (Fin 1) i * x i) ^ 2 = ω.elim (x 0 ^ 2) fun _ => 0 := by
      rw [target]
      unfold weighting
      rw [sum_coe_sort (A ω) (fun i => 1 * x i)]
      cases ω <;> simp [A]
    simp only [samplingError, risk, expectation, Fintype.sum_option, p, Option.elim_none,
      Option.elim_some, mul_zero, sum_const_zero, add_zero]
    exact mul_le_of_le_one_right he bound

theorem one_site {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {a : τ → ℝ} (k : τ → ℕ) {C : ℝ} (ha : ∀ t, 0 ≤ a t) (hA : (∑ t, a t) ≤ 1)
    (hC : C < 1) :
    ∃ (p : Option τ → ℝ) (A : Option τ → Finset (Fin 1)) (label : Option τ → τ),
      IsProbVec p ∧ (∀ (i : Fin 1) (t : τ),
        expectation p (fun ω => if label ω = t ∧ i ∈ A ω then 1 else 0) = a t) ∧
      RepeatCounterexample p A (fun ω => k (label ω)) C := by
  let e := 1 - ∑ t, a t
  have he : 0 ≤ e := sub_nonneg.mpr hA
  obtain ⟨p, A, label, hp, hn, empty, freq, upper⟩ := one_site_plan ha hA
  refine ⟨p, A, label, hp, freq, ?_⟩
  let s := 1 - C
  have hs : 0 < s := sub_pos.mpr hC
  refine counterexample_of_floor (E := e) (by decide) hp A _ C hs (fun _ _ => 1) upper ?_
  · let f (ω : Option τ) :=
      s / ((1 + s) * ((A ω).card * (k (label ω) : ℝ) + s))
    change C * e < expectation p f
    rcases he.eq_or_lt with zero | pos
    · rw [← zero, mul_zero, ← expectation_const_of_sum hp.sum_eq_one (0 : ℝ)]
      exact strict_mixture hp fun ω => by unfold f; positivity
    · have lower : C < f none := by
        unfold f
        rw [empty, card_empty, Nat.cast_zero, zero_mul, zero_add]
        apply (lt_div_iff₀ (by positivity)).mpr
        have h : C * (1 + s) < 1 := by unfold s; nlinarith
        linarith only [mul_lt_mul_of_pos_right h hs]
      rw [expectation, Fintype.sum_option, hn, mul_comm C]
      exact lt_add_of_lt_of_nonneg (mul_lt_mul_of_pos_left lower pos)
        (sum_nonneg fun t _ => mul_nonneg (hp.nonneg _) (by unfold f; positivity))

end RepeatLower

end RepeatedMeasurements.Statistics.Estimation
