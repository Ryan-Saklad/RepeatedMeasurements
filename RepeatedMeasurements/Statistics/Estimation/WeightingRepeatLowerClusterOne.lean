module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerClusterStatement
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerOne
import Mathlib.Tactic

@[expose] public section

/-! # Omitted sites and correlated readings

If the site can be omitted, deterministic signs suffice to defeat every proposed
factor below one. They attain the covariance ceiling for any choice of the
correlation parameter.
-/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation

open Finset
open RepeatedMeasurements.Foundations.Probability RepeatedMeasurements.Foundations.Decision

namespace RepeatLower


open RepeatedMeasurements.Foundations.Choice (boolSign boolSign_true boolSign_false boolSign_sq abs_boolSign)

/-- A deterministic sign vector attains the covariance ceiling. -/
theorem deterministic_sign_law (K : ℕ) (r : ℝ) (b : Bool) :
    IsClusterSignLaw K r (boolSign b)
      (fun z => if z = (fun _ : Fin K => b) then 1 else 0) := by
  refine ⟨isProbVec_dirac _, (abs_boolSign b).le, ?_, ?_, ?_⟩
  · intro i
    simp [expectation, ite_mul]
  · intro i j _
    simp [expectation, ite_mul, boolSign_sq]
  · intro e z
    have eq : z ∘ e = (fun _ => b) ↔ z = (fun _ => b) := by
      constructor
      · intro h
        funext i
        simpa using congrFun h (e.symm i)
      · rintro rfl
        rfl
    simp only [eq]

/-- At a draw with no readings the statistic cannot distinguish the two endpoint laws. -/
theorem cluster_one_site {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {a : τ → ℝ} (k : τ → ℕ) {K : ℕ} (hk : ∀ t, k t ≤ K) (r : ℝ)
    {C : ℝ} (ha : ∀ t, 0 ≤ a t) (hA : (∑ t, a t) < 1) (hC : C < 1) :
    ∃ (p : Option τ → ℝ) (A : Option τ → Finset (Fin 1)) (label : Option τ → τ),
      IsProbVec p ∧ (∀ (i : Fin 1) (t : τ),
        expectation p (fun ω => if label ω = t ∧ i ∈ A ω then 1 else 0) = a t) ∧
      ClusterCounterexample p A (fun ω => k (label ω)) (fun ω => hk (label ω)) r C := by
  obtain ⟨p, A, label, hp, hn, empty, freq, upper⟩ := one_site_plan ha hA.le
  let e := 1 - ∑ t, a t
  have he : 0 < e := sub_pos.mpr hA
  refine ⟨p, A, label, hp, freq, e, e, mul_lt_of_lt_one_left he hC,
    ⟨fun _ _ => 1, upper⟩, fun Q => ?_⟩
  let u := Q none (fun _ _ => false)
  let b : Bool := decide (u ≤ 0)
  let P := fun z => if z = (fun _ : Fin K => b) then (1 : ℝ) else 0
  let x : ℝ := boolSign b
  have adverse : 1 ≤ (u - x) ^ 2 := by
    unfold x b
    by_cases h : u ≤ 0
    · simp only [decide_eq_true h, boolSign_true]
      nlinarith
    · simp only [decide_eq_false h, boolSign_false]
      nlinarith
  have law : IsClusterSignLaw K r x P := deterministic_sign_law K r b
  let loss (ω) := expectation (tensor fun _ : ↥(A ω) => P) fun z =>
    (Q ω (fun i => z i ∘ Fin.castLE (hk (label ω))) - x) ^ 2
  have each (ω) : IsProbVec (tensor fun _ : ↥(A ω) => P) :=
    isProbVec_tensor fun _ => law.prob
  have miss : 1 ≤ loss none := by
    rw [← expectation_const_of_sum (each none).sum_eq_one 1]
    refine expectation_mono (each none).nonneg fun z => ?_
    have eq : (fun i => z i ∘ Fin.castLE (hk (label none))) = (fun _ _ => false) := by
      funext i
      have hi := i.property
      simp [empty] at hi
    rw [eq]
    exact adverse
  refine ⟨x, P, law, ?_⟩
  change e ≤ expectation p loss
  rw [expectation, Fintype.sum_option, hn]
  exact le_add_of_le_of_nonneg (le_mul_of_one_le_right he.le miss)
    (sum_nonneg fun t _ => mul_nonneg (hp.nonneg _) (expectation_nonneg
      (each (some t)).nonneg fun _ => sq_nonneg _))

end RepeatLower

end RepeatedMeasurements.Statistics.Estimation
