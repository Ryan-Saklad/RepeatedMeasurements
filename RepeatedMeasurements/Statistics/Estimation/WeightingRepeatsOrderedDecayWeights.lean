module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedDecayBlock
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedSharp
import Mathlib.Tactic

@[expose] public section

/-! # Prefix weights and information for variable edge correlations -/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation.Decaying

open Finset Matrix

variable {n K : ℕ} (r : ℕ → ℝ)

/-- Elimination changes only the final existing coefficient and appends
the coefficient of the new reading. -/
def extend (u : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ :=
  Fin.snoc (u - Pi.single (Fin.last n) (r n / (1 + r n))) (1 / (1 + r n))

theorem reduce_extend (u : Fin (n + 1) → ℝ) : reduce r (extend r u) = u := by
  funext i
  by_cases hi : i = Fin.last n
  · subst i
    simp [extend, reduce]
    ring
  · simp [extend, reduce, Pi.single_eq_of_ne hi]

theorem solve_extend (u : Fin (n + 1) → ℝ)
    (h : decayingCorrelation r (n + 1) *ᵥ u = fun _ => 1) (hr : 0 ≤ r n) :
    decayingCorrelation r (n + 2) *ᵥ extend r u = fun _ => 1 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [last, reduce_extend, h]
    simp only [extend, Fin.snoc_last]
    have : 0 < 1 + r n := by positivity
    field_simp
    ring
  · rw [earlier, reduce_extend, h]

theorem nonnegative_extend (u : Fin (n + 1) → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hl : 1 / 2 ≤ u (Fin.last n))
    (hr : 0 ≤ r n ∧ r n < 1) :
    (∀ i, 0 ≤ extend r u i) ∧ 1 / 2 ≤ extend r u (Fin.last (n + 1)) := by
  have hp : 0 < 1 + r n := by linarith [hr.1]
  have hv : 1 / 2 ≤ 1 / (1 + r n) := by
    rw [le_div_iff₀ hp]
    linarith [hr.2]
  simp only [extend, Fin.snoc_last]
  refine ⟨?_, hv⟩
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    positivity
  · rw [Fin.snoc_castSucc, Pi.sub_apply]
    by_cases hj : j = Fin.last n
    · subst j
      rw [Pi.single_eq_same, sub_nonneg]
      apply le_trans _ hl
      rw [div_le_iff₀ hp]
      linarith [hr.2]
    · simpa only [Pi.single_eq_of_ne hj, sub_zero] using hu j

theorem sum_extend (u : Fin (n + 1) → ℝ) :
    ∑ i, extend r u i = (∑ i, u i) + (1 - r n) / (1 + r n) := by
  rw [Fin.sum_univ_castSucc]
  simp only [extend, Fin.snoc_last, Fin.snoc_castSucc, Pi.sub_apply, sum_sub_distrib]
  simp only [Pi.single_apply]
  simp
  ring

/-- The solution is nonnegative, has a sizeable terminal coefficient,
and its coordinate sum is the common-mean information. -/
theorem solution (n : ℕ) (hr : ∀ i, i < n → 0 ≤ r i ∧ r i < 1) :
    ∃ u : Fin (n + 1) → ℝ, decayingCorrelation r (n + 1) *ᵥ u = (fun _ => 1) ∧
      (∀ i, 0 ≤ u i) ∧ 1 / 2 ≤ u (Fin.last n) ∧
      ∑ i, u i = 1 + ∑ j ∈ range n, (1 - r j) / (1 + r j) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1, ?_, fun _ => zero_le_one, by norm_num, by simp⟩
    funext i
    rw [show decayingCorrelation r 1 = 1 by
      ext j l
      rw [Subsingleton.elim j l, diag, Matrix.one_apply_eq], one_mulVec]
  | succ n ih =>
    obtain ⟨u, hs, hn, hl, hsum⟩ := ih (fun i hi => hr i (Nat.lt_succ_of_lt hi))
    have h := hr n (Nat.lt_succ_self n)
    obtain ⟨hn', hl'⟩ := nonnegative_extend r u hn hl h
    refine ⟨extend r u, solve_extend r u hs h.1, hn', hl', ?_⟩
    rw [sum_extend, hsum, sum_range_succ, add_assoc]

theorem weights (hr : ∀ i, i + 1 < K → 0 ≤ r i ∧ r i < 1) (hk : n + 1 ≤ K) :
    (∀ i, 0 ≤ orderedWeights (decayingCorrelation r K) hk i) ∧
    orderedPrecision (decayingCorrelation r K) (n + 1) =
      1 + ∑ j ∈ range n, (1 - r j) / (1 + r j) := by
  have hR := positive r K hr
  obtain ⟨u, hs, hn, _, hsum⟩ :=
    solution r n (fun i hi => hr i (lt_of_lt_of_le (Nat.succ_lt_succ hi) hk))
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (leadingSquare_posDef hR hk).isUnit
  have hu : orderedWeights (decayingCorrelation r K) hk = u := by
    rw [orderedWeights, ← hs, ← leading r hk, mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, one_mulVec]
  rw [orderedPrecision_eq _ hk, hu]
  exact ⟨hn, hsum⟩

/-- The predictor uses only the preceding reading. -/
theorem predict (hr : ∀ i, i + 1 < K → 0 ≤ r i ∧ r i < 1)
    (n : ℕ) (hn : n + 1 < K) :
    orderedPredictor (decayingCorrelation r K) ⟨n + 1, hn⟩ =
      Pi.single (Fin.last n) (r n) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (leadingSquare_posDef (positive r K hr) hn.le).isUnit
  have he : (fun i : Fin (n + 1) =>
      decayingCorrelation r K (Fin.castLE hn.le i) ⟨n + 1, hn⟩) =
      leadingSquare (decayingCorrelation r K) hn.le *ᵥ Pi.single (Fin.last n) (r n) := by
    funext i
    change decayingCorrelation r (n + 2) i.castSucc (Fin.last (n + 1)) =
      decayingCorrelation r (n + 1) i ⬝ᵥ Pi.single (Fin.last n) (r n)
    rw [dotProduct_single, last_column]
  change (leadingSquare (decayingCorrelation r K) hn.le)⁻¹ *ᵥ
    (fun i : Fin (n + 1) => decayingCorrelation r K (Fin.castLE hn.le i) ⟨n + 1, hn⟩) = _
  rw [he, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]

theorem predictor_bound (hr : ∀ i, i + 1 < K → 0 ≤ r i ∧ r i < 1) (i : Fin K) :
    (∑ j, |orderedPredictor (decayingCorrelation r K) i j|) < 1 := by
  obtain ⟨i, hi⟩ := i
  cases i with
  | zero => simp
  | succ n =>
    rw [predict r hr n hi]
    have hp := hr n hi
    rw [sum_eq_single_of_mem (Fin.last n) (mem_univ _)]
    · simpa [abs_of_nonneg hp.1] using hp.2
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]

end RepeatedMeasurements.Statistics.Estimation.Decaying
