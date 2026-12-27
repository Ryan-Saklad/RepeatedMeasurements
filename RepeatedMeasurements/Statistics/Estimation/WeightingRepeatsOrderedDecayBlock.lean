module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedDecayStatement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

@[expose] public section

/-! # The last observation of a decaying-product sequence

Block formulas for a nonstationary first-order autoregression. These are
the elementary matrix identities behind the known information recursion
of Kiseľák and Stehlík (2008) and Baran and Stehlík (2015, equation 2.1).
-/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation.Decaying

open Matrix Finset

variable {K n : ℕ} (r : ℕ → ℝ)

theorem diag (i : Fin K) : decayingCorrelation r K i i = 1 := by
  simp [decayingCorrelation]

theorem sym (i j : Fin K) : decayingCorrelation r K i j = decayingCorrelation r K j i := by
  simp only [decayingCorrelation, of_apply, min_comm i.val j.val, max_comm i.val j.val]

theorem hermitian (K : ℕ) : (decayingCorrelation r K).IsHermitian := by
  ext i j
  simpa using sym r j i

theorem leading (hk : n ≤ K) :
    leadingSquare (decayingCorrelation r K) hk = decayingCorrelation r n := rfl

theorem last_column (i : Fin (n + 1)) :
    decayingCorrelation r (n + 2) i.castSucc (Fin.last (n + 1)) =
      decayingCorrelation r (n + 1) i (Fin.last n) * r n := by
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  simp only [decayingCorrelation, of_apply, Fin.val_castSucc, Fin.val_last,
    min_eq_left i.isLt.le, max_eq_right i.isLt.le, min_eq_left hi, max_eq_right hi]
  exact prod_Ico_succ_top hi r

/-- Eliminate the last coordinate by adding its predictable part to
the coordinate immediately before it. -/
def reduce (x : Fin (n + 2) → ℝ) : Fin (n + 1) → ℝ :=
  (fun i => x i.castSucc) + Pi.single (Fin.last n) (r n * x (Fin.last (n + 1)))

theorem earlier (x : Fin (n + 2) → ℝ) (i : Fin (n + 1)) :
    (decayingCorrelation r (n + 2) *ᵥ x) i.castSucc =
      (decayingCorrelation r (n + 1) *ᵥ reduce r x) i := by
  change (∑ j, decayingCorrelation r (n + 2) i.castSucc j * x j) =
    decayingCorrelation r (n + 1) i ⬝ᵥ reduce r x
  rw [Fin.sum_univ_castSucc, last_column, reduce, dotProduct_add, dotProduct_single, mul_assoc]
  rfl

theorem last (x : Fin (n + 2) → ℝ) :
    (decayingCorrelation r (n + 2) *ᵥ x) (Fin.last (n + 1)) =
      r n * (decayingCorrelation r (n + 1) *ᵥ reduce r x) (Fin.last n) +
      (1 - r n ^ 2) * x (Fin.last (n + 1)) := by
  rw [← earlier]
  simp only [mulVec, dotProduct, Fin.sum_univ_castSucc (n := n + 1)]
  rw [diag, last_column, diag]
  have he : (∑ i : Fin (n + 1),
      decayingCorrelation r (n + 2) (Fin.last (n + 1)) i.castSucc * x i.castSucc) =
      r n * (∑ i : Fin (n + 1), decayingCorrelation r (n + 2)
        (Fin.last n).castSucc i.castSucc * x i.castSucc) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sym r _ i.castSucc, last_column]
    change decayingCorrelation r (n + 1) i (Fin.last n) * r n * x i.castSucc =
      r n * (decayingCorrelation r (n + 1) (Fin.last n) i * x i.castSucc)
    rw [sym r i (Fin.last n)]
    ring
  rw [he]
  ring

theorem energy (x : Fin (n + 2) → ℝ) :
    x ⬝ᵥ (decayingCorrelation r (n + 2) *ᵥ x) =
      reduce r x ⬝ᵥ (decayingCorrelation r (n + 1) *ᵥ reduce r x) +
      (1 - r n ^ 2) * (x (Fin.last (n + 1))) ^ 2 := by
  let z := decayingCorrelation r (n + 1) *ᵥ reduce r x
  have hz : reduce r x ⬝ᵥ z = (∑ i, x i.castSucc * z i) +
      r n * x (Fin.last (n + 1)) * z (Fin.last n) := by
    rw [reduce, add_dotProduct, single_dotProduct]
    rfl
  rw [hz]
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [earlier, last]
  unfold z
  ring

theorem positive_step (h : (decayingCorrelation r (n + 1)).PosDef)
    (hr : 0 ≤ r n ∧ r n < 1) : (decayingCorrelation r (n + 2)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hermitian _ _) ?_
  intro x hx
  rw [star_trivial, energy]
  have hp : 0 < 1 - r n ^ 2 := by nlinarith [hr.1, hr.2]
  by_cases hz : reduce r x = 0
  · have hlast : x (Fin.last (n + 1)) ≠ 0 := by
      intro hl
      apply hx
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact hl
      · simpa [reduce, hl] using congrFun hz j
    rw [hz, zero_dotProduct, zero_add]
    exact mul_pos hp (sq_pos_of_ne_zero hlast)
  · exact add_pos_of_pos_of_nonneg (by simpa using h.dotProduct_mulVec_pos hz)
      (mul_nonneg hp.le (sq_nonneg _))

theorem positive (K : ℕ) (hr : ∀ i, i + 1 < K → 0 ≤ r i ∧ r i < 1) :
    (decayingCorrelation r K).PosDef := by
  induction K with
  | zero =>
    have e : decayingCorrelation r 0 = 1 := by
      ext i
      exact Fin.elim0 i
    rw [e]
    exact .one
  | succ k ih =>
    cases k with
    | zero =>
      have e : decayingCorrelation r 1 = 1 := by
        ext i j
        rw [Subsingleton.elim i j, diag, Matrix.one_apply_eq]
      rw [e]
      exact .one
    | succ n =>
      exact positive_step r (ih (fun i hi => hr i (Nat.lt_succ_of_lt hi))) (hr n (Nat.lt_succ_self _))

end RepeatedMeasurements.Statistics.Estimation.Decaying
