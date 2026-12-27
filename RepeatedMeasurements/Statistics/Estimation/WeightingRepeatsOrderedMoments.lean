module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrdered
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedCapStatement
import Mathlib.Tactic

@[expose] public section

/-! # Achieved precision under ordered covariance bounds -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

open Matrix

variable {K k : ℕ} {R M : Matrix (Fin K) (Fin K) ℝ} {x : ℝ}

/-- Test the matrix inequality in the score direction. In the entrywise
case both coefficient factors have the required sign. -/
theorem OrderedCap.project (h : OrderedCap R x M) (hR : R.PosDef) (hk : k ≤ K) :
    orderedWeights R hk ⬝ᵥ leadingSquare M hk *ᵥ orderedWeights R hk ≤
      (1 - x ^ 2) * orderedPrecision R k := by
  rw [← orderedWeights_energy hR hk]
  rcases h with h | ⟨hw, hc⟩
  · have ht : ((1 - x ^ 2) • leadingSquare R hk - leadingSquare M hk).PosSemidef :=
      h.submatrix (Fin.castLE hk)
    have hd := ht.dotProduct_mulVec_nonneg (orderedWeights R hk)
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul] at hd
    exact sub_nonneg.mp hd
  · simp only [dotProduct, mulVec, mul_sum, leadingSquare, Matrix.submatrix_apply]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (hc _ _) (hw k hk j)) (hw k hk i)).trans_eq ?_
    ring

namespace OrderedReadings

variable {ι X : Type*} [MeasurableSpace X]
    {P : ι → Measure X} {Y : ι → Fin K → X → ℝ} {m : ι → ℝ}

/-- The covariance matrix determines the variance of every tested linear combination. -/
theorem variance_prefix (h : OrderedReadings P Y m R) (i : ι)
    (hk : k ≤ K) (u : Fin k → ℝ) :
    Var[fun z => ∑ j, u j * Y i (Fin.castLE hk j) z; P i] =
      u ⬝ᵥ leadingSquare (readingCovariance (P i) (Y i)) hk *ᵥ u := by
  have hp := h.prob i
  rw [variance_fun_sum (fun j => (h.square i (Fin.castLE hk j)).const_mul (u j))]
  simp only [covariance_const_mul_left, covariance_const_mul_right, dotProduct, mulVec,
    leadingSquare, Matrix.submatrix_apply, readingCovariance, Matrix.of_apply, mul_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

/-- Each requested prefix gives an unbiased site summary of the stated precision. -/
theorem scored (h : OrderedReadings P Y m R) (hR : R.PosDef) (hd : ∀ j, R j j = 1) :
    ScoredReadings P Y m (orderedScore R) (orderedPrecision R) := by
  refine ⟨h.prob, h.unit, one_le_orderedPrecision hR hd, ?_⟩
  intro i k hk hp
  have prob := h.prob i
  have hν : 0 < orderedPrecision R k := zero_lt_one.trans_le (one_le_orderedPrecision hR hd hp hk)
  let u := orderedWeights R hk
  let F (z : X) := ∑ j, u j * Y i (Fin.castLE hk j) z
  have hs (j) := (h.square i (Fin.castLE hk j)).const_mul (u j)
  have hF : MemLp F 2 (P i) := memLp_finsetSum _ fun j _ => hs j
  let c := 1 / orderedPrecision R k
  let Z (z : X) := c * F z - m i
  have hz : MemLp Z 2 (P i) := (hF.const_mul c).sub (memLp_const _)
  have he : (∫ z, Z z ∂P i) = 0 := by
    unfold Z F c
    rw [integral_sub ((hF.const_mul _).integrable one_le_two) (integrable_const _),
      integral_const_mul, integral_finsetSum _ (fun j _ => (hs j).integrable one_le_two)]
    simp only [integral_const_mul, h.mean, ← sum_mul, u, ← orderedPrecision_eq R hk]
    simp [hν.ne']
  have hv : (∫ z, Z z ^ 2 ∂P i) ≤ (1 - m i ^ 2) / orderedPrecision R k := by
    have hv := variance_eq_sub hz
    rw [he, zero_pow (by decide : 2 ≠ 0), sub_zero] at hv
    change Var[Z; P i] = ∫ z, Z z ^ 2 ∂P i at hv
    rw [← hv]
    unfold Z
    rw [variance_sub_const (hF.const_mul c).aestronglyMeasurable, variance_const_mul]
    unfold F
    rw [h.variance_prefix i hk]
    refine (mul_le_mul_of_nonneg_left ((h.ceiling i).project hR hk) (sq_nonneg c)).trans_eq ?_
    unfold c
    field_simp
  have heq : (fun z => orderedScore R k (fun j => Y i (Fin.castLE hk j) z) - m i) = Z := by
    funext z
    simp [Z, F, u, c, orderedScore, hk, dotProduct, div_eq_mul_inv, mul_comm]
  rw [heq]
  exact ⟨hz, he, hv⟩

end OrderedReadings

end

end RepeatedMeasurements.Statistics.Estimation
