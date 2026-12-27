module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedReflection
import Mathlib.Analysis.Matrix.LDL
import Mathlib.Tactic

@[expose] public section

/-! # Lower triangular loadings for the ordered experiment

We specialize Alexander Bentkamp's LDL decomposition in Mathlib and move
the square root of the diagonal factor into the columns of the loadings.
-/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation.OrderedExperiment

open Matrix Finset
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

variable {K : ℕ} {R : Matrix (Fin K) (Fin K) ℝ}

/-- A real lower triangular square factor with invertible determinant. -/
theorem triangularFactor (hR : R.PosDef) :
    ∃ B : Matrix (Fin K) (Fin K) ℝ, B.IsLowerTriangular ∧
      B * Bᵀ = R ∧ IsUnit B.det := by
  let d := fun i => Real.sqrt (LDL.diagEntries hR i)
  let L := LDL.lower hR
  let B := L * diagonal d
  have hd : diagonal d * diagonal d = LDL.diag hR := by
    have hD : (LDL.diag hR).PosSemidef := by
      rw [LDL.diag_eq_lowerInv_conj]
      exact hR.posSemidef.mul_mul_conjTranspose_same _
    rw [diagonal_mul_diagonal, LDL.diag]
    congr 1
    funext i
    exact Real.mul_self_sqrt (by simpa [LDL.diag] using hD.diag_nonneg (i := i))
  have he : B * Bᵀ = R := by
    unfold B
    rw [transpose_mul, diagonal_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc L, hd]
    simpa only [conjTranspose_eq_transpose_of_trivial] using LDL.lower_conj_diag hR
  refine ⟨B, ?_, he, ?_⟩
  · intro i j hij
    rw [show B = L * diagonal d from rfl, mul_diagonal,
      show L i j = 0 from LDL.isLowerTriangular_lower hR hij, zero_mul]
  · have hu := (Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit
    rw [← he, det_mul, det_transpose] at hu
    exact isUnit_of_mul_isUnit_left hu

variable {α : Type} [Fintype α] {B : Matrix (Fin K) (Fin K) ℝ}
    {x : α → ℝ} {P : (Fin K → α) → ℝ}

/-- The lower triangular readout of a vector of innovations. -/
def loaded (B : Matrix (Fin K) (Fin K) ℝ) (x : α → ℝ) (i : Fin K) (w : Fin K → α) : ℝ :=
  (B *ᵥ (fun j => x (w j))) i

omit [Fintype α] in
theorem loaded_before (hb : B.IsLowerTriangular) (x : α → ℝ) (i : Fin K) :
    Before (i.val + 1) (loaded B x i) := by
  intro z w hzw
  unfold loaded mulVec dotProduct
  apply sum_congr rfl
  intro j _
  change B i j * x (z j) = B i j * x (w j)
  by_cases hj : j ≤ i
  · rw [hzw j (Nat.lt_succ_of_le hj)]
  · rw [show B i j = 0 from hb (lt_of_not_ge hj), zero_mul, zero_mul]

theorem loaded_integral (B : Matrix (Fin K) (Fin K) ℝ) (x : α → ℝ)
    (P f : (Fin K → α) → ℝ) (i : Fin K) :
    expectation P (fun w => loaded B x i w * f w) =
      (B *ᵥ (fun j => expectation P (fun w => x (w j) * f w))) i := by
  exact form_right P (fun i w => x (w i)) (le_refl K) (B i) f

theorem loaded_first (B : Matrix (Fin K) (Fin K) ℝ) {m : Fin K → ℝ}
    (hx : ∀ j, expectation P (fun w => x (w j)) = m j) (i : Fin K) :
    expectation P (loaded B x i) = (B *ᵥ m) i := by
  simpa [hx] using loaded_integral B x P (fun _ => 1) i

theorem loaded_second (B : Matrix (Fin K) (Fin K) ℝ)
    {C : Matrix (Fin K) (Fin K) ℝ}
    (hx : ∀ j l, expectation P (fun w => x (w j) * x (w l)) = C j l)
    (i j : Fin K) : expectation P (fun w => loaded B x i w * loaded B x j w) =
      (B * (C * Bᵀ)) i j := by
  rw [loaded_integral, Matrix.mul_apply]
  unfold mulVec dotProduct
  apply sum_congr rfl
  intro l _
  have e : expectation P (fun w => x (w l) * loaded B x j w) =
      ∑ k, B j k * expectation P (fun w => x (w l) * x (w k)) :=
    form_left P (fun i w => x (w i)) (le_refl K) (B j) (fun w => x (w l))
  simp only [e, hx, Matrix.mul_apply, transpose_apply]
  exact congrArg (B i l * ·) (sum_congr rfl fun _ _ => mul_comm _ _)

/-- Linear prediction for triangular loadings. If the earlier responses
have zero integral against f, the same holds at i by inverting the
lower triangular system and using the centered new innovation. -/
theorem loaded_step (hb : B.IsLowerTriangular) (hu : IsUnit B.det)
    (i : Fin K) (f : (Fin K → α) → ℝ) (hx : expectation P (fun w => x (w i) * f w) = 0)
    (ho : ∀ j : Fin K, j < i → expectation P (fun w => loaded B x j w * f w) = 0) :
    expectation P (fun w => loaded B x i w * f w) = 0 := by
  let g := fun j => expectation P (fun w => loaded B x j w * f w)
  let v := fun j => expectation P (fun w => x (w j) * f w)
  have e : g = B *ᵥ v := funext (loaded_integral B x P f)
  have inv : B⁻¹ *ᵥ g = v := by
    rw [e, mulVec_mulVec, Matrix.nonsing_inv_mul B hu, one_mulVec]
  let : Invertible B := ((Matrix.isUnit_iff_isUnit_det _).mpr hu).invertible
  have hi : (B⁻¹).IsLowerTriangular := blockTriangular_inv_of_blockTriangular hb

  have hdiag : B⁻¹ i i ≠ 0 :=
    hi.det_ne_zero_iff.mp (by rw [det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hu.ne_zero) i
  have hval : (B⁻¹ *ᵥ g) i = B⁻¹ i i * g i := by
    unfold mulVec dotProduct
    refine sum_eq_single_of_mem i (mem_univ i) ?_
    intro j _ hj
    change B⁻¹ i j * g j = 0
    rcases hj.lt_or_gt with hji | hij
    · rw [show g j = 0 from ho j hji, mul_zero]
    · rw [show B⁻¹ i j = 0 from hi hij, zero_mul]
  exact (mul_eq_zero.mp (hval.symm.trans ((congrFun inv i).trans hx))).resolve_left hdiag

end RepeatedMeasurements.Statistics.Estimation.OrderedExperiment
