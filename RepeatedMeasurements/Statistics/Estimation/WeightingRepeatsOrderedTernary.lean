module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedQuadrature
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerMatrix
import Mathlib.Tactic

@[expose] public section

/-! # Ternary innovations for arbitrary positive definite correlations -/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation

open Matrix Finset
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

namespace OrderedExperiment.Ternary

variable {K : ℕ} {B R : Matrix (Fin K) (Fin K) ℝ}

theorem reverse (B : Matrix (Fin K) (Fin K) ℝ) (i : Fin K) (w : Fin K → Option Bool) :
    loaded B value i (flipNode ∘ w) = - loaded B value i w := by
  simp [loaded, mulVec, dotProduct, odd, sum_neg_distrib]

theorem ternaryLaw (hb : B.IsLowerTriangular) (hu : IsUnit B.det) (he : B * Bᵀ = R)
    (h : Fin K → ℝ) (hh : B *ᵥ h = fun _ => 1) :
    LinearLaw R (base K) (correction h) (loaded B value) := by
  refine ⟨positive, norm _ _, ?_, ?_, ?_, correction_norm h, ?_, loaded_correction B h hh,
    loaded_before hb value, ?_⟩
  · intro i
    have h0 : ∀ j : Fin K, expectation (base K) (fun w => value (w j)) = (0 : Fin K → ℝ) j :=
      centered
    rw [loaded_first B h0, mulVec_zero]
    rfl
  · intro i j
    rw [loaded_second B independent, Matrix.one_mul, he]

  · intro i j l
    refine oddMoment _ _ (fun w => flipNode ∘ w) ?_ symmetric ?_
    · intro w
      funext j
      exact involutive (w j)
    · intro w
      simp [reverse]
  · intro i
    have h0 : ∀ j : Fin K, expectation (correction h) (fun w => value (w j)) =
        (0 : Fin K → ℝ) j := correction_mean h
    rw [loaded_first B h0, mulVec_zero]
    rfl
  · intro i f hf ho
    exact loaded_step hb hu i f (innovation_zero i flipNode involutive
      (single i) value odd hf) ho

end OrderedExperiment.Ternary

/-- One ordered finite experiment with ternary innovations suffices
for all prefix lengths of every positive definite correlation matrix. -/
theorem weightingRepeatsOrderedTernary : WeightingRepeatsOrderedTernary := by
  intro K R hR hd
  obtain ⟨B, hb, he, hu⟩ := OrderedExperiment.triangularFactor hR
  let h := B⁻¹ *ᵥ (fun _ => 1)
  have hh : B *ᵥ h = fun _ => 1 := by
    unfold h
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv B hu, one_mulVec]
  exact (OrderedExperiment.Ternary.ternaryLaw hb hu he h hh).witness hR hd fun _ _ =>
    Set.mem_univ _

/-- Real readings of finite support give strict separation from every
factor violating the ordered precision criterion. -/
theorem weightingRepeatsOrderedRealLower : WeightingRepeatsOrderedRealLower := by
  intro K R hR hd
  exact weightingRepeatLowerMatrix_of_witness (Set.mem_univ _) (Set.mem_univ _)
    (fun _ hk hK => one_le_orderedPrecision hR hd hk hK)
    (weightingRepeatsOrderedTernary R hR hd)

end RepeatedMeasurements.Statistics.Estimation
