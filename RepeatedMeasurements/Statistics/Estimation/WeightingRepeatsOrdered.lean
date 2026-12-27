module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedStatement
import Mathlib.Tactic

@[expose] public section

/-! # Precision of a prefix under a covariance matrix ceiling -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

open Matrix

variable {K k : ℕ} {R : Matrix (Fin K) (Fin K) ℝ}

/-! For the classical inverse-covariance weights see Aitken (1936),
Liang and Zeger (1986, equation 6), and the effective sample size
of Faes et al. (2009, equation 6). An independent Lean precedent for
the Gauss–Markov argument with a specified whitening map is
`LeanRegression.FixedDesign.aitken_gls_blue`. Here we work directly
with the leading matrices of the covariance ceiling. -/

theorem leadingSquare_posDef (hR : R.PosDef) (hK : k ≤ K) :
    (leadingSquare R hK).PosDef :=
  hR.submatrix (Fin.castLE_injective hK)

theorem orderedWeights_solve (hR : R.PosDef) (hK : k ≤ K) :
    leadingSquare R hK *ᵥ orderedWeights R hK = fun _ => 1 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (leadingSquare_posDef hR hK).isUnit
  rw [orderedWeights, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]

theorem orderedPrecision_eq (R : Matrix (Fin K) (Fin K) ℝ) (hK : k ≤ K) :
    orderedPrecision R k = ∑ i, orderedWeights R hK i :=
  dite_eq_left hK

theorem orderedWeights_energy (hR : R.PosDef) (hK : k ≤ K) :
    orderedWeights R hK ⬝ᵥ leadingSquare R hK *ᵥ orderedWeights R hK = orderedPrecision R k := by
  rw [orderedWeights_solve hR, orderedPrecision_eq R hK]
  simp [dotProduct]

/-- The variational formula for intercept precision, evaluated at any proposed weights. -/
theorem orderedPrecision_lower (hR : R.PosDef) (hK : k ≤ K) (v : Fin k → ℝ) :
    2 * ∑ i, v i - v ⬝ᵥ leadingSquare R hK *ᵥ v ≤ orderedPrecision R k := by
  have h := leadingSquare_posDef hR hK
  have hsym : (leadingSquare R hK)ᵀ = leadingSquare R hK := by
    simpa using h.isHermitian.eq
  have hc := h.posSemidef.dotProduct_mulVec_nonneg (orderedWeights R hK - v)
  have hu : orderedWeights R hK ⬝ᵥ leadingSquare R hK *ᵥ v = ∑ i, v i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym, orderedWeights_solve hR]
    simp [dotProduct]
  have hv : v ⬝ᵥ leadingSquare R hK *ᵥ orderedWeights R hK = ∑ i, v i := by
    rw [orderedWeights_solve hR]
    simp [dotProduct]
  simp only [star_trivial, mulVec_sub, sub_dotProduct, dotProduct_sub,
    orderedWeights_energy hR, hu, hv] at hc
  linarith

theorem one_le_orderedPrecision (hR : R.PosDef) (hdiag : ∀ i, R i i = 1)
    (hk : 1 ≤ k) (hK : k ≤ K) : 1 ≤ orderedPrecision R k := by
  let j : Fin k := ⟨0, hk⟩
  have h := orderedPrecision_lower hR hK (Pi.single j 1)
  simp [leadingSquare, hdiag] at h
  linarith

end

end RepeatedMeasurements.Statistics.Estimation
