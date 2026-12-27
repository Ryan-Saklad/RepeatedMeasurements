module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsDependentStatement
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! # The generalized least squares weights for a prefix of ordered readings

The ordering of measurements matters. A shorter observed prefix uses the
inverse of its own covariance matrix.
-/

namespace RepeatedMeasurements.Statistics.Estimation

open Matrix

noncomputable section

variable {K : ℕ}

/-- The leading principal matrix corresponding to the first `k` readings. -/
def leadingSquare (R : Matrix (Fin K) (Fin K) ℝ) {k : ℕ} (hk : k ≤ K) :=
  R.submatrix (Fin.castLE hk) (Fin.castLE hk)

/-- Unnormalized generalized least squares coefficients for a common mean. -/
def orderedWeights (R : Matrix (Fin K) (Fin K) ℝ) {k : ℕ} (hk : k ≤ K) :=
  (leadingSquare R hk)⁻¹ *ᵥ (fun _ => 1)

/-- Precision attained by generalized least squares, with zero as a
convention for counts beyond the available sequence. -/
def orderedPrecision (R : Matrix (Fin K) (Fin K) ℝ) (k : ℕ) : ℝ :=
  if hk : k ≤ K then ∑ i, orderedWeights R hk i else 0

end

end RepeatedMeasurements.Statistics.Estimation
