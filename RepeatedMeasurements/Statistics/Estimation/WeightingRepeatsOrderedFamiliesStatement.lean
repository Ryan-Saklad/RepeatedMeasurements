module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedIffStatement
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerMatrixStatement
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-! # Simultaneously least informative prefixes for a correlation matrix

An ordered real sequence with any positive definite correlation matrix
admits a common local family built from ternary innovations. Qaqish's
conditional linear model gives sign readings under an additional bound
on the prediction coefficients. The resulting strict risk comparisons
allow arbitrary estimators on the full observed prefixes.
-/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation

open Matrix

/-- Least squares prediction of reading j from its strict predecessors,
under the specified correlation matrix. For the first reading this
coefficient vector is empty. -/
def orderedPredictor {K : ℕ} (R : Matrix (Fin K) (Fin K) ℝ) (j : Fin K) :=
  (leadingSquare R j.isLt.le)⁻¹ *ᵥ fun i => R (Fin.castLE j.isLt.le i) j

/-- Ternary innovations suffice to attain every prefix precision locally. -/
def WeightingRepeatsOrderedTernary : Prop :=
  ∀ {K : ℕ} (R : Matrix (Fin K) (Fin K) ℝ), R.PosDef → (∀ i, R i i = 1) →
    OrderedWitness R (orderedPrecision R) (Option Bool) Set.univ

/-- The strict prediction bound allows a simultaneous experiment on signs. -/
def WeightingRepeatsOrderedSigns : Prop :=
  ∀ {K : ℕ} (R : Matrix (Fin K) (Fin K) ℝ), R.PosDef → (∀ i, R i i = 1) →
    (∀ j, (∑ i, |orderedPredictor R j i|) < 1) →
    OrderedWitness R (orderedPrecision R) Bool {1, -1}

/-- Every failed precision test gives a finite lower bound on real readings. -/
def WeightingRepeatsOrderedRealLower : Prop :=
  ∀ {K : ℕ} (R : Matrix (Fin K) (Fin K) ℝ), R.PosDef → (∀ i, R i i = 1) →
    WeightingRepeatLowerMatrix R (orderedPrecision R) (Option Bool) Set.univ

/-- Under the strict prediction bound the lower bound holds for signs. -/
def WeightingRepeatsOrderedSignLower : Prop :=
  ∀ {K : ℕ} (R : Matrix (Fin K) (Fin K) ℝ), R.PosDef → (∀ i, R i i = 1) →
    (∀ j, (∑ i, |orderedPredictor R j i|) < 1) →
    WeightingRepeatLowerMatrix R (orderedPrecision R) Bool {1, -1}

/-- The exact universal precision criterion for arbitrary real readings
under a correlation matrix ceiling. It is unchanged if only laws with
equality at the ceiling are admitted. -/
def WeightingRepeatsOrderedRealIff : Prop :=
  ∀ {K : ℕ} (R : Matrix (Fin K) (Fin K) ℝ), R.PosDef → (∀ i, R i i = 1) →
    WeightingRepeatsOrderedIff R Set.univ

/-- The same criterion holds for sign readings whenever every one-step
linear predictor has sum of absolute coefficients strictly below one. -/
def WeightingRepeatsOrderedSignIff : Prop :=
  ∀ {K : ℕ} (R : Matrix (Fin K) (Fin K) ℝ), R.PosDef → (∀ i, R i i = 1) →
    (∀ j, (∑ i, |orderedPredictor R j i|) < 1) → WeightingRepeatsOrderedIff R {1, -1}

end RepeatedMeasurements.Statistics.Estimation
