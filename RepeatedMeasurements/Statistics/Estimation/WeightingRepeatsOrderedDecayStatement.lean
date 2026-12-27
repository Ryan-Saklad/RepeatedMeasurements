module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedFamiliesStatement
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsClusterIffStatement
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-! # The precision threshold for decaying-product dependence -/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation

open Finset

/-- Correlations between different times multiply along consecutive edges.
The first edge has index zero. -/
def decayingCorrelation (r : ℕ → ℝ) (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j => ∏ u ∈ Ico (min i.val j.val) (max i.val j.val), r u

/-- Both real and sign readings obey the exact criterion for variable
successive dependence. Every prefix weight is nonnegative, and the
precision formula also includes zero adjacent correlations. -/
def WeightingRepeatsOrderedDecay : Prop :=
  ∀ (r : ℕ → ℝ) (K : ℕ), (∀ i, i + 1 < K → 0 ≤ r i ∧ r i < 1) →
    let G := decayingCorrelation r K
    G.PosDef ∧ (∀ i, G i i = 1) ∧ (∀ i, (∑ j, |orderedPredictor G i j|) < 1) ∧
      (∀ k (hk : k ≤ K) j, 0 ≤ orderedWeights G hk j) ∧
      (∀ n : ℕ, n + 1 ≤ K →
        orderedPrecision G (n + 1) = 1 + ∑ j ∈ range n, (1 - r j) / (1 + r j)) ∧
      WeightingRepeatsOrderedIff G Set.univ ∧ WeightingRepeatsOrderedIff G {1, -1}

/-- At half coverage and adjacent correlation one half, four or more
readings allow exact comparison for the population mean. With the same
bound on every pair no finite number works. -/
def WeightingRepeatsOrderedHalf : Prop :=
  ∀ (k : ℕ), 0 < k →
    let a : Unit → ℝ := fun _ => 1 / 2
    let n : Unit → ℕ := fun _ => k
    let hk : ∀ t, n t ≤ k := fun _ => le_rfl
    let G := decayingCorrelation (fun _ => 1 / 2) k
    (OrderedUniversal a n hk G Set.univ (fun _ _ => True) 1 ↔ 4 ≤ k) ∧
    (OrderedUniversal a n hk G {1, -1} (fun _ _ => True) 1 ↔ 4 ≤ k) ∧
    ¬ ClusterUniversal a n hk (1 / 2) 1

end RepeatedMeasurements.Statistics.Estimation
