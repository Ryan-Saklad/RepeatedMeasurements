module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsInformation
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerCluster
import Mathlib.Tactic

@[expose] public section

/-! # A single sign experiment for all requested prefix lengths -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

namespace RepeatUrn

open RepeatedMeasurements.Foundations.Choice

variable {r : ℝ} {k : ℕ}

/-- Explicit probabilities and scores for the local experiment. We
retain positivity of the likelihood ratio even at perfect correlation,
when some words have zero probability under the base law. -/
theorem explicit (r η : ℝ) (K : ℕ) (hr : 0 ≤ r) (hr' : r ≤ 1) (hη : 0 < η) (hη' : η < 1) :
    ∃ δ : ℝ, 0 < δ ∧ IsPrefixFamily r η δ K (mass r) (score r) ∧
      ∀ {k : ℕ} {x : ℝ}, k ≤ K → |x| ≤ δ → ∀ y : Fin k → Bool,
        0 < relative r x k (signs y) := by
  obtain ⟨δ, hd, hd', hh⟩ := admissible hr hη hη' K
  refine ⟨δ, hd, ?_, fun hk hx => (hh hk hx).1⟩
  exact {
    unit := hd'
    prob := fun {k x} hk hx =>
      ⟨fun y => mul_nonneg (word_nonneg hr hr' (List.ofFn y)) ((hh hk hx).1 y).le,
      normalized hr x k⟩
    mean := fun _ _ => mean hr _
    pair := fun _ _ => pair hr _
    exchangeable := fun _ _ => mass_permute hr _
    restrict := fun hk _ => restrict hr _ hk
    derivative := fun hk hx y => derivative ((hh hk hx).1 y)
    centered := fun hk hx => centered hr (hh hk hx).1
    information := fun hk hx => (hh hk hx).2
  }

end RepeatUrn

/-- The quadratic tilt matches all pair covariances exactly while its
score attains the design-effect information at the central parameter. -/
theorem weightingRepeatsCluster : WeightingRepeatsCluster := by
  intro r η K hr hr' hη hη'
  obtain ⟨δ, hd, h, _⟩ := RepeatUrn.explicit r η K hr hr' hη hη'
  exact ⟨δ, hd, _, _, h⟩

/-- Every failure of the effective-count comparison at a frequency
profile has a finite counterexample with a common exchangeable sequence
law across the sites and the stipulated pairwise covariance. -/
theorem weightingRepeatLowerCluster : WeightingRepeatLowerCluster :=
  weightingRepeatLowerCluster_of_prefix weightingRepeatsCluster

end

end RepeatedMeasurements.Statistics.Estimation
