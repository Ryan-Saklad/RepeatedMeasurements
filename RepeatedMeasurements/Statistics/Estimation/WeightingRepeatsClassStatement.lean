module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsHeterogeneousStatement

@[expose] public section

/-! # Linear rules and binary observations with site-dependent counts -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

/-- The attainable bounds for linear rules coincide at factor one.
The exact side tests only signs. The repeated side tests all laws of
second moment at most one. -/
def WeightingRepeatsLinearSigns : Prop :=
  ∀ {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
      (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (k : Ω → ι → ℕ),
    IsProbVec p → RepeatProfile p A b k 1 → (∀ ω, ∀ i ∈ A ω, 0 < k ω i) →
    ∀ E : ℝ,
      (∃ w : (ω : Ω) → A ω → ℝ,
        ∀ y : ι → ℝ, (∀ i, |y i| = 1) → samplingError p A b (weighting w) y ≤ E) ↔
      (∃ v : (ω : Ω) → RepeatSlot (A ω) (k ω) → ℝ,
        ∀ P ∈ outcomeLawsBelow {fun _ : ι => 1},
          IntegrableOutcomeLoss (fun _ l => (l.1 : ι)) b (weighting v) P ∧
          outcomeError p (fun _ l => (l.1 : ι)) b (weighting v) P ≤ E)

/-- At factor one it is enough to test all independent sign laws.
No regularity assumption is put on a method in either experiment. -/
def WeightingRepeatsBinaryExact : Prop :=
  ∀ {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
      (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (k : Ω → ι → ℕ),
    IsProbVec p → RepeatProfile p A b k 1 → (∀ ω, ∀ i ∈ A ω, 0 < k ω i) →
    ∀ E : ℝ,
      (∃ Q : Method fun ω => ↥(A ω),
        ∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) → samplingError p A b Q y ≤ E) ↔
      (∃ T : Method fun ω => RepeatSlot (A ω) (k ω),
        ∀ P : ι → Measure ℝ, (∀ i, IsProbabilityMeasure (P i) ∧ P i {1, -1} = 1) →
          outcomeError p (fun _ l => (l.1 : ι)) b T P ≤ E)

end RepeatedMeasurements.Statistics.Estimation
