module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsHeterogeneousStatement

@[expose] public section

/-! # A strict bound for a fixed design -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

/-- An arbitrary rule with a risk guarantee R at all signs can be shrunk
after transfer. M is any positive upper bound on the target's mean square
throughout the cube. For C > 1 and R > 0 the bound is strictly below C R. -/
def WeightingRepeatsShrinkage : Prop :=
  ∀ {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
      (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (k : Ω → ι → ℕ) (C : ℝ),
    IsProbVec p → RepeatProfile p A b k C → (∀ ω, ∀ i ∈ A ω, 0 < k ω i) → 1 < C →
    ∀ (Q : Method fun ω => ↥(A ω)) (R M : ℝ), 0 ≤ R → 0 < M →
      (∀ y : ι → ℝ, (∀ i, |y i| = 1) → samplingError p A b Q y ≤ R) →
      (∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) →
        expectation p (fun ω => (∑ i, b ω i * y i) ^ 2) ≤ M) →
      let s := M / (M + (C - 1) * R)
      let T := fun ω y => s * repeatInterpolate k Q ω y
      (∀ ω, Continuous (T ω)) ∧
      (∀ P ∈ outcomeLawsBelow {fun _ : ι => 1},
        IntegrableOutcomeLoss (fun _ l => (l.1 : ι)) b T P ∧
        outcomeError p (fun _ l => (l.1 : ι)) b T P ≤ C * R / (1 + (C - 1) * R / M)) ∧
      (0 < R → C * R / (1 + (C - 1) * R / M) < C * R)

end RepeatedMeasurements.Statistics.Estimation
