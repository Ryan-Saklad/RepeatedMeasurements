module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsStatement

@[expose] public section

/-! # Inclusion frequencies and recovery of exact-observation guarantees -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

/-- The excess variance charge b²/(Ck−1) on selected sites is paid by the
squared coefficients on unobserved sites. At Ck=1 the charge would be infinite
for a nonzero coefficient. The first inequality excludes exactly that case
on positive-probability draws. The separate positivity hypothesis on counts
is imposed by the estimator. -/
def RepeatProfile {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (k : Ω → ι → ℕ) (C : ℝ) : Prop :=
  ∀ i, (∀ ω, 0 < p ω → i ∈ A ω → b ω i ≠ 0 → 1 < C * k ω i) ∧
    expectation p (fun ω => if i ∈ A ω then b ω i ^ 2 / (C * k ω i - 1) else 0) ≤
    expectation p (fun ω => if i ∈ A ω then 0 else b ω i ^ 2)

/-- Risk comparison for any measurable method on independent bounded
readings, taking the same number of copies at every selected site of a
draw. The count can be different for different draws. -/
def WeightingRepeatsProfileBounded : Prop :=
  ∀ {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
      (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (k : Ω → ℕ) (C : ℝ),
    IsProbVec p → RepeatProfile p A b (fun ω _ => k ω) C → (∀ ω, 0 < k ω) → 1 ≤ C →
    ∀ (Q : Method fun ω => ↥(A ω)) (B : ι → ℝ) (E : ℝ), (∀ ω, Measurable (Q ω)) →
      (∀ y : ι → ℝ, (∀ i, |y i| ≤ B i) → samplingError p A b Q y ≤ E) →
      ∀ P : ι → Measure ℝ, (∀ i, IsProbabilityMeasure (P i) ∧ ∀ᵐ t ∂P i, |t| ≤ B i) →
        outcomeError p (fun _ l => (l.1 : ι)) b (repeatMean k Q) P ≤ C * E

/-- At factor one the sets of attainable risk bounds coincide for measurable
methods, for the exact population and for bounded independent readings. -/
def WeightingRepeatsExact : Prop :=
  ∀ {Ω ι : Type*} [Fintype Ω] [Fintype ι] (p : Ω → ℝ) (A : Ω → Finset ι)
      (b : Ω → ι → ℝ) (k : Ω → ℕ), IsProbVec p → RepeatPlan p A b k 1 →
    ∀ (B : ι → ℝ) (E : ℝ),
      (∃ Q : Method fun ω => ↥(A ω), (∀ ω, Measurable (Q ω)) ∧
        ∀ y : ι → ℝ, (∀ i, |y i| ≤ B i) → samplingError p A b Q y ≤ E) ↔
      (∃ T : Method fun ω => ↥(A ω) × Fin (k ω), (∀ ω, Measurable (T ω)) ∧
        ∀ P : ι → Measure ℝ, (∀ i, IsProbabilityMeasure (P i) ∧ ∀ᵐ t ∂P i, |t| ≤ B i) →
          outcomeError p (fun _ l => (l.1 : ι)) b T P ≤ E)

/-- The same exact recovery holds within the class of linear rules. -/
def WeightingRepeatsLinearExact : Prop :=
  ∀ {Ω ι : Type*} [Fintype Ω] [Fintype ι] (p : Ω → ℝ) (A : Ω → Finset ι)
      (b : Ω → ι → ℝ) (k : Ω → ℕ), IsProbVec p → RepeatPlan p A b k 1 →
    ∀ (B : ι → ℝ) (E : ℝ),
      (∃ w : (ω : Ω) → A ω → ℝ,
        ∀ y : ι → ℝ, (∀ i, |y i| ≤ B i) → samplingError p A b (weighting w) y ≤ E) ↔
      (∃ v : (ω : Ω) → A ω × Fin (k ω) → ℝ,
        ∀ P : ι → Measure ℝ, (∀ i, IsProbabilityMeasure (P i) ∧ ∀ᵐ t ∂P i, |t| ≤ B i) →
          outcomeError p (fun _ l => (l.1 : ι)) b (weighting v) P ≤ E)

end RepeatedMeasurements.Statistics.Estimation
