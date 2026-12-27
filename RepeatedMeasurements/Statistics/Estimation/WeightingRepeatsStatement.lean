module

public import RepeatedMeasurements.Statistics.Estimation.WeightingStatement
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

@[expose] public section

/-! # Recovering exact-observation risk from independent repeats

On a draw ω we see k(ω) independent records, each consisting of one
reading at every selected site. The same exact method is used separately
on each record. Its outputs are averaged. A target-weighted inclusion
condition gives a multiplicative comparison with the error of the exact
method on a random full population. All target vectors may depend on ω.
-/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

/-- One independent copy of the method per record, averaged after application. -/
def repeatMean {A : Ω → Finset ι} (k : Ω → ℕ) (Q : Method fun ω => ↥(A ω)) :
    Method fun ω => ↥(A ω) × Fin (k ω) :=
  fun ω y => expectation (uniformVec (Fin (k ω))) fun s => Q ω (fun j => y (j, s))

/-- At each site, the selected draws account for at most ρ times its total
squared target coefficient. This still makes sense for an irrelevant site. -/
def RepeatCoverage [DecidableEq ι] (p : Ω → ℝ) (A : Ω → Finset ι)
    (b : Ω → ι → ℝ) (ρ : ℝ) : Prop :=
  ∀ i, expectation p (fun ω => if i ∈ A ω then b ω i ^ 2 else 0) ≤
    ρ * expectation p (fun ω => b ω i ^ 2)

/-- A condition for different numbers of repeats across draws. The auxiliary
coefficient d(ω) sets the share of the method variance used to absorb a
covariance term. On observed sites the target coefficients factor as d times
u. The last inequality is a separate variance budget at each site. Allowing
d to vanish covers one reading at a draw with no observed target. -/
def RepeatPlan (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ)
    (k : Ω → ℕ) (C : ℝ) : Prop :=
  1 ≤ C ∧ (∀ ω, 0 < k ω) ∧
    ∃ (d : Ω → ℝ) (u : Ω → ι → ℝ),
      (∀ ω, 0 ≤ d ω ∧ 1 / (k ω : ℝ) ≤ C * (1 - d ω)) ∧
      (∀ ω, 0 < p ω → ∀ i ∈ A ω, b ω i = d ω * u ω i) ∧
      ∀ i, expectation p (fun ω => d ω * u ω i ^ 2) ≤
        expectation p (fun ω => b ω i ^ 2)

end

/-- **The full-record comparison.** Compare the repeated risk for the means
of independent outcomes with the expected exact risk on a complete random
record. Only square integrability is needed, with no support constraint. -/
def WeightingRepeatsTransfer : Prop :=
  ∀ {Ω ι : Type*} [Fintype Ω] [Fintype ι] (p : Ω → ℝ) (A : Ω → Finset ι)
      (b : Ω → ι → ℝ) (k : Ω → ℕ) (C : ℝ), IsProbVec p → RepeatPlan p A b k C →
    ∀ (Q : Method fun ω => ↥(A ω)) (P : ι → Measure ℝ),
      (∀ i, IsProbabilityMeasure (P i) ∧ Integrable (fun t => t ^ 2) (P i)) →
      (∀ ω, 0 < p ω → Measurable (Q ω) ∧
        MemLp (fun y : ι → ℝ => Q ω (fun j => y j)) 2 (Measure.pi P)) →
      outcomeError p (fun _ l => (l.1 : ι)) b (repeatMean k Q) P ≤
        C * ∫ y, samplingError p A b Q y ∂Measure.pi P

/-- **Bounded independent readings.** Any exact pointwise risk guarantee
transfers to the averaged method with factor C. The bound B may vary by site.
The method need only be measurable. -/
def WeightingRepeatsBounded : Prop :=
  ∀ {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
      (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (ρ : ℝ) (k : ℕ) (C : ℝ),
    IsProbVec p → RepeatCoverage p A b ρ → 0 ≤ ρ → 0 < k → 1 ≤ C →
    1 ≤ C * k * (1 - ρ) →
    ∀ (Q : Method fun ω => ↥(A ω)) (B : ι → ℝ) (E : ℝ), (∀ ω, Measurable (Q ω)) →
      (∀ y : ι → ℝ, (∀ i, |y i| ≤ B i) → samplingError p A b Q y ≤ E) →
      ∀ P : ι → Measure ℝ, (∀ i, IsProbabilityMeasure (P i) ∧ ∀ᵐ t ∂P i, |t| ≤ B i) →
        outcomeError p (fun _ l => (l.1 : ι)) b (repeatMean (fun _ => k) Q) P ≤ C * E

/-- **Binary readings.** No regularity of Q is needed. Its exact bound need
only hold at the sign populations, even when a mean is strictly between them. -/
def WeightingRepeatsSigns : Prop :=
  ∀ {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
      (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (ρ : ℝ) (k : ℕ) (C : ℝ),
    IsProbVec p → RepeatCoverage p A b ρ → 0 ≤ ρ → 0 < k → 1 ≤ C →
    1 ≤ C * k * (1 - ρ) →
    ∀ (Q : Method fun ω => ↥(A ω)) (E : ℝ),
      (∀ y : ι → ℝ, (∀ i, |y i| = 1) → samplingError p A b Q y ≤ E) →
      ∀ P : ι → Measure ℝ, (∀ i, IsProbabilityMeasure (P i) ∧ P i {1, -1} = 1) →
        outcomeError p (fun _ l => (l.1 : ι)) b (repeatMean (fun _ => k) Q) P ≤ C * E

end RepeatedMeasurements.Statistics.Estimation
