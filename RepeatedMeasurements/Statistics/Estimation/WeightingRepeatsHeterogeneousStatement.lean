module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsProfileStatement
public import RepeatedMeasurements.Statistics.Estimation.WeightingBlocksStatement
public import RepeatedMeasurements.Foundations.Probability.Product
public import RepeatedMeasurements.Foundations.Probability.Bernoulli
public import RepeatedMeasurements.Foundations.Choice.BitSign

@[expose] public section

/-! # Site-dependent repeat counts and independent second-moment bounds

Interpolate the exact method from its values at sign populations. Feed the
interpolation the vector of empirical means. Independent outcomes of second
moment at most one suffice, even if their individual values are unbounded.
-/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability
open RepeatedMeasurements.Foundations.Choice (boolSign)

noncomputable section

/-- Multilinear interpolation on the sign cube, continued polynomially
outside the cube. The weights sum to one even when some are negative. -/
def signInterpolate {I : Type*} [Fintype I] [DecidableEq I]
    (q : (I → ℝ) → ℝ) (x : I → ℝ) : ℝ :=
  expectation (tensor fun i => bernoulliVec ((1 + x i) / 2))
    fun σ => q fun i => boolSign (σ i)

/-- The slots consist of the selected sites, each with its own positive
number of observations. -/
abbrev RepeatSlot {ι : Type*} (A : Finset ι) (k : ι → ℕ) :=
  (j : ↥A) × Fin (k j)

/-- Apply the interpolation of the sign rule to the vector of site means. -/
def repeatInterpolate {Ω ι : Type*} [DecidableEq ι] {A : Ω → Finset ι}
    (k : Ω → ι → ℕ) (Q : Method fun ω => ↥(A ω)) :
    Method fun ω => RepeatSlot (A ω) (k ω) :=
  fun ω y => signInterpolate (Q ω) fun j =>
    expectation (uniformVec (Fin (k ω j))) fun r => y ⟨j, r⟩

end

/-- **Heterogeneous transfer.** Every exact guarantee on signs yields the
same guarantee times C on independent outcomes of second moment at most one.
The same explicitly given polynomial method works for all allowed laws.
Its continuity and the integrability of every loss are part of the claim. -/
def WeightingRepeatsHeterogeneous : Prop :=
  ∀ {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
      (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (k : Ω → ι → ℕ) (C : ℝ),
    IsProbVec p → RepeatProfile p A b k C → (∀ ω, ∀ i ∈ A ω, 0 < k ω i) → 1 ≤ C →
    ∀ (Q : Method fun ω => ↥(A ω)) (E : ℝ),
      (∀ y : ι → ℝ, (∀ i, |y i| = 1) → samplingError p A b Q y ≤ E) →
      (∀ ω, Continuous (repeatInterpolate k Q ω)) ∧
      ∀ P ∈ outcomeLawsBelow {fun _ : ι => 1},
        IntegrableOutcomeLoss (fun _ l => (l.1 : ι)) b (repeatInterpolate k Q) P ∧
        outcomeError p (fun _ l => (l.1 : ι)) b (repeatInterpolate k Q) P ≤ C * E

/-- **Recovery at factor one.** Under the sitewise frequency criterion
at C = 1, attainable exact risk bounds on the cube and attainable bounds
for independent outcomes with second moments at most one coincide.
The repeated method can be taken continuous. -/
def WeightingRepeatsHeterogeneousExact : Prop :=
  ∀ {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
      (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (k : Ω → ι → ℕ),
    IsProbVec p → RepeatProfile p A b k 1 → (∀ ω, ∀ i ∈ A ω, 0 < k ω i) →
    ∀ E : ℝ,
      (∃ Q : Method fun ω => ↥(A ω),
        ∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) → samplingError p A b Q y ≤ E) ↔
      (∃ T : Method fun ω => RepeatSlot (A ω) (k ω), (∀ ω, Continuous (T ω)) ∧
        ∀ P ∈ outcomeLawsBelow {fun _ : ι => 1},
          IntegrableOutcomeLoss (fun _ l => (l.1 : ι)) b T P ∧
          outcomeError p (fun _ l => (l.1 : ι)) b T P ≤ E)

end RepeatedMeasurements.Statistics.Estimation
