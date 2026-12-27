module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsVectorStatement

@[expose] public section

/-! # A risk factor depending on dimension and omitted target mass -/

namespace RepeatedMeasurements.Statistics.Estimation

open Matrix MeasureTheory
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

/-- Any lower bound on the fraction of squared target mass missed by
the design suffices. The common count profile is a special case. -/
def RepeatOmission {Ω ι κ : Type*} [Fintype Ω] [Fintype ι] [Fintype κ] [DecidableEq ι]
    (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
    (a : ℝ) : Prop :=
  a * expectation p (fun ω => ∑ i, repeatColumnMass (B ω) (L ω) i) ≤
    expectation p (fun ω => ∑ i, if i ∈ A ω then 0 else repeatColumnMass (B ω) (L ω) i)

/-- A positive omitted fraction a gives a universal improvement on
every fixed dimension N. The scale depends only on C, a and N. -/
def WeightingRepeatsFinite : Prop :=
  ∀ {Ω ι κ : Type*} [Fintype Ω] [Fintype ι] [Fintype κ] [DecidableEq ι] [Nonempty ι]
      (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
      (k : Ω → ι → ℕ) (C a : ℝ),
    IsProbVec p → (∀ ω, (L ω).PosSemidef) → VectorRepeatProfile p A B L k C →
    (∀ ω, ∀ i ∈ A ω, 0 < k ω i) → 1 < C → 0 < a → RepeatOmission p A B L a →
    ∀ (Q : VectorMethod (fun ω => ↥(A ω)) κ) (R : ℝ),
      (∀ y : ι → ℝ, (∀ i, |y i| = 1) → vectorSamplingError p A B L Q y ≤ R) →
      let s := 1 / (1 + (C - 1) * a / Fintype.card ι)
      let T := fun ω y => s • vectorRepeatInterpolate k Q ω y
      0 < s ∧ s < 1 ∧ (∀ ω, Continuous (T ω)) ∧
      ∀ P ∈ outcomeLawsBelow {fun _ : ι => 1},
        IntegrableVectorOutcomeLoss (fun _ l => (l.1 : ι)) B L T P ∧
        vectorOutcomeError p (fun _ l => (l.1 : ι)) B L T P ≤ s * C * R

end RepeatedMeasurements.Statistics.Estimation
