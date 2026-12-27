module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsDependentStatement

@[expose] public section

/-! # Transfer through arbitrary unbiased site summaries

A site can supply any real-valued summary of its observed prefix.
It suffices that this summary has the desired mean and a known variance
bound. The raw observations within a site need not be independent.
-/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory Matrix
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

/-- A real-valued summary of each possible prefix. -/
abbrev PrefixScore := (k : ℕ) → (Fin k → ℝ) → ℝ

/-- Interpolate the restriction to signs at a vector of site summaries. -/
def scoreInterpolate {Ω ι : Type*} [DecidableEq ι] {A : Ω → Finset ι}
    (g : PrefixScore) (k : Ω → ι → ℕ) (Q : Method fun ω => ↥(A ω)) :
    Method fun ω => RepeatSlot (A ω) (k ω) :=
  fun ω y => signInterpolate (Q ω) fun j => g (k ω j) fun r => y ⟨j, r⟩

/-- Use the same summaries for each output. -/
def vectorScoreInterpolate {Ω ι κ : Type*} [DecidableEq ι] {A : Ω → Finset ι}
    (g : PrefixScore) (k : Ω → ι → ℕ) (Q : VectorMethod (fun ω => ↥(A ω)) κ) :
    VectorMethod (fun ω => RepeatSlot (A ω) (k ω)) κ :=
  fun ω y j => scoreInterpolate (A := A) g k (fun w x => Q w x j) ω y

/-- The precision test for a scalar target. -/
def PrecisionProfile {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (k : Ω → ι → ℕ) (ν : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ i, (∀ ω, 0 < p ω → i ∈ A ω → b ω i ≠ 0 → 1 < C * ν (k ω i)) ∧
    expectation p (fun ω =>
      if i ∈ A ω then b ω i ^ 2 / (C * ν (k ω i) - 1) else 0) ≤
    expectation p (fun ω => if i ∈ A ω then 0 else b ω i ^ 2)

/-- The precision test under a positive semidefinite quadratic loss. -/
def VectorPrecisionProfile {Ω ι κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq ι]
    (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
    (k : Ω → ι → ℕ) (ν : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ i, let w := fun ω => repeatColumnMass (B ω) (L ω) i
       (∀ ω, 0 < p ω → i ∈ A ω → w ω ≠ 0 → 1 < C * ν (k ω i)) ∧
       expectation p (fun ω => if i ∈ A ω then w ω / (C * ν (k ω i) - 1) else 0) ≤
       expectation p (fun ω => if i ∈ A ω then 0 else w ω)

end

/-- Only summaries at positive counts are constrained. -/
structure ScoredReadings {ι X : Type*} [MeasurableSpace X] {K : ℕ}
    (P : ι → Measure X) (Y : ι → Fin K → X → ℝ) (m : ι → ℝ)
    (g : PrefixScore) (ν : ℕ → ℝ) : Prop where
  prob : ∀ i, IsProbabilityMeasure (P i)
  unit : ∀ i, |m i| ≤ 1
  one : ∀ {k}, 0 < k → k ≤ K → 1 ≤ ν k
  summary : ∀ i {k} (hk : k ≤ K), 0 < k →
    let Z := fun z => g k (fun t => Y i (Fin.castLE hk t) z) - m i
    MemLp Z 2 (P i) ∧ (∫ z, Z z ∂P i) = 0 ∧
      (∫ z, Z z ^ 2 ∂P i) ≤ (1 - m i ^ 2) / ν k

end RepeatedMeasurements.Statistics.Estimation
