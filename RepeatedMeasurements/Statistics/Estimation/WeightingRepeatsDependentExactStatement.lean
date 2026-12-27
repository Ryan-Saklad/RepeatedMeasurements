module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsDependentStatement
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsFiniteStatement

@[expose] public section

/-! # Recovery and strict finite-dimensional bounds for dependent readings -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory Matrix
open RepeatedMeasurements.Foundations.Probability

/-- A single vector rule works for every collection of independent
sites, each obeying the stipulated moment and covariance bounds. -/
def ClusterGuarantee {Ω ι κ : Type*} [Fintype Ω] [Fintype ι] [Fintype κ]
    (X : Type*) [MeasurableSpace X] (p : Ω → ℝ) {A : Ω → Finset ι} {k : Ω → ι → ℕ}
    {K : ℕ} (hk : ∀ ω i, k ω i ≤ K) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
    (r : ℝ) (T : VectorMethod (fun ω => RepeatSlot (A ω) (k ω)) κ) (R : ℝ) : Prop :=
  ∀ P Y m, ClusterReadings (ι := ι) (X := X) (K := K) P Y m r →
    ClusterBound p P (clusterVectorLoss hk B L T Y m) R

/-- An arbitrary nonempty sample space may be used at each site.
The exact and repeated attainable bounds coincide in both classes
when the effective-count test holds at factor one. -/
def WeightingRepeatsDependentExact : Prop :=
  ∀ {Ω ι κ X : Type*} [Fintype Ω] [Fintype ι] [Fintype κ] [DecidableEq ι]
      [MeasurableSpace X] [Nonempty X]
      (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
      (k : Ω → ι → ℕ) (K : ℕ) (hk : ∀ ω i, k ω i ≤ K) (r : ℝ),
    IsProbVec p → (∀ ω, (L ω).PosSemidef) → VectorClusterProfile p A B L k r 1 →
    (∀ ω, ∀ i ∈ A ω, 0 < k ω i) → 0 ≤ r → r ≤ 1 → ∀ R : ℝ,
    ((∃ Q : VectorMethod (fun ω => ↥(A ω)) κ,
      ∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) → vectorSamplingError p A B L Q y ≤ R) ↔
     (∃ T : VectorMethod (fun ω => RepeatSlot (A ω) (k ω)) κ, (∀ ω, Continuous (T ω)) ∧
        ClusterGuarantee X p hk B L r T R)) ∧
    ((∃ W : (ω : Ω) → Matrix κ (A ω) ℝ, ∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) →
        vectorSamplingError p A B L (vectorWeighting W) y ≤ R) ↔
     (∃ V : (ω : Ω) → Matrix κ (RepeatSlot (A ω) (k ω)) ℝ,
        ClusterGuarantee X p hk B L r (vectorWeighting V) R))

/-- A bound on the aggregate omitted mass improves the comparison
by the same factor as in the independent experiment. -/
def WeightingRepeatsDependentFinite : Prop :=
  ∀ {Ω ι κ X : Type*} [Fintype Ω] [Fintype ι] [Fintype κ] [DecidableEq ι]
      [MeasurableSpace X] [Nonempty ι]
      (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
      (k : Ω → ι → ℕ) (K : ℕ) (hk : ∀ ω i, k ω i ≤ K) (r C a : ℝ),
    IsProbVec p → (∀ ω, (L ω).PosSemidef) → VectorClusterProfile p A B L k r C →
    (∀ ω, ∀ i ∈ A ω, 0 < k ω i) → 0 ≤ r → r ≤ 1 →
    1 < C → 0 < a → RepeatOmission p A B L a →
    ∀ (Q : VectorMethod (fun ω => ↥(A ω)) κ) (R : ℝ),
      (∀ y : ι → ℝ, (∀ i, |y i| = 1) → vectorSamplingError p A B L Q y ≤ R) →
      let s := 1 / (1 + (C - 1) * a / Fintype.card ι)
      let T := fun ω y => s • vectorRepeatInterpolate k Q ω y
      0 < s ∧ s < 1 ∧ ClusterGuarantee X p hk B L r T (s * C * R)

end RepeatedMeasurements.Statistics.Estimation
