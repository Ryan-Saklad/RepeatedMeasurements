module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedStatement
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsScoreStatement

@[expose] public section

/-! # Repeated readings under a matrix covariance constraint

The matrix R bounds the covariance in units of the available marginal
variance. We allow either the positive semidefinite order or, when the
prefix weights are nonnegative, an entrywise upper bound.
-/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Matrix
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

/-- Realized covariance within a site. -/
def readingCovariance {X : Type*} [MeasurableSpace X] {K : ℕ}
    (P : Measure X) (Y : Fin K → X → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun j l => cov[Y j, Y l; P]

/-- The site summary is the common-mean generalized least squares estimate.
The default for out-of-range counts is immaterial. -/
def orderedScore {K : ℕ} (R : Matrix (Fin K) (Fin K) ℝ) : PrefixScore :=
  fun k y => if hk : k ≤ K then (orderedWeights R hk ⬝ᵥ y) / orderedPrecision R k else 0

end

/-- Each of the two covariance comparisons suffices on its own.
No entrywise hypothesis on R is needed in the first case. -/
def OrderedCap {K : ℕ} (R : Matrix (Fin K) (Fin K) ℝ) (x : ℝ)
    (M : Matrix (Fin K) (Fin K) ℝ) : Prop :=
  ((1 - x ^ 2) • R - M).PosSemidef ∨
    ((∀ (k : ℕ) (hk : k ≤ K) i, 0 ≤ orderedWeights R hk i) ∧
     ∀ j l, M j l ≤ (1 - x ^ 2) * R j l)

/-- The entire measurement sequence has a fixed law for each site.
The readings may be unbounded or have singular covariance. -/
structure OrderedReadings {ι X : Type*} [MeasurableSpace X] {K : ℕ}
    (P : ι → Measure X) (Y : ι → Fin K → X → ℝ) (m : ι → ℝ)
    (R : Matrix (Fin K) (Fin K) ℝ) : Prop where
  prob : ∀ i, IsProbabilityMeasure (P i)
  unit : ∀ i, |m i| ≤ 1
  square : ∀ i j, MemLp (Y i j) 2 (P i)
  mean : ∀ i j, (∫ z, Y i j z ∂P i) = m i
  ceiling : ∀ i, OrderedCap R (m i) (readingCovariance (P i) (Y i))

/-- Transfer an exact guarantee using the ordered precision of each selected prefix. -/
def WeightingRepeatsOrdered : Prop :=
  ∀ {Ω ι X : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
      (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (k : Ω → ι → ℕ)
      (K : ℕ) (hk : ∀ ω i, k ω i ≤ K) (G : Matrix (Fin K) (Fin K) ℝ) (C : ℝ),
    IsProbVec p → PrecisionProfile p A b k (orderedPrecision G) C → (∀ ω, ∀ i ∈ A ω, 0 < k ω i) →
    G.PosDef → (∀ i, G i i = 1) → 1 ≤ C →
    ∀ (Q : Method fun ω => ↥(A ω)) (R : ℝ),
      (∀ y : ι → ℝ, (∀ i, |y i| = 1) → samplingError p A b Q y ≤ R) →
      ∀ P Y m, OrderedReadings (ι := ι) (X := X) (K := K) P Y m G →
      ClusterBound p P (clusterLoss hk b (scoreInterpolate (orderedScore G) k Q) Y m) (C * R)

/-- The same comparison holds for arbitrary semidefinite losses. -/
def WeightingRepeatsOrderedVector : Prop :=
  ∀ {Ω ι κ X : Type*} [Fintype Ω] [Fintype ι] [Fintype κ] [DecidableEq ι] [MeasurableSpace X]
      (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
      (k : Ω → ι → ℕ) (K : ℕ) (hk : ∀ ω i, k ω i ≤ K) (G : Matrix (Fin K) (Fin K) ℝ) (C : ℝ),
    IsProbVec p → (∀ ω, (L ω).PosSemidef) → VectorPrecisionProfile p A B L k (orderedPrecision G) C →
    (∀ ω, ∀ i ∈ A ω, 0 < k ω i) → G.PosDef → (∀ i, G i i = 1) → 1 ≤ C →
    ∀ (Q : VectorMethod (fun ω => ↥(A ω)) κ) (R : ℝ),
      (∀ y : ι → ℝ, (∀ i, |y i| = 1) → vectorSamplingError p A B L Q y ≤ R) →
      ∀ P Y m, OrderedReadings (ι := ι) (X := X) (K := K) P Y m G →
      ClusterBound p P (clusterVectorLoss hk B L (vectorScoreInterpolate (orderedScore G) k Q) Y m) (C * R)

/-- The fixed-design improvement also holds under the covariance cap. -/
def WeightingRepeatsOrderedVectorShrinkage : Prop :=
  ∀ {Ω ι κ X : Type*} [Fintype Ω] [Fintype ι] [Fintype κ] [DecidableEq ι] [MeasurableSpace X]
      (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
      (k : Ω → ι → ℕ) (K : ℕ) (hk : ∀ ω i, k ω i ≤ K) (G : Matrix (Fin K) (Fin K) ℝ) (C : ℝ),
    IsProbVec p → (∀ ω, (L ω).PosSemidef) → VectorPrecisionProfile p A B L k (orderedPrecision G) C →
    (∀ ω, ∀ i ∈ A ω, 0 < k ω i) → G.PosDef → (∀ i, G i i = 1) → 1 < C →
    ∀ (Q : VectorMethod (fun ω => ↥(A ω)) κ) (R M : ℝ), 0 ≤ R → 0 < M →
      (∀ y : ι → ℝ, (∀ i, |y i| = 1) → vectorSamplingError p A B L Q y ≤ R) →
      (∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) →
        expectation p (fun ω => (B ω *ᵥ y) ⬝ᵥ L ω *ᵥ (B ω *ᵥ y)) ≤ M) →
      let s := M / (M + (C - 1) * R)
      let T := fun ω y => s • vectorScoreInterpolate (orderedScore G) k Q ω y
      ∀ P Y m, OrderedReadings (ι := ι) (X := X) (K := K) P Y m G →
      ClusterBound p P (clusterVectorLoss hk B L T Y m) (C * R / (1 + (C - 1) * R / M))

end RepeatedMeasurements.Statistics.Estimation
