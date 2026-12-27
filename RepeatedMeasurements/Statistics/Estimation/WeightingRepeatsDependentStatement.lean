module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsClusterStatement
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsVectorStatement
public import Mathlib.Probability.Moments.Variance

@[expose] public section

/-! # Repeated measurements with dependence within each site

The sequence at a site is specified before the draw. A count of k reveals
its first k values. The entire sequences are independent across sites.
No exchangeability or equality of the one-dimensional laws is required.
-/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Matrix
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

/-- The cap is on covariance in units of the *available*
variance. This can exceed the correlation times the realized standard
deviations when a reading has second moment below one. -/
structure ClusterReadings {ι X : Type*} [MeasurableSpace X] {K : ℕ}
    (P : ι → Measure X) (Y : ι → Fin K → X → ℝ) (m : ι → ℝ) (r : ℝ) : Prop where
  prob : ∀ i, IsProbabilityMeasure (P i)
  unit : ∀ i, |m i| ≤ 1
  square : ∀ i j, MemLp (Y i j) 2 (P i)
  mean : ∀ i j, (∫ z, Y i j z ∂P i) = m i
  moment : ∀ i j, (∫ z, Y i j z ^ 2 ∂P i) ≤ 1
  pair : ∀ i j l, j ≠ l → cov[Y i j, Y i l; P i] ≤ r * (1 - m i ^ 2)

noncomputable section

/-- The repeated observation vector for one draw. -/
def clusterSample {ι X : Type*} {K : ℕ} {A : Finset ι} {k : ι → ℕ}
    (hk : ∀ i, k i ≤ K) (Y : ι → Fin K → X → ℝ) (z : ι → X) :
    RepeatSlot A k → ℝ :=
  fun l => Y l.1 (Fin.castLE (hk l.1) l.2) (z l.1)

/-- Scalar loss when the sites have whole sequences of readings. -/
def clusterLoss {Ω ι X : Type*} [Fintype ι] {K : ℕ} {A : Ω → Finset ι} {k : Ω → ι → ℕ}
    (hk : ∀ ω i, k ω i ≤ K) (b : Ω → ι → ℝ)
    (T : Method fun ω => RepeatSlot (A ω) (k ω))
    (Y : ι → Fin K → X → ℝ) (m : ι → ℝ) (ω : Ω) (z : ι → X) : ℝ :=
  (T ω (clusterSample (hk ω) Y z) - ∑ i, b ω i * m i) ^ 2

/-- The corresponding vector loss for a matrix of target coefficients. -/
def clusterVectorLoss {Ω ι κ X : Type*} [Fintype ι] [Fintype κ]
    {K : ℕ} {A : Ω → Finset ι} {k : Ω → ι → ℕ}
    (hk : ∀ ω i, k ω i ≤ K) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
    (T : VectorMethod (fun ω => RepeatSlot (A ω) (k ω)) κ)
    (Y : ι → Fin K → X → ℝ) (m : ι → ℝ) (ω : Ω) (z : ι → X) : ℝ :=
  let e := T ω (clusterSample (hk ω) Y z) - B ω *ᵥ m
  e ⬝ᵥ L ω *ᵥ e

end

/-- The independent objects here are the sequences across sites. -/
def ClusterBound {Ω ι X : Type*} [Fintype Ω] [Fintype ι] [MeasurableSpace X]
    (p : Ω → ℝ) (P : ι → Measure X) (F : Ω → (ι → X) → ℝ) (R : ℝ) : Prop :=
  (∀ ω, Integrable (F ω) (Measure.pi P)) ∧ expectation p (fun ω => ∫ z, F ω z ∂Measure.pi P) ≤ R

/-- The count condition is weighted by the diagonal of the induced
quadratic form on the inputs. No inverse of the loss matrix is needed. -/
def VectorClusterProfile {Ω ι κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq ι]
    (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
    (k : Ω → ι → ℕ) (r C : ℝ) : Prop :=
  ∀ i, let w := fun ω => repeatColumnMass (B ω) (L ω) i
       (∀ ω, 0 < p ω → i ∈ A ω → w ω ≠ 0 → 1 < C * effectiveCount r (k ω i)) ∧
       expectation p (fun ω => if i ∈ A ω then w ω / (C * effectiveCount r (k ω i) - 1) else 0) ≤
       expectation p (fun ω => if i ∈ A ω then 0 else w ω)

/-- Correlation-adjusted transfer, valid also for nonexchangeable
readings and for unbounded outcomes with second moments at most one. -/
def WeightingRepeatsDependent : Prop :=
  ∀ {Ω ι X : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
      (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (k : Ω → ι → ℕ)
      (K : ℕ) (hk : ∀ ω i, k ω i ≤ K) (r C : ℝ),
    IsProbVec p → ClusterProfile p A b k r C → (∀ ω, ∀ i ∈ A ω, 0 < k ω i) →
    0 ≤ r → r ≤ 1 → 1 ≤ C →
    ∀ (Q : Method fun ω => ↥(A ω)) (R : ℝ),
      (∀ y : ι → ℝ, (∀ i, |y i| = 1) → samplingError p A b Q y ≤ R) →
      ∀ P Y m, ClusterReadings (ι := ι) (X := X) (K := K) P Y m r →
      ClusterBound p P (clusterLoss hk b (repeatInterpolate k Q) Y m) (C * R)

/-- The same comparison holds for arbitrary semidefinite losses. -/
def WeightingRepeatsDependentVector : Prop :=
  ∀ {Ω ι κ X : Type*} [Fintype Ω] [Fintype ι] [Fintype κ] [DecidableEq ι] [MeasurableSpace X]
      (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
      (k : Ω → ι → ℕ) (K : ℕ) (hk : ∀ ω i, k ω i ≤ K) (r C : ℝ),
    IsProbVec p → (∀ ω, (L ω).PosSemidef) → VectorClusterProfile p A B L k r C →
    (∀ ω, ∀ i ∈ A ω, 0 < k ω i) → 0 ≤ r → r ≤ 1 → 1 ≤ C →
    ∀ (Q : VectorMethod (fun ω => ↥(A ω)) κ) (R : ℝ),
      (∀ y : ι → ℝ, (∀ i, |y i| = 1) → vectorSamplingError p A B L Q y ≤ R) →
      ∀ P Y m, ClusterReadings (ι := ι) (X := X) (K := K) P Y m r →
      ClusterBound p P (clusterVectorLoss hk B L (vectorRepeatInterpolate k Q) Y m) (C * R)

/-- The fixed-design improvement also holds under the covariance cap. -/
def WeightingRepeatsDependentVectorShrinkage : Prop :=
  ∀ {Ω ι κ X : Type*} [Fintype Ω] [Fintype ι] [Fintype κ] [DecidableEq ι] [MeasurableSpace X]
      (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
      (k : Ω → ι → ℕ) (K : ℕ) (hk : ∀ ω i, k ω i ≤ K) (r C : ℝ),
    IsProbVec p → (∀ ω, (L ω).PosSemidef) → VectorClusterProfile p A B L k r C →
    (∀ ω, ∀ i ∈ A ω, 0 < k ω i) → 0 ≤ r → r ≤ 1 → 1 < C →
    ∀ (Q : VectorMethod (fun ω => ↥(A ω)) κ) (R M : ℝ), 0 ≤ R → 0 < M →
      (∀ y : ι → ℝ, (∀ i, |y i| = 1) → vectorSamplingError p A B L Q y ≤ R) →
      (∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) →
        expectation p (fun ω => (B ω *ᵥ y) ⬝ᵥ L ω *ᵥ (B ω *ᵥ y)) ≤ M) →
      let s := M / (M + (C - 1) * R)
      let T := fun ω y => s • vectorRepeatInterpolate k Q ω y
      ∀ P Y m, ClusterReadings (ι := ι) (X := X) (K := K) P Y m r →
      ClusterBound p P (clusterVectorLoss hk B L T Y m) (C * R / (1 + (C - 1) * R / M))

end RepeatedMeasurements.Statistics.Estimation
