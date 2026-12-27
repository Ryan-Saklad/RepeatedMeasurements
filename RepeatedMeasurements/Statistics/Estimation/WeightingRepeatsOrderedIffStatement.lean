module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedCapStatement
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerMatrixStatement

@[expose] public section

/-! # A necessary and sufficient universal count criterion

Holding fixed the probability of receiving each count at every site,
test every finite design of the population mean with these frequencies.
The estimator is fixed before the independent sequence laws are chosen.
-/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

/-- An arbitrary extra requirement on the mean and realized covariance
can be imposed. For example, require equality with the ceiling or restrict
to its positive semidefinite order. The law at each site also has to use
readings in the specified range D. -/
def OrderedUniversal {τ : Type} [DecidableEq τ] (a : τ → ℝ) (k : τ → ℕ)
    {K : ℕ} (hk : ∀ t, k t ≤ K) (G : Matrix (Fin K) (Fin K) ℝ) (D : Set ℝ)
    (permit : ℝ → Matrix (Fin K) (Fin K) ℝ → Prop) (C : ℝ) : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (N : ℕ), 0 < N →
    ∀ (p : Ω → ℝ) (A : Ω → Finset (Fin N)) (label : Ω → τ), IsProbVec p →
      (∀ (i : Fin N) (t : τ),
        expectation p (fun ω => if label ω = t ∧ i ∈ A ω then 1 else 0) = a t) →
      ∀ (Q : Method fun ω => ↥(A ω)) (R : ℝ),
        (∀ y : Fin N → ℝ, (∀ i, |y i| = 1) →
          samplingError p A (fun _ => uniformVec (Fin N)) Q y ≤ R) →
        ∃ T : Method (fun ω => RepeatSlot (A ω) (fun _ => k (label ω))),
          ∀ (X : Type) [MeasurableSpace X] P Y m,
            OrderedReadings (ι := Fin N) (X := X) (K := K) P Y m G →
            (∀ i j, ∀ᵐ z ∂P i, Y i j z ∈ D) →
            (∀ i, permit (m i) (readingCovariance (P i) (Y i))) →
            ClusterBound p P (clusterLoss (k := fun ω _ => k (label ω))
              (fun ω _ => hk (label ω)) (fun _ => uniformVec (Fin N)) T Y m) (C * R)

/-- The exact criterion for a fixed covariance matrix and observation
range. Requiring equality in the covariance bound leaves the answer
unchanged whenever this criterion holds. -/
def WeightingRepeatsOrderedIff {K : ℕ} (G : Matrix (Fin K) (Fin K) ℝ)
    (D : Set ℝ) : Prop :=
  ∀ {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    (a : τ → ℝ) (k : τ → ℕ) (C : ℝ),
    (∀ t, 0 ≤ a t) → (∑ t, a t) ≤ 1 → (∀ t, 0 < k t) →
    ∀ (hk : ∀ t, k t ≤ K) (permit : ℝ → Matrix (Fin K) (Fin K) ℝ → Prop),
      (∀ x : ℝ, |x| ≤ 1 → permit x ((1 - x ^ 2) • G)) →
      (OrderedUniversal a k hk G D permit C ↔
        1 ≤ C ∧ (∀ t, 0 < a t → 1 < C * orderedPrecision G (k t)) ∧
        (∑ t, a t / (C * orderedPrecision G (k t) - 1)) ≤ 1 - ∑ t, a t)

end RepeatedMeasurements.Statistics.Estimation
