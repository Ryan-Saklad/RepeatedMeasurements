module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsDependentStatement

@[expose] public section

/-! # A necessary and sufficient universal count criterion

Holding fixed the probability of receiving each count at every site,
test every finite design of the population mean with these frequencies.
The estimator is fixed before the independent sequence laws are chosen.
-/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

/-- A universal comparison for the ordinary mean. All counts are
labelled, allowing several labels for the same count. The exact method
is arbitrary on signs and the competitor can inspect every requested
prefix. The latter is tested on every allowed collection of sequences
on arbitrary sample spaces in the first universe. -/
def ClusterUniversal {τ : Type} [DecidableEq τ] (a : τ → ℝ) (k : τ → ℕ)
    {K : ℕ} (hk : ∀ t, k t ≤ K) (r C : ℝ) : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (N : ℕ), 0 < N →
    ∀ (p : Ω → ℝ) (A : Ω → Finset (Fin N)) (label : Ω → τ), IsProbVec p →
      (∀ (i : Fin N) (t : τ),
        expectation p (fun ω => if label ω = t ∧ i ∈ A ω then 1 else 0) = a t) →
      ∀ (Q : Method fun ω => ↥(A ω)) (R : ℝ),
        (∀ y : Fin N → ℝ, (∀ i, |y i| = 1) →
          samplingError p A (fun _ => uniformVec (Fin N)) Q y ≤ R) →
        ∃ T : Method (fun ω => RepeatSlot (A ω) (fun _ => k (label ω))),
          ∀ (X : Type) [MeasurableSpace X] P Y m,
            ClusterReadings (ι := Fin N) (X := X) (K := K) P Y m r →
            ClusterBound p P (clusterLoss (k := fun ω _ => k (label ω))
              (fun ω _ => hk (label ω)) (fun _ => uniformVec (Fin N)) T Y m) (C * R)

/-- The universal risk factor is characterized by a finite sum and
a guard on all positive frequencies. The guard handles singular
denominators, including the case of a single reading at factor one. -/
def WeightingRepeatsClusterIff : Prop :=
  ∀ {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    (a : τ → ℝ) (k : τ → ℕ) (K : ℕ) (r C : ℝ),
    (∀ t, 0 ≤ a t) → (∑ t, a t) ≤ 1 → (∀ t, 0 < k t) →
    ∀ hk : ∀ t, k t ≤ K, 0 ≤ r → r ≤ 1 →
      (ClusterUniversal a k hk r C ↔
        1 ≤ C ∧ (∀ t, 0 < a t → 1 < C * effectiveCount r (k t)) ∧
        (∑ t, a t / (C * effectiveCount r (k t) - 1)) ≤ 1 - ∑ t, a t)

end RepeatedMeasurements.Statistics.Estimation
