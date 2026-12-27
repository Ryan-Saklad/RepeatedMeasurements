module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsClusterStatement
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerStatement

@[expose] public section

/-! # Sharpness under a common within-site correlation

Every selected site supplies an independent copy of one exchangeable sign vector
of length K. The estimator sees the requested prefix, with all its entries. The
distribution of the full vector is fixed across the drawing experiment.
-/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation

open Finset
open RepeatedMeasurements.Foundations.Probability RepeatedMeasurements.Foundations.Decision

open RepeatedMeasurements.Foundations.Choice (boolSign)


/-- The sign variables have common mean x and attain the pairwise covariance ceiling. -/
structure IsClusterSignLaw (K : ℕ) (r x : ℝ) (P : (Fin K → Bool) → ℝ) : Prop where
  prob : IsProbVec P
  unit : |x| ≤ 1
  mean : ∀ i, expectation P (fun z => boolSign (z i)) = x
  pair : ∀ i j, i ≠ j →
    expectation P (fun z => (boolSign (z i) - x) * (boolSign (z j) - x)) = r * (1 - x ^ 2)
  exchangeable : ∀ (e : Equiv.Perm (Fin K)) z, P (z ∘ e) = P z

/-- A strict gap between one weighted rule for the exact data and every statistic
of the observed prefixes under exchangeable sign laws. -/
def ClusterCounterexample {Ω : Type*} [Fintype Ω] {N K : ℕ}
    (p : Ω → ℝ) (A : Ω → Finset (Fin N)) (k : Ω → ℕ) (hk : ∀ ω, k ω ≤ K)
    (r C : ℝ) : Prop :=
  ∃ E L : ℝ, C * E < L ∧
    (∃ w : (ω : Ω) → ↥(A ω) → ℝ, ∀ x : Fin N → ℝ, (∀ i, |x i| ≤ 1) →
      samplingError p A (fun _ => uniformVec (Fin N)) (weighting w) x ≤ E) ∧
    ∀ Q : (ω : Ω) → (↥(A ω) → Fin (k ω) → Bool) → ℝ,
      ∃ (x : ℝ) (P : (Fin K → Bool) → ℝ), IsClusterSignLaw K r x P ∧
        L ≤ expectation p fun ω => expectation (tensor fun _ : ↥(A ω) => P) fun z =>
          (Q ω (fun i => z i ∘ Fin.castLE (hk ω)) - x) ^ 2

/-- Every failure of the effective-count test occurs in a finite design with the
specified frequencies, even with one common sequence law for all the sites. -/
def WeightingRepeatLowerCluster : Prop :=
  ∀ {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ] (a : τ → ℝ) (k : τ → ℕ)
    (K : ℕ) (r C : ℝ), (∀ t, 0 ≤ a t) → (∑ t, a t) ≤ 1 →
    (∀ t, 0 < k t) → ∀ hk : ∀ t, k t ≤ K, 0 ≤ r → r ≤ 1 →
    (C < 1 ∨ (∃ t, 0 < a t ∧ C * effectiveCount r (k t) ≤ 1) ∨
      1 - ∑ t, a t < ∑ t, a t / (C * effectiveCount r (k t) - 1)) →
      ∃ (Ω : Type) (_ : Fintype Ω) (N : ℕ) (_ : 0 < N) (p : Ω → ℝ)
        (A : Ω → Finset (Fin N)) (label : Ω → τ), IsProbVec p ∧
          (∀ (i : Fin N) (t : τ),
            expectation p (fun ω => if label ω = t ∧ i ∈ A ω then 1 else 0) = a t) ∧
          ClusterCounterexample p A (fun ω => k (label ω)) (fun ω => hk (label ω)) r C

end RepeatedMeasurements.Statistics.Estimation
