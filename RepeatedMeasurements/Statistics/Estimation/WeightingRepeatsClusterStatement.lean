module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsHeterogeneousStatement
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

/-! # A common family of sign sequences for every requested prefix

Each site supplies its own independent sequence. The count can depend
on the draw, but the law of the sequence cannot. The score is the
derivative of the log mass on the support, expressed without division
to include the perfect-correlation case.
-/

namespace RepeatedMeasurements.Statistics.Estimation

open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability
open RepeatedMeasurements.Foundations.Choice (boolSign)

/-- The usual cluster size divided by the intracluster design effect.
At count zero the effective count is zero. -/
noncomputable def effectiveCount (r : ℝ) (k : ℕ) : ℝ :=
  k / (1 + ((k : ℝ) - 1) * r)

/-- Frequency criterion for a common upper bound r on the within-site
covariance divided by one minus the squared mean. -/
def ClusterProfile {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (k : Ω → ι → ℕ) (r C : ℝ) : Prop :=
  ∀ i, (∀ ω, 0 < p ω → i ∈ A ω → b ω i ≠ 0 → 1 < C * effectiveCount r (k ω i)) ∧
    expectation p (fun ω =>
      if i ∈ A ω then b ω i ^ 2 / (C * effectiveCount r (k ω i) - 1) else 0) ≤
    expectation p (fun ω => if i ∈ A ω then 0 else b ω i ^ 2)

/-- One local experiment giving signs of mean x, specified pairwise
covariance and a Fisher information bound for every prefix up to K. -/
structure IsPrefixFamily (r η δ : ℝ) (K : ℕ)
    (P S : (n : ℕ) → ℝ → (Fin n → Bool) → ℝ) : Prop where
  unit : δ ≤ 1
  prob : ∀ {k x}, k ≤ K → |x| ≤ δ → IsProbVec (P k x)
  mean : ∀ {k x}, k ≤ K → |x| ≤ δ → ∀ i : Fin k,
    expectation (P k x) (fun y => boolSign (y i)) = x
  pair : ∀ {k x}, k ≤ K → |x| ≤ δ → ∀ i j : Fin k, i ≠ j →
    expectation (P k x) (fun y => (boolSign (y i) - x) * (boolSign (y j) - x)) =
      r * (1 - x ^ 2)
  exchangeable : ∀ {k x}, k ≤ K → |x| ≤ δ → ∀ (e : Equiv.Perm (Fin k)) y,
    P k x (y ∘ e) = P k x y
  restrict : ∀ {k x} (hk : k ≤ K), |x| ≤ δ → ∀ f : (Fin k → Bool) → ℝ,
    expectation (P K x) (fun y => f (y ∘ Fin.castLE hk)) = expectation (P k x) f
  derivative : ∀ {k x}, k ≤ K → |x| ≤ δ → ∀ y,
    HasDerivAt (fun t => P k t y) (P k x y * S k x y) x
  centered : ∀ {k x}, k ≤ K → |x| ≤ δ → expectation (P k x) (S k x) = 0
  information : ∀ {k x}, k ≤ K → |x| ≤ δ →
    expectation (P k x) (fun y => (S k x y) ^ 2) ≤ effectiveCount r k / η

/-- For each finite maximum count there is one local experiment for
all the requested counts, with efficiency arbitrarily near one. -/
def WeightingRepeatsCluster : Prop :=
  ∀ (r η : ℝ) (K : ℕ), 0 ≤ r → r ≤ 1 → 0 < η → η < 1 →
    ∃ δ : ℝ, 0 < δ ∧ ∃ P S, IsPrefixFamily r η δ K P S

end RepeatedMeasurements.Statistics.Estimation
