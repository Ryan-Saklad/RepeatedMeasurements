module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerStatement
public import RepeatedMeasurements.Foundations.Probability.Product
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic

@[expose] public section

/-! # Sharpness for arbitrary finite ordered reading laws

An innovation sequence determines the ordered readings, with every prefix
measurable from the innovations so far. The lower bound uses the Fisher
information of the innovations. It therefore permits arbitrary information
loss in forming the readings.
-/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation

open Finset
open RepeatedMeasurements.Foundations.Probability RepeatedMeasurements.Foundations.Decision


/-- A local finite experiment on innovations whose output has the desired
mean and covariance. The same experiment works for all prefix lengths. -/
structure OrderedPrefixFamily {K : ℕ} (R : Matrix (Fin K) (Fin K) ℝ)
    (ν : ℕ → ℝ) (η δ : ℝ) (α : Type) [Fintype α]
    (P S : (k : ℕ) → ℝ → (Fin k → α) → ℝ)
    (Y : Fin K → (Fin K → α) → ℝ) : Prop where
  unit : δ ≤ 1
  prob : ∀ {k x}, k ≤ K → |x| ≤ δ → IsProbVec (P k x)
  mean : ∀ {x}, |x| ≤ δ → ∀ i, expectation (P K x) (Y i) = x
  covariance : ∀ {x}, |x| ≤ δ → ∀ i j,
    expectation (P K x) (fun z => (Y i z - x) * (Y j z - x)) = (1 - x ^ 2) * R i j
  causal : ∀ {k : ℕ} (hk : k ≤ K) {z w : Fin K → α},
    z ∘ Fin.castLE hk = w ∘ Fin.castLE hk → ∀ i : Fin k,
      Y (Fin.castLE hk i) z = Y (Fin.castLE hk i) w
  restrict : ∀ {k x} (hk : k ≤ K), |x| ≤ δ → ∀ f : (Fin k → α) → ℝ,
    expectation (P K x) (fun y => f (y ∘ Fin.castLE hk)) = expectation (P k x) f
  derivative : ∀ {k x}, k ≤ K → |x| ≤ δ → ∀ y,
    HasDerivAt (fun t => P k t y) (P k x y * S k x y) x
  centered : ∀ {k x}, k ≤ K → |x| ≤ δ → expectation (P k x) (S k x) = 0
  information : ∀ {k x}, k ≤ K → |x| ≤ δ →
    expectation (P k x) (fun y => (S k x y) ^ 2) ≤ ν k / η

/-- A single family simultaneously approximates all target precisions.
The support restriction covers both real observations and sign observations. -/
def OrderedWitness {K : ℕ} (R : Matrix (Fin K) (Fin K) ℝ)
    (ν : ℕ → ℝ) (α : Type) [Fintype α] (D : Set ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∃ δ : ℝ, 0 < δ ∧ ∃ P S Y,
    OrderedPrefixFamily R ν η δ α P S Y ∧ ∀ i z, Y i z ∈ D

/-- A full-length time series meeting the exact matrix constraint. -/
structure OrderedReadingLaw {K : ℕ} (R : Matrix (Fin K) (Fin K) ℝ) (D : Set ℝ)
    (x : ℝ) {α : Type} [Fintype α] (P : (Fin K → α) → ℝ)
    (Y : Fin K → (Fin K → α) → ℝ) : Prop where
  prob : IsProbVec P
  unit : |x| ≤ 1
  support : ∀ i z, Y i z ∈ D
  mean : ∀ i, expectation P (Y i) = x
  covariance : ∀ i j, expectation P (fun z => (Y i z - x) * (Y j z - x)) = (1 - x ^ 2) * R i j

/-- One design and one exact-data guarantee force a strict gap for every
procedure on ordered real readings. Each hard law uses a single full-length
series distribution, sampled independently at the different sites. -/
def OrderedCounterexample {Ω : Type*} [Fintype Ω] {N K : ℕ}
    (p : Ω → ℝ) (A : Ω → Finset (Fin N)) (k : Ω → ℕ) (hk : ∀ ω, k ω ≤ K)
    (R : Matrix (Fin K) (Fin K) ℝ) (α : Type) [Fintype α] (D : Set ℝ) (C : ℝ) : Prop :=
  ∃ E L : ℝ, C * E < L ∧
    (∃ w : (ω : Ω) → ↥(A ω) → ℝ, ∀ x : Fin N → ℝ, (∀ i, |x i| ≤ 1) →
      samplingError p A (fun _ => uniformVec (Fin N)) (weighting w) x ≤ E) ∧
    ∀ Q : (ω : Ω) → (↥(A ω) → Fin (k ω) → ℝ) → ℝ,
      ∃ (x : ℝ) (P : (Fin K → α) → ℝ) (Y : Fin K → (Fin K → α) → ℝ),
        OrderedReadingLaw R D x P Y ∧
          L ≤ expectation p fun ω => expectation (tensor fun _ : ↥(A ω) => P) fun z =>
            (Q ω (fun i j => Y (Fin.castLE (hk ω) j) (z i)) - x) ^ 2

/-- Every failure of the effective precision test has a finite counterexample
with the prescribed joint frequencies, given a simultaneous local witness. -/
def WeightingRepeatLowerMatrix {K : ℕ} (R : Matrix (Fin K) (Fin K) ℝ) (ν : ℕ → ℝ)
    (α : Type) [Fintype α] (D : Set ℝ) : Prop :=
  ∀ {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ] (a : τ → ℝ) (k : τ → ℕ)
    (C : ℝ), (∀ t, 0 ≤ a t) → (∑ t, a t) ≤ 1 →
    (∀ t, 0 < k t) → ∀ hk : ∀ t, k t ≤ K,
    (C < 1 ∨ (∃ t, 0 < a t ∧ C * ν (k t) ≤ 1) ∨
      1 - ∑ t, a t < ∑ t, a t / (C * ν (k t) - 1)) →
      ∃ (Ω : Type) (_ : Fintype Ω) (N : ℕ) (_ : 0 < N) (p : Ω → ℝ)
        (A : Ω → Finset (Fin N)) (label : Ω → τ), IsProbVec p ∧
          (∀ (i : Fin N) (t : τ),
            expectation p (fun ω => if label ω = t ∧ i ∈ A ω then 1 else 0) = a t) ∧
          OrderedCounterexample p A (fun ω => k (label ω)) (fun ω => hk (label ω)) R α D C

end RepeatedMeasurements.Statistics.Estimation
