module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Variance
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsVector
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsClasses
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLower
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsBounded
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsSigns
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsTransfer
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsProfile
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsExact
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsFinite
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerBayes
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsDependentExact
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsCluster
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsClusterIff
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedCap
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedDecayWeights

/-! # Solutions: When Do Repeated Measurements Match Exact Observations?

All definitions match `Challenge.lean` identically. The private bridge transfers each of the nine
principal theorems from `RepeatedMeasurements.Statistics.Estimation`. -/

@[expose] public section
noncomputable section
namespace RepeatedMeasurements.Main

open Finset Matrix MeasureTheory ProbabilityTheory Real

/-! ## Shared definitions (matching Challenge.lean) -/

def IsProbVec {α : Type*} [Fintype α] (p : α → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1
def expectation {α : Type*} [Fintype α] (w f : α → ℝ) : ℝ := ∑ a, w a * f a
def uniformVec (α : Type*) [Fintype α] : α → ℝ := fun _ => 1 / (Fintype.card α : ℝ)
def tensor {I : Type*} {V : I → Type*} [Fintype I] (p : (i : I) → V i → ℝ) (r : ∀ i, V i) : ℝ := ∏ i, p i (r i)
def bernoulliVec (p : ℝ) : Bool → ℝ := fun b => if b then p else 1 - p
def boolSign (b : Bool) : ℝ := if b then 1 else -1
def IsSignLaw (P : Measure ℝ) : Prop := IsProbabilityMeasure P ∧ P {1, -1} = 1

abbrev Method {Ω : Type*} (S : Ω → Type*) := (ω : Ω) → (S ω → ℝ) → ℝ
abbrev VectorMethod {Ω : Type*} (S : Ω → Type*) (κ : Type*) := (ω : Ω) → (S ω → ℝ) → κ → ℝ
abbrev RepeatSlot {ι : Type*} (A : Finset ι) (k : ι → ℕ) := (j : ↥A) × Fin (k j)
abbrev PrefixScore := (k : ℕ) → (Fin k → ℝ) → ℝ

def weighting {Ω : Type*} {S : Ω → Type*} [∀ ω, Fintype (S ω)] (w : (ω : Ω) → S ω → ℝ) : Method S := fun ω y => ∑ j, w ω j * y j
def vectorWeighting {Ω : Type*} {S : Ω → Type*} {κ : Type*} [∀ ω, Fintype (S ω)] (W : (ω : Ω) → Matrix κ (S ω) ℝ) : VectorMethod S κ := fun ω y => W ω *ᵥ y
def outcomeLawsBelow {ι : Type*} (D : Set (ι → ℝ)) : Set (ι → Measure ℝ) :=
  {P | (∀ i, IsProbabilityMeasure (P i) ∧ Integrable (fun t => t ^ 2) (P i)) ∧ ∃ d ∈ D, ∀ i, ∫ t, t ^ 2 ∂P i ≤ d i}
def signInterpolate {I : Type*} [Fintype I] [DecidableEq I] (q : (I → ℝ) → ℝ) (x : I → ℝ) : ℝ :=
  expectation (tensor fun i => bernoulliVec ((1 + x i) / 2)) fun σ => q fun i => boolSign (σ i)
def repeatColumnMass {ι κ : Type*} [Fintype κ] (B : Matrix κ ι ℝ) (L : Matrix κ κ ℝ) (i : ι) : ℝ := (fun j => B j i) ⬝ᵥ L *ᵥ (fun j => B j i)
def effectiveCount (r : ℝ) (k : ℕ) : ℝ := k / (1 + ((k : ℝ) - 1) * r)
def ValidProfile {τ : Type*} [Fintype τ] (a : τ → ℝ) (k : τ → ℕ) : Prop := (∀ t, 0 ≤ a t) ∧ (∑ t, a t) ≤ 1 ∧ ∀ t, 0 < k t
def ProfilePasses {τ : Type*} [Fintype τ] (a : τ → ℝ) (k : τ → ℕ) (ν : ℕ → ℝ) (C : ℝ) : Prop :=
  1 ≤ C ∧ (∀ t, 0 < a t → 1 < C * ν (k t)) ∧ (∑ t, a t / (C * ν (k t) - 1)) ≤ 1 - ∑ t, a t
def ProfileFails {τ : Type*} [Fintype τ] (a : τ → ℝ) (k : τ → ℕ) (ν : ℕ → ℝ) (C : ℝ) : Prop :=
  C < 1 ∨ (∃ t, 0 < a t ∧ C * ν (k t) ≤ 1) ∨ 1 - ∑ t, a t < ∑ t, a t / (C * ν (k t) - 1)

section Core
variable {Ω ι κ : Type*} {S : Ω → Type*}
def scoreInterpolate [DecidableEq ι] {A : Ω → Finset ι} (g : PrefixScore) (k : Ω → ι → ℕ) (Q : Method fun ω => ↥(A ω)) : Method fun ω => RepeatSlot (A ω) (k ω) := fun ω y => signInterpolate (Q ω) fun j => g (k ω j) fun r => y ⟨j, r⟩
def vectorScoreInterpolate [DecidableEq ι] {A : Ω → Finset ι} (g : PrefixScore) (k : Ω → ι → ℕ) (Q : VectorMethod (fun ω => ↥(A ω)) κ) : VectorMethod (fun ω => RepeatSlot (A ω) (k ω)) κ := fun ω y j => scoreInterpolate (A := A) g k (fun w x => Q w x j) ω y
def meanScore : PrefixScore := fun m y => expectation (uniformVec (Fin m)) y
def repeatInterpolate [DecidableEq ι] {A : Ω → Finset ι} (k : Ω → ι → ℕ) (Q : Method fun ω => ↥(A ω)) : Method fun ω => RepeatSlot (A ω) (k ω) := scoreInterpolate meanScore k Q
def vectorRepeatInterpolate [DecidableEq ι] {A : Ω → Finset ι} (k : Ω → ι → ℕ) (Q : VectorMethod (fun ω => ↥(A ω)) κ) : VectorMethod (fun ω => RepeatSlot (A ω) (k ω)) κ := vectorScoreInterpolate meanScore k Q
def repeatMean {A : Ω → Finset ι} (k : Ω → ℕ) (Q : Method fun ω => ↥(A ω)) : Method fun ω => ↥(A ω) × Fin (k ω) := fun ω y => expectation (uniformVec (Fin (k ω))) fun s => Q ω (fun j => y (j, s))

variable [Fintype Ω] [Fintype ι]
def samplingError (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (Q : Method fun ω => ↥(A ω)) (x : ι → ℝ) : ℝ := expectation p fun ω => (Q ω (fun j => x j) - ∑ i, b ω i * x i) ^ 2
def outcomeError [∀ ω, Fintype (S ω)] (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ) (Q : Method S) (P : ι → Measure ℝ) : ℝ := expectation p fun ω => ∫ y, (Q ω y - ∑ i, b ω i * ∫ t, t ∂P i) ^ 2 ∂Measure.pi fun l => P (J ω l)
def BoundedExactBound (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (B : ι → ℝ) (Q : Method fun ω => ↥(A ω)) (E : ℝ) : Prop := ∀ y : ι → ℝ, (∀ i, |y i| ≤ B i) → samplingError p A b Q y ≤ E
def BoundedOutcomeBound {A : Ω → Finset ι} {k : Ω → ℕ} (p : Ω → ℝ) (b : Ω → ι → ℝ) (B : ι → ℝ) (T : Method fun ω => ↥(A ω) × Fin (k ω)) (E : ℝ) : Prop := ∀ P : ι → Measure ℝ, (∀ i, IsProbabilityMeasure (P i) ∧ ∀ᵐ t ∂P i, |t| ≤ B i) → outcomeError p (fun _ l => (l.1 : ι)) b T P ≤ E
def RepeatCoverage [DecidableEq ι] (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (ρ : ℝ) : Prop := ∀ i, expectation p (fun ω => if i ∈ A ω then b ω i ^ 2 else 0) ≤ ρ * expectation p (fun ω => b ω i ^ 2)
def RepeatPlan (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (k : Ω → ℕ) (C : ℝ) : Prop :=
  1 ≤ C ∧ (∀ ω, 0 < k ω) ∧ ∃ (d : Ω → ℝ) (u : Ω → ι → ℝ), (∀ ω, 0 ≤ d ω ∧ 1 / (k ω : ℝ) ≤ C * (1 - d ω)) ∧
    (∀ ω, 0 < p ω → ∀ i ∈ A ω, b ω i = d ω * u ω i) ∧ ∀ i, expectation p (fun ω => d ω * u ω i ^ 2) ≤ expectation p (fun ω => b ω i ^ 2)
def PrecisionProfile [DecidableEq ι] (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (k : Ω → ι → ℕ) (ν : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ i, (∀ ω, 0 < p ω → i ∈ A ω → b ω i ≠ 0 → 1 < C * ν (k ω i)) ∧ expectation p (fun ω => if i ∈ A ω then b ω i ^ 2 / (C * ν (k ω i) - 1) else 0) ≤ expectation p (fun ω => if i ∈ A ω then 0 else b ω i ^ 2)

variable [Fintype κ]
def vectorSamplingError (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ) (Q : VectorMethod (fun ω => ↥(A ω)) κ) (x : ι → ℝ) : ℝ := expectation p fun ω => let e := Q ω (fun j => x j) - B ω *ᵥ x; e ⬝ᵥ L ω *ᵥ e
def vectorOutcomeError [∀ ω, Fintype (S ω)] (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ) (Q : VectorMethod S κ) (P : ι → Measure ℝ) : ℝ := expectation p fun ω => ∫ y, (let e := Q ω y - B ω *ᵥ (fun i => ∫ t, t ∂P i); e ⬝ᵥ L ω *ᵥ e) ∂Measure.pi fun j => P (J ω j)
def IntegrableVectorOutcomeLoss [∀ ω, Fintype (S ω)] (J : (ω : Ω) → S ω → ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ) (Q : VectorMethod S κ) (P : ι → Measure ℝ) : Prop := ∀ ω, Integrable (fun y => let e := Q ω y - B ω *ᵥ (fun i => ∫ t, t ∂P i); e ⬝ᵥ L ω *ᵥ e) (Measure.pi fun j => P (J ω j))
def VectorRepeatBound {A : Ω → Finset ι} {k : Ω → ι → ℕ} (p : Ω → ℝ) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ) (T : VectorMethod (fun ω => RepeatSlot (A ω) (k ω)) κ) (R : ℝ) : Prop := ∀ P ∈ outcomeLawsBelow {fun _ : ι => 1}, IntegrableVectorOutcomeLoss (fun _ l => (l.1 : ι)) B L T P ∧ vectorOutcomeError p (fun _ l => (l.1 : ι)) B L T P ≤ R
def VecSignBound (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ) (Q : VectorMethod (fun ω => ↥(A ω)) κ) (R : ℝ) : Prop := ∀ y : ι → ℝ, (∀ i, |y i| = 1) → vectorSamplingError p A B L Q y ≤ R
def VecCubeBound (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ) (Q : VectorMethod (fun ω => ↥(A ω)) κ) (R : ℝ) : Prop := ∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) → vectorSamplingError p A B L Q y ≤ R
def VectorPrecisionProfile [DecidableEq ι] (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ) (k : Ω → ι → ℕ) (ν : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ i, let w ω := repeatColumnMass (B ω) (L ω) i; (∀ ω, 0 < p ω → i ∈ A ω → w ω ≠ 0 → 1 < C * ν (k ω i)) ∧ expectation p (fun ω => if i ∈ A ω then w ω / (C * ν (k ω i) - 1) else 0) ≤ expectation p (fun ω => if i ∈ A ω then 0 else w ω)
def RepeatOmission [DecidableEq ι] (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ) (a : ℝ) : Prop := a * expectation p (fun ω => ∑ i, repeatColumnMass (B ω) (L ω) i) ≤ expectation p (fun ω => ∑ i, if i ∈ A ω then 0 else repeatColumnMass (B ω) (L ω) i)
end Core

def MeanWeightedBound {Ω : Type*} [Fintype Ω] {N : ℕ} (p : Ω → ℝ) (A : Ω → Finset (Fin N)) (E : ℝ) : Prop :=
  ∃ w : (ω : Ω) → ↥(A ω) → ℝ, BoundedExactBound p A (fun _ => uniformVec (Fin N)) (fun _ => 1) (weighting w) E
def RepeatCounterexample {Ω : Type*} [Fintype Ω] {N : ℕ} (p : Ω → ℝ) (A : Ω → Finset (Fin N)) (K : Ω → ℕ) (C : ℝ) : Prop :=
  ∃ E L : ℝ, C * E < L ∧ MeanWeightedBound p A E ∧ ∀ Q : Method fun ω => ↥(A ω) × Fin (K ω),
    ∃ P : Measure ℝ, IsSignLaw P ∧ L ≤ outcomeError p (fun _ l => (l.1 : Fin N)) (fun _ => uniformVec (Fin N)) Q (fun _ => P)
def HasFreq {Ω τ : Type*} [Fintype Ω] [DecidableEq τ] {N : ℕ} (p : Ω → ℝ) (A : Ω → Finset (Fin N)) (label : Ω → τ) (a : τ → ℝ) : Prop :=
  ∀ (i : Fin N) (t : τ), expectation p (fun ω => if label ω = t ∧ i ∈ A ω then 1 else 0) = a t
def ExistsDesign {τ : Type} [DecidableEq τ] (a : τ → ℝ) (P : ∀ {Ω : Type} [Fintype Ω] (N : ℕ), (Ω → ℝ) → (Ω → Finset (Fin N)) → (Ω → τ) → Prop) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (N : ℕ) (_ : 0 < N) (p : Ω → ℝ) (A : Ω → Finset (Fin N)) (label : Ω → τ), IsProbVec p ∧ HasFreq p A label a ∧ P N p A label

section Dependent
variable {Ω ι κ X : Type*} [MeasurableSpace X] {K : ℕ}
structure ClusterReadings (P : ι → Measure X) (Y : ι → Fin K → X → ℝ) (m : ι → ℝ) (r : ℝ) : Prop where
  (prob : ∀ i, IsProbabilityMeasure (P i)) (unit : ∀ i, |m i| ≤ 1) (square : ∀ i j, MemLp (Y i j) 2 (P i))
  (mean : ∀ i j, (∫ z, Y i j z ∂P i) = m i) (moment : ∀ i j, (∫ z, Y i j z ^ 2 ∂P i) ≤ 1)
  (pair : ∀ i j l, j ≠ l → cov[Y i j, Y i l; P i] ≤ r * (1 - m i ^ 2))
def clusterSample {A : Finset ι} {k : ι → ℕ} (hk : ∀ i, k i ≤ K) (Y : ι → Fin K → X → ℝ) (z : ι → X) : RepeatSlot A k → ℝ :=
  fun l => Y l.1 (Fin.castLE (hk l.1) l.2) (z l.1)
def clusterLoss [Fintype ι] {A : Ω → Finset ι} {k : Ω → ι → ℕ} (hk : ∀ ω i, k ω i ≤ K) (b : Ω → ι → ℝ)
    (T : Method fun ω => RepeatSlot (A ω) (k ω)) (Y : ι → Fin K → X → ℝ) (m : ι → ℝ) (ω : Ω) (z : ι → X) : ℝ :=
  (T ω (clusterSample (hk ω) Y z) - ∑ i, b ω i * m i) ^ 2
def clusterVectorLoss [Fintype ι] [Fintype κ] {A : Ω → Finset ι} {k : Ω → ι → ℕ} (hk : ∀ ω i, k ω i ≤ K)
    (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ) (T : VectorMethod (fun ω => RepeatSlot (A ω) (k ω)) κ)
    (Y : ι → Fin K → X → ℝ) (m : ι → ℝ) (ω : Ω) (z : ι → X) : ℝ :=
  let e := T ω (clusterSample (hk ω) Y z) - B ω *ᵥ m; e ⬝ᵥ L ω *ᵥ e
def ClusterBound [Fintype Ω] [Fintype ι] (p : Ω → ℝ) (P : ι → Measure X) (F : Ω → (ι → X) → ℝ) (R : ℝ) : Prop :=
  (∀ ω, Integrable (F ω) (Measure.pi P)) ∧ expectation p (fun ω => ∫ z, F ω z ∂Measure.pi P) ≤ R
def ClusterGuarantee [Fintype Ω] [Fintype ι] [Fintype κ] (p : Ω → ℝ) {A : Ω → Finset ι} {k : Ω → ι → ℕ}
    (hk : ∀ ω i, k ω i ≤ K) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ) (r : ℝ)
    (T : VectorMethod (fun ω => RepeatSlot (A ω) (k ω)) κ) (R : ℝ) : Prop :=
  ∀ P Y m, ClusterReadings (ι := ι) (X := X) (K := K) P Y m r → ClusterBound p P (clusterVectorLoss hk B L T Y m) R
end Dependent

structure IsPrefixFamily (r η δ : ℝ) (K : ℕ) (P S : (n : ℕ) → ℝ → (Fin n → Bool) → ℝ) : Prop where
  (unit : δ ≤ 1) (prob : ∀ {k x}, k ≤ K → |x| ≤ δ → IsProbVec (P k x))
  (mean : ∀ {k x}, k ≤ K → |x| ≤ δ → ∀ i : Fin k, expectation (P k x) (fun y => boolSign (y i)) = x)
  (pair : ∀ {k x}, k ≤ K → |x| ≤ δ → ∀ i j : Fin k, i ≠ j → expectation (P k x) (fun y => (boolSign (y i) - x) * (boolSign (y j) - x)) = r * (1 - x ^ 2))
  (exchangeable : ∀ {k x}, k ≤ K → |x| ≤ δ → ∀ (e : Equiv.Perm (Fin k)) y, P k x (y ∘ e) = P k x y)
  (restrict : ∀ {k x} (hk : k ≤ K), |x| ≤ δ → ∀ f : (Fin k → Bool) → ℝ, expectation (P K x) (fun y => f (y ∘ Fin.castLE hk)) = expectation (P k x) f)
  (derivative : ∀ {k x}, k ≤ K → |x| ≤ δ → ∀ y, HasDerivAt (fun t => P k t y) (P k x y * S k x y) x)
  (centered : ∀ {k x}, k ≤ K → |x| ≤ δ → expectation (P k x) (S k x) = 0)
  (information : ∀ {k x}, k ≤ K → |x| ≤ δ → expectation (P k x) (fun y => (S k x y) ^ 2) ≤ effectiveCount r k / η)
structure IsClusterSignLaw (K : ℕ) (r x : ℝ) (P : (Fin K → Bool) → ℝ) : Prop where
  (prob : IsProbVec P) (unit : |x| ≤ 1) (mean : ∀ i, expectation P (fun z => boolSign (z i)) = x)
  (pair : ∀ i j, i ≠ j → expectation P (fun z => (boolSign (z i) - x) * (boolSign (z j) - x)) = r * (1 - x ^ 2))
  (exchangeable : ∀ (e : Equiv.Perm (Fin K)) z, P (z ∘ e) = P z)
def ClusterCounterexample {Ω : Type*} [Fintype Ω] {N K : ℕ} (p : Ω → ℝ) (A : Ω → Finset (Fin N)) (k : Ω → ℕ) (hk : ∀ ω, k ω ≤ K) (r C : ℝ) : Prop :=
  ∃ E L : ℝ, C * E < L ∧ MeanWeightedBound p A E ∧ ∀ Q : (ω : Ω) → (↥(A ω) → Fin (k ω) → Bool) → ℝ,
    ∃ (x : ℝ) (P : (Fin K → Bool) → ℝ), IsClusterSignLaw K r x P ∧ L ≤ expectation p fun ω => expectation (tensor fun _ : ↥(A ω) => P) fun z => (Q ω (fun i => z i ∘ Fin.castLE (hk ω)) - x) ^ 2
def MeanSignBound {Ω : Type*} [Fintype Ω] {N : ℕ} (p : Ω → ℝ) (A : Ω → Finset (Fin N)) (Q : Method fun ω => ↥(A ω)) (R : ℝ) : Prop := ∀ y : Fin N → ℝ, (∀ i, |y i| = 1) → samplingError p A (fun _ => uniformVec (Fin N)) Q y ≤ R
def ClusterUniversal {τ : Type} [DecidableEq τ] (a : τ → ℝ) (k : τ → ℕ) {K : ℕ} (hk : ∀ t, k t ≤ K) (r C : ℝ) : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (N : ℕ), 0 < N → ∀ (p : Ω → ℝ) (A : Ω → Finset (Fin N)) (label : Ω → τ), IsProbVec p → HasFreq p A label a →
    ∀ Q R, MeanSignBound p A Q R → ∃ T : Method (fun ω => RepeatSlot (A ω) (fun _ => k (label ω))), ∀ (X : Type) [MeasurableSpace X] P Y m,
      ClusterReadings (ι := Fin N) (X := X) (K := K) P Y m r → ClusterBound p P (clusterLoss (k := fun ω _ => k (label ω)) (fun ω _ => hk (label ω)) (fun _ => uniformVec (Fin N)) T Y m) (C * R)

section Ordered
variable {K : ℕ} (R : Matrix (Fin K) (Fin K) ℝ)
def leadingSquare {k : ℕ} (hk : k ≤ K) := R.submatrix (Fin.castLE hk) (Fin.castLE hk)
def orderedWeights {k : ℕ} (hk : k ≤ K) := (leadingSquare R hk)⁻¹ *ᵥ (fun _ => 1)
def orderedPrecision (k : ℕ) : ℝ := if hk : k ≤ K then ∑ i, orderedWeights R hk i else 0
def orderedPredictor (j : Fin K) := (leadingSquare R j.isLt.le)⁻¹ *ᵥ fun i => R (Fin.castLE j.isLt.le i) j
def orderedScore : PrefixScore := fun k y => if hk : k ≤ K then (orderedWeights R hk ⬝ᵥ y) / orderedPrecision R k else 0
def readingCovariance {X : Type*} [MeasurableSpace X] (P : Measure X) (Y : Fin K → X → ℝ) : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun j l => cov[Y j, Y l; P]
def OrderedCap (x : ℝ) (M : Matrix (Fin K) (Fin K) ℝ) : Prop :=
  ((1 - x ^ 2) • R - M).PosSemidef ∨ ((∀ (k : ℕ) (hk : k ≤ K) i, 0 ≤ orderedWeights R hk i) ∧ ∀ j l, M j l ≤ (1 - x ^ 2) * R j l)
structure OrderedReadings {ι X : Type*} [MeasurableSpace X] (P : ι → Measure X) (Y : ι → Fin K → X → ℝ) (m : ι → ℝ) : Prop where
  (prob : ∀ i, IsProbabilityMeasure (P i)) (unit : ∀ i, |m i| ≤ 1) (square : ∀ i j, MemLp (Y i j) 2 (P i))
  (mean : ∀ i j, (∫ z, Y i j z ∂P i) = m i) (ceiling : ∀ i, OrderedCap R (m i) (readingCovariance (P i) (Y i)))
structure OrderedPrefixFamily (ν : ℕ → ℝ) (η δ : ℝ) (α : Type) [Fintype α] (P S : (k : ℕ) → ℝ → (Fin k → α) → ℝ) (Y : Fin K → (Fin K → α) → ℝ) : Prop where
  (unit : δ ≤ 1) (prob : ∀ {k x}, k ≤ K → |x| ≤ δ → IsProbVec (P k x)) (mean : ∀ {x}, |x| ≤ δ → ∀ i, expectation (P K x) (Y i) = x)
  (covariance : ∀ {x}, |x| ≤ δ → ∀ i j, expectation (P K x) (fun z => (Y i z - x) * (Y j z - x)) = (1 - x ^ 2) * R i j)
  (causal : ∀ {k : ℕ} (hk : k ≤ K) {z w : Fin K → α}, z ∘ Fin.castLE hk = w ∘ Fin.castLE hk → ∀ i : Fin k, Y (Fin.castLE hk i) z = Y (Fin.castLE hk i) w)
  (restrict : ∀ {k x} (hk : k ≤ K), |x| ≤ δ → ∀ f : (Fin k → α) → ℝ, expectation (P K x) (fun y => f (y ∘ Fin.castLE hk)) = expectation (P k x) f)
  (derivative : ∀ {k x}, k ≤ K → |x| ≤ δ → ∀ y, HasDerivAt (fun t => P k t y) (P k x y * S k x y) x)
  (centered : ∀ {k x}, k ≤ K → |x| ≤ δ → expectation (P k x) (S k x) = 0)
  (information : ∀ {k x}, k ≤ K → |x| ≤ δ → expectation (P k x) (fun y => (S k x y) ^ 2) ≤ ν k / η)
def OrderedWitness (ν : ℕ → ℝ) (α : Type) [Fintype α] (D : Set ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∃ δ : ℝ, 0 < δ ∧ ∃ P S Y, OrderedPrefixFamily R ν η δ α P S Y ∧ ∀ i z, Y i z ∈ D
structure OrderedReadingLaw (D : Set ℝ) (x : ℝ) {α : Type} [Fintype α] (P : (Fin K → α) → ℝ) (Y : Fin K → (Fin K → α) → ℝ) : Prop where
  (prob : IsProbVec P) (unit : |x| ≤ 1) (support : ∀ i z, Y i z ∈ D) (mean : ∀ i, expectation P (Y i) = x)
  (covariance : ∀ i j, expectation P (fun z => (Y i z - x) * (Y j z - x)) = (1 - x ^ 2) * R i j)
def OrderedCounterexample {Ω : Type*} [Fintype Ω] {N : ℕ} (p : Ω → ℝ) (A : Ω → Finset (Fin N)) (k : Ω → ℕ) (hk : ∀ ω, k ω ≤ K)
    (α : Type) [Fintype α] (D : Set ℝ) (C : ℝ) : Prop :=
  ∃ E L : ℝ, C * E < L ∧ MeanWeightedBound p A E ∧ ∀ Q : (ω : Ω) → (↥(A ω) → Fin (k ω) → ℝ) → ℝ,
    ∃ (x : ℝ) (P : (Fin K → α) → ℝ) (Y : Fin K → (Fin K → α) → ℝ),
      OrderedReadingLaw R D x P Y ∧ L ≤ expectation p fun ω => expectation (tensor fun _ : ↥(A ω) => P) fun z => (Q ω (fun i j => Y (Fin.castLE (hk ω) j) (z i)) - x) ^ 2
def OrderedUniversal {τ : Type} [DecidableEq τ] (a : τ → ℝ) (k : τ → ℕ) (hk : ∀ t, k t ≤ K) (D : Set ℝ) (permit : ℝ → Matrix (Fin K) (Fin K) ℝ → Prop) (C : ℝ) : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (N : ℕ), 0 < N → ∀ (p : Ω → ℝ) (A : Ω → Finset (Fin N)) (label : Ω → τ), IsProbVec p → HasFreq p A label a →
    ∀ Q R0, MeanSignBound p A Q R0 → ∃ T : Method (fun ω => RepeatSlot (A ω) (fun _ => k (label ω))), ∀ (X : Type) [MeasurableSpace X] P Y m,
      OrderedReadings R (ι := Fin N) (X := X) P Y m → (∀ i j, ∀ᵐ z ∂P i, Y i j z ∈ D) → (∀ i, permit (m i) (readingCovariance (P i) (Y i))) →
      ClusterBound p P (clusterLoss (k := fun ω _ => k (label ω)) (fun ω _ => hk (label ω)) (fun _ => uniformVec (Fin N)) T Y m) (C * R0)
def OrderedIff (D : Set ℝ) : Prop := ∀ {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ] (a : τ → ℝ) (k : τ → ℕ) (C : ℝ), ValidProfile a k →
  ∀ (hk : ∀ t, k t ≤ K) (permit : ℝ → Matrix (Fin K) (Fin K) ℝ → Prop), (∀ x : ℝ, |x| ≤ 1 → permit x ((1 - x ^ 2) • R)) → (OrderedUniversal R a k hk D permit C ↔ ProfilePasses a k (orderedPrecision R) C)
def OrderedLower (α : Type) [Fintype α] (D : Set ℝ) : Prop := ∀ {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ] (a : τ → ℝ) (k : τ → ℕ) (C : ℝ), ValidProfile a k →
  ∀ hk : ∀ t, k t ≤ K, ProfileFails a k (orderedPrecision R) C → ExistsDesign a fun _ p A label => OrderedCounterexample R p A (fun ω => k (label ω)) (fun ω => hk (label ω)) α D C
end Ordered
def decayingCorrelation (r : ℕ → ℝ) (K : ℕ) : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun i j => ∏ u ∈ Ico (min i.val j.val) (max i.val j.val), r u

/-! ## Private bridge to RepeatedMeasurements.Statistics.Estimation -/

section Bridge

private theorem repeatCounterexample_of_lib {Ω : Type*} [Fintype Ω] {N : ℕ}
    {p : Ω → ℝ} {A : Ω → Finset (Fin N)} {K : Ω → ℕ} {C : ℝ}
    (h : RepeatedMeasurements.Statistics.Estimation.RepeatCounterexample p A K C) :
    RepeatCounterexample p A K C := by
  obtain ⟨E, L, hgap, hlin, hQ⟩ := h
  refine ⟨E, L, hgap, hlin, fun Q => ?_⟩
  obtain ⟨P, h1, h2, h3⟩ := hQ Q
  exact ⟨P, ⟨h1, h2⟩, h3⟩

private theorem clusterReadings_iff {ι X : Type*} [MeasurableSpace X] {K : ℕ}
    {P : ι → Measure X} {Y : ι → Fin K → X → ℝ} {m : ι → ℝ} {r : ℝ} :
    ClusterReadings P Y m r ↔
      RepeatedMeasurements.Statistics.Estimation.ClusterReadings P Y m r :=
  ⟨fun h => ⟨h.prob, h.unit, h.square, h.mean, h.moment, h.pair⟩,
   fun h => ⟨h.prob, h.unit, h.square, h.mean, h.moment, h.pair⟩⟩

private theorem isPrefixFamily_iff {r η δ : ℝ} {K : ℕ} {P S : (n : ℕ) → ℝ → (Fin n → Bool) → ℝ} :
    IsPrefixFamily r η δ K P S ↔
      RepeatedMeasurements.Statistics.Estimation.IsPrefixFamily r η δ K P S :=
  ⟨fun h => ⟨h.unit, h.prob, h.mean, h.pair, h.exchangeable, h.restrict, h.derivative, h.centered, h.information⟩,
   fun h => ⟨h.unit, h.prob, h.mean, h.pair, h.exchangeable, h.restrict, h.derivative, h.centered, h.information⟩⟩

private theorem isClusterSignLaw_iff {K : ℕ} {r x : ℝ} {P : (Fin K → Bool) → ℝ} :
    IsClusterSignLaw K r x P ↔
      RepeatedMeasurements.Statistics.Estimation.IsClusterSignLaw K r x P :=
  ⟨fun h => ⟨h.prob, h.unit, h.mean, h.pair, h.exchangeable⟩,
   fun h => ⟨h.prob, h.unit, h.mean, h.pair, h.exchangeable⟩⟩

private theorem orderedReadings_iff {ι X : Type*} [MeasurableSpace X] {K : ℕ}
    {R : Matrix (Fin K) (Fin K) ℝ} {P : ι → Measure X} {Y : ι → Fin K → X → ℝ} {m : ι → ℝ} :
    OrderedReadings R P Y m ↔
      RepeatedMeasurements.Statistics.Estimation.OrderedReadings P Y m R :=
  ⟨fun h => ⟨h.prob, h.unit, h.square, h.mean, h.ceiling⟩,
   fun h => ⟨h.prob, h.unit, h.square, h.mean, h.ceiling⟩⟩

private theorem orderedPrefixFamily_iff {K : ℕ} {R : Matrix (Fin K) (Fin K) ℝ} {ν : ℕ → ℝ}
    {η δ : ℝ} {α : Type} [Fintype α] {P S : (k : ℕ) → ℝ → (Fin k → α) → ℝ}
    {Y : Fin K → (Fin K → α) → ℝ} :
    OrderedPrefixFamily R ν η δ α P S Y ↔
      RepeatedMeasurements.Statistics.Estimation.OrderedPrefixFamily R ν η δ α P S Y :=
  ⟨fun h => ⟨h.unit, h.prob, h.mean, h.covariance, h.causal, h.restrict, h.derivative, h.centered, h.information⟩,
   fun h => ⟨h.unit, h.prob, h.mean, h.covariance, h.causal, h.restrict, h.derivative, h.centered, h.information⟩⟩

private theorem orderedReadingLaw_iff {K : ℕ} {R : Matrix (Fin K) (Fin K) ℝ} {D : Set ℝ} {x : ℝ}
    {α : Type} [Fintype α] {P : (Fin K → α) → ℝ} {Y : Fin K → (Fin K → α) → ℝ} :
    OrderedReadingLaw R D x P Y ↔
      RepeatedMeasurements.Statistics.Estimation.OrderedReadingLaw R D x P Y :=
  ⟨fun h => ⟨h.prob, h.unit, h.support, h.mean, h.covariance⟩,
   fun h => ⟨h.prob, h.unit, h.support, h.mean, h.covariance⟩⟩

private theorem clusterGuarantee_iff {Ω ι κ X : Type*} [Fintype Ω] [Fintype ι] [Fintype κ]
    [MeasurableSpace X] {p : Ω → ℝ} {A : Ω → Finset ι} {k : Ω → ι → ℕ} {K : ℕ}
    {hk : ∀ ω i, k ω i ≤ K} {B : Ω → Matrix κ ι ℝ} {L : Ω → Matrix κ κ ℝ} {r : ℝ}
    {T : VectorMethod (fun ω => RepeatSlot (A ω) (k ω)) κ} {R : ℝ} :
    ClusterGuarantee (X := X) p hk B L r T R ↔
      RepeatedMeasurements.Statistics.Estimation.ClusterGuarantee X p hk B L r T R :=
  ⟨fun h P Y m hP => h P Y m (clusterReadings_iff.mpr hP),
   fun h P Y m hP => h P Y m (clusterReadings_iff.mp hP)⟩

private theorem clusterUniversal_iff {τ : Type} [DecidableEq τ] {a : τ → ℝ} {k : τ → ℕ}
    {K : ℕ} {hk : ∀ t, k t ≤ K} {r C : ℝ} :
    ClusterUniversal a k hk r C ↔
      RepeatedMeasurements.Statistics.Estimation.ClusterUniversal a k hk r C := by
  constructor <;> intro h Ω _ N hN p A label hp hfreq Q R hQ <;>
    obtain ⟨T, hT⟩ := h N hN p A label hp hfreq Q R hQ <;>
    exact ⟨T, fun X _ P Y m hP => hT X P Y m (by simpa only [clusterReadings_iff] using hP)⟩

private theorem orderedUniversal_iff {K : ℕ} {R : Matrix (Fin K) (Fin K) ℝ} {τ : Type}
    [DecidableEq τ] {a : τ → ℝ} {k : τ → ℕ} {hk : ∀ t, k t ≤ K} {D : Set ℝ}
    {permit : ℝ → Matrix (Fin K) (Fin K) ℝ → Prop} {C : ℝ} :
    OrderedUniversal R a k hk D permit C ↔
      RepeatedMeasurements.Statistics.Estimation.OrderedUniversal a k hk R D permit C := by
  constructor <;> intro h Ω _ N hN p A label hp hfreq Q R0 hQ <;>
    obtain ⟨T, hT⟩ := h N hN p A label hp hfreq Q R0 hQ <;>
    exact ⟨T, fun X _ P Y m hP => hT X P Y m (by simpa only [orderedReadings_iff] using hP)⟩

private theorem orderedIff_of_lib {K : ℕ} {G : Matrix (Fin K) (Fin K) ℝ} {D : Set ℝ}
    (h : RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedIff G D) :
    OrderedIff G D := by
  intro τ _ _ _ a k C hval hk permit hperm
  rw [orderedUniversal_iff]
  exact h a k C hval.1 hval.2.1 hval.2.2 hk permit hperm

private theorem orderedWitness_of_lib {K : ℕ} {G : Matrix (Fin K) (Fin K) ℝ} {ν : ℕ → ℝ}
    {α : Type} [Fintype α] {D : Set ℝ}
    (h : RepeatedMeasurements.Statistics.Estimation.OrderedWitness G ν α D) :
    OrderedWitness G ν α D := by
  intro η hη hη'
  obtain ⟨δ, hδ, P, S, Y, hfam, hsupp⟩ := h η hη hη'
  exact ⟨δ, hδ, P, S, Y, orderedPrefixFamily_iff.mpr hfam, hsupp⟩

private theorem orderedLower_of_lib {K : ℕ} {G : Matrix (Fin K) (Fin K) ℝ}
    {α : Type} [Fintype α] {D : Set ℝ}
    (h : RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerMatrix G (orderedPrecision G) α D) :
    OrderedLower G α D := by
  intro τ _ _ _ a k C hval hk hfail
  obtain ⟨Ω, hΩ, N, hN, p, A, label, hp, hfreq, E, L, hgap, hlin, hQ⟩ :=
    h a k C hval.1 hval.2.1 hval.2.2 hk hfail
  refine ⟨Ω, hΩ, N, hN, p, A, label, hp, hfreq, E, L, hgap, hlin, fun Q => ?_⟩
  obtain ⟨x, P, Y, hlaw, hlow⟩ := hQ Q
  exact ⟨x, P, Y, orderedReadingLaw_iff.mpr hlaw, hlow⟩

private theorem half_guard (v : ℝ) :
    ProfilePasses (fun _ : Unit => (1 : ℝ) / 2) (fun _ => 0) (fun _ => v) 1 ↔ 2 ≤ v := by
  unfold ProfilePasses
  simp only [Fintype.sum_unique, one_mul]
  constructor
  · rintro ⟨_, h, hg⟩
    have hp := h () (by norm_num)
    rw [div_le_iff₀ (by linarith : 0 < v - 1)] at hg
    linarith
  · intro h
    refine ⟨le_rfl, fun _ _ => by linarith, ?_⟩
    rw [div_le_iff₀ (by linarith : 0 < v - 1)]
    linarith

private theorem half_ordered (k : ℕ) (hk : 0 < k) (D : Set ℝ)
    (h : OrderedIff (decayingCorrelation (fun _ => 1 / 2) k) D) :
    (OrderedUniversal (decayingCorrelation (fun _ => 1 / 2) k) (fun _ : Unit => 1 / 2)
      (fun _ => k) (fun _ => le_rfl) D (fun _ _ => True) 1 ↔ 4 ≤ k) := by
  have he := h (fun _ : Unit => 1 / 2) (fun _ => k) 1
    ⟨fun _ => by norm_num, by norm_num, fun _ => hk⟩ (fun _ => le_rfl) (fun _ _ => True) (by simp)
  rw [he]
  change ProfilePasses (fun _ : Unit => (1 : ℝ) / 2) (fun _ => 0)
    (fun _ => orderedPrecision (decayingCorrelation (fun _ => 1 / 2) k) k) 1 ↔ 4 ≤ k
  rw [half_guard]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hp : orderedPrecision (decayingCorrelation (fun _ => 1 / 2) (n + 1)) (n + 1) =
      RepeatedMeasurements.Statistics.Estimation.orderedPrecision
        (RepeatedMeasurements.Statistics.Estimation.decayingCorrelation (fun _ => 1 / 2) (n + 1)) (n + 1) := rfl
  rw [hp, (RepeatedMeasurements.Statistics.Estimation.Decaying.weights
    (fun _ => 1 / 2) (K := n + 1) (n := n) (by intros; norm_num) le_rfl).2]
  simp only [sum_const, card_range, nsmul_eq_mul]
  rw [show 4 ≤ n + 1 ↔ (3 : ℝ) ≤ n by
    rw [show 4 ≤ n + 1 ↔ 3 ≤ n by omega]
    norm_cast]
  constructor <;> intro hle <;> linarith

end Bridge

/-! ## Principal theorem proofs -/

section Proofs

open RepeatedMeasurements.Statistics.Estimation

/-- Heterogeneous independent transfer and factor-one exact recovery for scalar and vector targets (Theorem 1). -/
theorem transfer_and_factor_one_exact {Ω ι κ : Type} [Fintype Ω] [Fintype ι] [Fintype κ] [DecidableEq ι]
    (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ) (b : Ω → ι → ℝ) (k : Ω → ι → ℕ)
    (hp : IsProbVec p) (hL : ∀ ω, (L ω).PosSemidef) (hpos : ∀ ω, ∀ i ∈ A ω, 0 < k ω i) :
    (∀ C, 1 ≤ C → VectorPrecisionProfile p A B L k (fun n => (n : ℝ)) C → ∀ Q R, VecSignBound p A B L Q R →
      (∀ ω, Continuous (vectorRepeatInterpolate k Q ω)) ∧ VectorRepeatBound p B L (vectorRepeatInterpolate k Q) (C * R)) ∧
    (VectorPrecisionProfile p A B L k (fun n => (n : ℝ)) 1 → ∀ R : ℝ,
      ((∃ Q, VecCubeBound p A B L Q R) ↔ ∃ T : VectorMethod (fun ω => RepeatSlot (A ω) (k ω)) κ, (∀ ω, Continuous (T ω)) ∧ VectorRepeatBound p B L T R) ∧
      ((∃ W : (ω : Ω) → Matrix κ (A ω) ℝ, VecCubeBound p A B L (vectorWeighting W) R) ↔ ∃ V : (ω : Ω) → Matrix κ (RepeatSlot (A ω) (k ω)) ℝ, VectorRepeatBound p B L (vectorWeighting V) R)) ∧
    (PrecisionProfile p A b k (fun n => (n : ℝ)) 1 → ∀ E : ℝ,
      ((∃ Q, BoundedExactBound p A b (fun _ => 1) Q E) ↔ ∃ T : Method fun ω => RepeatSlot (A ω) (k ω), ∀ P, (∀ i, IsSignLaw (P i)) → outcomeError p (fun _ l => (l.1 : ι)) b T P ≤ E)) :=
  ⟨fun C hC hprof Q R hQ => weightingRepeatsVector p A B L k C hp hL hprof hpos hC Q R hQ,
   fun hprof R => weightingRepeatsVectorExact p A B L k hp hL hprof hpos R,
   fun hprof E => weightingRepeatsBinaryExact p A b k hp hprof hpos E⟩

/-- Sharpness for any prescribed finite repetition-count frequency profile (Theorem 2). -/
theorem sharpness_for_prescribed_profile {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ] (a : τ → ℝ) (k : τ → ℕ) (C : ℝ)
    (hval : ValidProfile a k) (hfail : ProfileFails a k (fun n => (n : ℝ)) C) :
    ExistsDesign a fun _ p A label => RepeatCounterexample p A (fun ω => k (label ω)) C := by
  obtain ⟨Ω, hΩ, N, hN, p, A, label, hp, hfreq, hcex⟩ :=
    weightingRepeatLowerProfile a k C hval.1 hval.2.1 hval.2.2 hfail
  exact ⟨Ω, hΩ, N, hN, p, A, label, hp, hfreq, repeatCounterexample_of_lib hcex⟩

/-- Sharp factor `max(1, 1 / (k (1 - ρ)))` for equal numbers of readings (Corollary 3). -/
theorem equal_counts_sharp_factor :
    (∀ {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (ρ : ℝ) (k : ℕ) (C : ℝ),
      IsProbVec p → RepeatCoverage p A b ρ → 0 ≤ ρ → 0 < k → 1 ≤ C → 1 ≤ C * k * (1 - ρ) →
      (∀ Q B E, (∀ ω, Measurable (Q ω)) → BoundedExactBound p A b B Q E → BoundedOutcomeBound p b B (repeatMean (fun _ => k) Q) (C * E)) ∧
      (∀ Q E, (∀ y : ι → ℝ, (∀ i, |y i| = 1) → samplingError p A b Q y ≤ E) → ∀ P, (∀ i, IsSignLaw (P i)) → outcomeError p (fun _ l => (l.1 : ι)) b (repeatMean (fun _ => k) Q) P ≤ C * E)) ∧
    (∀ k : ℕ, 0 < k → ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ∀ C < max 1 (1 / (k * (1 - ρ))),
      ∃ (Ω : Type) (_ : Fintype Ω) (N : ℕ) (_ : 0 < N) (p : Ω → ℝ) (A : Ω → Finset (Fin N)), IsProbVec p ∧
        (∀ i : Fin N, expectation p (fun ω => if i ∈ A ω then 1 else 0) = ρ) ∧ RepeatCounterexample p A (fun _ => k) C) :=
  ⟨fun p A b ρ k C hp hcov hρ hk hC hck =>
     ⟨fun Q B E hQm hQ => weightingRepeatsBounded p A b ρ k C hp hcov hρ hk hC hck Q B E hQm hQ,
      fun Q E hQ => weightingRepeatsSigns p A b ρ k C hp hcov hρ hk hC hck Q E hQ⟩,
   fun k hk ρ hρ hρ' C hC => by
     obtain ⟨Ω, hΩ, N, hN, p, A, hp, hfreq, hcex⟩ := weightingRepeatLower k hk ρ hρ hρ' C hC
     exact ⟨Ω, hΩ, N, hN, p, A, hp, hfreq, repeatCounterexample_of_lib hcex⟩⟩

/-- Whole-record comparison, draw-wise profile bound, and factor-one exact recovery (Proposition 4). -/
theorem whole_records_transfer {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (k : Ω → ℕ) (hp : IsProbVec p) :
    (∀ C, RepeatPlan p A b k C → ∀ (Q : Method fun ω => ↥(A ω)) (P : ι → Measure ℝ), (∀ i, IsProbabilityMeasure (P i) ∧ Integrable (fun t => t ^ 2) (P i)) →
      (∀ ω, 0 < p ω → Measurable (Q ω) ∧ MemLp (fun y : ι → ℝ => Q ω (fun j => y j)) 2 (Measure.pi P)) →
      outcomeError p (fun _ l => (l.1 : ι)) b (repeatMean k Q) P ≤ C * ∫ y, samplingError p A b Q y ∂Measure.pi P) ∧
    (∀ C, PrecisionProfile p A b (fun ω _ => k ω) (fun n => (n : ℝ)) C → (∀ ω, 0 < k ω) → 1 ≤ C →
      ∀ Q B E, (∀ ω, Measurable (Q ω)) → BoundedExactBound p A b B Q E → BoundedOutcomeBound p b B (repeatMean k Q) (C * E)) ∧
    (RepeatPlan p A b k 1 → ∀ B E,
      ((∃ Q, (∀ ω, Measurable (Q ω)) ∧ BoundedExactBound p A b B Q E) ↔ ∃ T : Method fun ω => ↥(A ω) × Fin (k ω), (∀ ω, Measurable (T ω)) ∧ BoundedOutcomeBound p b B T E) ∧
      ((∃ w : (ω : Ω) → A ω → ℝ, BoundedExactBound p A b B (weighting w) E) ↔ ∃ v : (ω : Ω) → A ω × Fin (k ω) → ℝ, BoundedOutcomeBound p b B (weighting v) E)) :=
  ⟨fun C hplan Q P hP hQ => weightingRepeatsTransfer p A b k C hp hplan Q P hP hQ,
   fun C hprof hk hC Q B E hQm hQ => weightingRepeatsProfileBounded p A b k C hp hprof hk hC Q B E hQm hQ,
   fun hplan B E => ⟨weightingRepeatsExact p A b k hp hplan B E, weightingRepeatsLinearExact p A b k hp hplan B E⟩⟩

/-- Strict finite-design shrinkage factors for `C > 1` (Corollary 6, eqs. (13)-(14)). -/
theorem finite_design_shrinkage {Ω ι κ : Type} [Fintype Ω] [Fintype ι] [Fintype κ] [DecidableEq ι]
    (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ) (k : Ω → ι → ℕ) (C : ℝ)
    (hp : IsProbVec p) (hL : ∀ ω, (L ω).PosSemidef) (hprof : VectorPrecisionProfile p A B L k (fun n => (n : ℝ)) C)
    (hpos : ∀ ω, ∀ i ∈ A ω, 0 < k ω i) (hC : 1 < C) (Q : VectorMethod (fun ω => ↥(A ω)) κ) (R : ℝ) (hQ : VecSignBound p A B L Q R) :
    (∀ M : ℝ, 0 ≤ R → 0 < M → (∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) → expectation p (fun ω => (B ω *ᵥ y) ⬝ᵥ L ω *ᵥ (B ω *ᵥ y)) ≤ M) →
      let s := M / (M + (C - 1) * R); let T := fun ω y => s • vectorRepeatInterpolate k Q ω y
      (∀ ω, Continuous (T ω)) ∧ VectorRepeatBound p B L T (C * R / (1 + (C - 1) * R / M)) ∧ (0 < R → C * R / (1 + (C - 1) * R / M) < C * R)) ∧
    (Nonempty ι → ∀ a : ℝ, 0 < a → RepeatOmission p A B L a →
      let s := 1 / (1 + (C - 1) * a / Fintype.card ι); let T := fun ω y => s • vectorRepeatInterpolate k Q ω y
      0 < s ∧ s < 1 ∧ (∀ ω, Continuous (T ω)) ∧ VectorRepeatBound p B L T (s * C * R)) :=
  ⟨fun M hR hM hMbound => weightingRepeatsVectorShrinkage p A B L k C hp hL hprof hpos hC Q R M hR hM hQ hMbound,
   fun hne a ha hom => @weightingRepeatsFinite Ω ι κ _ _ _ _ hne p A B L k C a hp hL hprof hpos hC ha hom Q R hQ⟩

/-- Random-count and fixed-count common sign lower bounds (Lemma 7, eq. (15)). -/
theorem random_count_sign_lower_bound {Ω ι : Type} {S : Ω → Type} [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)]
    (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ) (hp : IsProbVec p) (hb : ∀ ω, ∑ i, b ω i = 1) (Q : Method S) :
    (∀ s : ℝ, 0 < s → ∃ P, IsSignLaw P ∧ expectation p (fun ω => s / ((1 + s) * (Fintype.card (S ω) + s))) ≤ outcomeError p J b Q (fun _ => P)) ∧
    (∀ n : ℕ, 0 < n → (∀ ω, Fintype.card (S ω) = n) → ∃ P, IsSignLaw P ∧ 1 / (1 + Real.sqrt n) ^ 2 ≤ outcomeError p J b Q (fun _ => P)) :=
  ⟨fun s hs => by
     obtain ⟨P, hP1, hP2, hlow⟩ := weightingRepeatLowerBayes p J b hp hb s hs Q
     exact ⟨P, ⟨hP1, hP2⟩, hlow⟩,
   fun n hn hcard => by
     obtain ⟨P, hP1, hP2, hlow⟩ := weightingRepeatLowerFixed p J b hp hb n hn hcard Q
     exact ⟨P, ⟨hP1, hP2⟩, hlow⟩⟩

/-- Correlated within-site covariance cap: transfer, exact recovery, and target-envelope / finite-dimension shrinkage (Theorem 9, eqs. (13), (21)-(22)). -/
theorem correlated_transfer_and_shrinkage {Ω ι κ X : Type} [Fintype Ω] [Fintype ι] [Fintype κ] [DecidableEq ι] [MeasurableSpace X]
    (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ) (k : Ω → ι → ℕ) (K : ℕ) (hk : ∀ ω i, k ω i ≤ K) (r : ℝ)
    (hp : IsProbVec p) (hL : ∀ ω, (L ω).PosSemidef) (hpos : ∀ ω, ∀ i ∈ A ω, 0 < k ω i) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (∀ C, 1 ≤ C → VectorPrecisionProfile p A B L k (effectiveCount r) C → ∀ Q R, VecSignBound p A B L Q R →
      ClusterGuarantee (X := X) p hk B L r (vectorRepeatInterpolate k Q) (C * R)) ∧
    (Nonempty X → VectorPrecisionProfile p A B L k (effectiveCount r) 1 → ∀ R : ℝ,
      ((∃ Q, VecCubeBound p A B L Q R) ↔ ∃ T : VectorMethod (fun ω => RepeatSlot (A ω) (k ω)) κ, (∀ ω, Continuous (T ω)) ∧ ClusterGuarantee (X := X) p hk B L r T R) ∧
      ((∃ W : (ω : Ω) → Matrix κ (A ω) ℝ, VecCubeBound p A B L (vectorWeighting W) R) ↔ ∃ V : (ω : Ω) → Matrix κ (RepeatSlot (A ω) (k ω)) ℝ, ClusterGuarantee (X := X) p hk B L r (vectorWeighting V) R)) ∧
    (∀ C, 1 < C → VectorPrecisionProfile p A B L k (effectiveCount r) C → ∀ Q R M, 0 ≤ R → 0 < M → VecSignBound p A B L Q R →
      (∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) → expectation p (fun ω => (B ω *ᵥ y) ⬝ᵥ L ω *ᵥ (B ω *ᵥ y)) ≤ M) →
      let s := M / (M + (C - 1) * R)
      ClusterGuarantee (X := X) p hk B L r (fun ω y => s • vectorRepeatInterpolate k Q ω y) (C * R / (1 + (C - 1) * R / M))) ∧
    (Nonempty ι → ∀ C a, 1 < C → 0 < a → VectorPrecisionProfile p A B L k (effectiveCount r) C → RepeatOmission p A B L a → ∀ Q R, VecSignBound p A B L Q R →
      let s := 1 / (1 + (C - 1) * a / Fintype.card ι); 0 < s ∧ s < 1 ∧ ClusterGuarantee (X := X) p hk B L r (fun ω y => s • vectorRepeatInterpolate k Q ω y) (s * C * R)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C hC hprof Q R hQ P Y m hP
    exact weightingRepeatsDependentVector p A B L k K hk r C hp hL hprof hpos hr hr' hC Q R hQ P Y m (clusterReadings_iff.mp hP)
  · intro hX hprof R
    have h := @weightingRepeatsDependentExact Ω ι κ X _ _ _ _ _ hX p A B L k K hk r hp hL hprof hpos hr hr' R
    refine ⟨?_, ?_⟩
    · refine h.1.trans (exists_congr fun T => and_congr_right fun _ => clusterGuarantee_iff.symm)
    · refine h.2.trans (exists_congr fun V => clusterGuarantee_iff.symm)
  · intro C hC hprof Q R M hR hM hQ hMbound
    dsimp only
    intro P Y m hP
    exact weightingRepeatsDependentVectorShrinkage p A B L k K hk r C hp hL hprof hpos hr hr' hC Q R M hR hM hQ hMbound P Y m (clusterReadings_iff.mp hP)
  · intro hne C a hC ha hprof hom Q R hQ
    obtain ⟨h1, h2, h3⟩ := @weightingRepeatsDependentFinite Ω ι κ X _ _ _ _ _ hne p A B L k K hk r C a hp hL hprof hpos hr hr' hC ha hom Q R hQ
    exact ⟨h1, h2, clusterGuarantee_iff.mpr h3⟩

/-- Correlated exchangeable prefix family, sharpness, and universal criterion (Theorem 9, eqs. (22)-(25)). -/
theorem correlated_prefix_family_and_sharpness :
    (∀ (r η : ℝ) (K : ℕ), 0 ≤ r → r ≤ 1 → 0 < η → η < 1 → ∃ δ : ℝ, 0 < δ ∧ ∃ P S, IsPrefixFamily r η δ K P S) ∧
    (∀ {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ] (a : τ → ℝ) (k : τ → ℕ) (K : ℕ) (r C : ℝ), ValidProfile a k → ∀ hk : ∀ t, k t ≤ K, 0 ≤ r → r ≤ 1 →
      (ProfileFails a k (effectiveCount r) C → ExistsDesign a fun _ p A label => ClusterCounterexample p A (fun ω => k (label ω)) (fun ω => hk (label ω)) r C) ∧
      (ClusterUniversal a k hk r C ↔ ProfilePasses a k (effectiveCount r) C)) := by
  refine ⟨?_, ?_⟩
  · intro r η K hr hr' hη hη'
    obtain ⟨δ, hδ, P, S, hfam⟩ := weightingRepeatsCluster r η K hr hr' hη hη'
    exact ⟨δ, hδ, P, S, isPrefixFamily_iff.mpr hfam⟩
  · intro τ _ _ _ a k K r C hval hk hr hr'
    refine ⟨?_, ?_⟩
    · intro hfail
      obtain ⟨Ω, hΩ, N, hN, p, A, label, hp, hfreq, E, L, hgap, hlin, hQ⟩ :=
        weightingRepeatLowerCluster a k K r C hval.1 hval.2.1 hval.2.2 hk hr hr' hfail
      refine ⟨Ω, hΩ, N, hN, p, A, label, hp, hfreq, E, L, hgap, hlin, fun Q => ?_⟩
      obtain ⟨x, P, hlaw, hlow⟩ := hQ Q
      exact ⟨x, P, isClusterSignLaw_iff.mpr hlaw, hlow⟩
    · rw [clusterUniversal_iff]
      exact weightingRepeatsClusterIff a k K r C hval.1 hval.2.1 hval.2.2 hk hr hr'

/-- Positive definite ordered correlation matrix transfer, target-envelope shrinkage, sharpness, and decaying-product separation (Proposition 10, eqs. (13), (26)-(30)). -/
theorem ordered_matrix_and_decaying_correlation :
    (∀ {Ω ι κ X : Type} [Fintype Ω] [Fintype ι] [Fintype κ] [DecidableEq ι] [MeasurableSpace X]
      (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ) (k : Ω → ι → ℕ) (K : ℕ) (hk : ∀ ω i, k ω i ≤ K) (G : Matrix (Fin K) (Fin K) ℝ) (C : ℝ),
      IsProbVec p → (∀ ω, (L ω).PosSemidef) → VectorPrecisionProfile p A B L k (orderedPrecision G) C → (∀ ω, ∀ i ∈ A ω, 0 < k ω i) →
      G.PosDef → (∀ i, G i i = 1) → 1 ≤ C → ∀ Q R, VecSignBound p A B L Q R →
        ∀ P Y m, OrderedReadings G (ι := ι) (X := X) P Y m → ClusterBound p P (clusterVectorLoss hk B L (vectorScoreInterpolate (orderedScore G) k Q) Y m) (C * R)) ∧
    (∀ {Ω ι κ X : Type} [Fintype Ω] [Fintype ι] [Fintype κ] [DecidableEq ι] [MeasurableSpace X]
      (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ) (k : Ω → ι → ℕ) (K : ℕ) (hk : ∀ ω i, k ω i ≤ K) (G : Matrix (Fin K) (Fin K) ℝ) (C : ℝ),
      IsProbVec p → (∀ ω, (L ω).PosSemidef) → VectorPrecisionProfile p A B L k (orderedPrecision G) C → (∀ ω, ∀ i ∈ A ω, 0 < k ω i) →
      G.PosDef → (∀ i, G i i = 1) → 1 < C → ∀ Q R M, 0 ≤ R → 0 < M → VecSignBound p A B L Q R →
        (∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) → expectation p (fun ω => (B ω *ᵥ y) ⬝ᵥ L ω *ᵥ (B ω *ᵥ y)) ≤ M) →
        let s := M / (M + (C - 1) * R)
        ∀ P Y m, OrderedReadings G (ι := ι) (X := X) P Y m → ClusterBound p P (clusterVectorLoss hk B L (fun ω y => s • vectorScoreInterpolate (orderedScore G) k Q ω y) Y m) (C * R / (1 + (C - 1) * R / M))) ∧
    (∀ {K : ℕ} (G : Matrix (Fin K) (Fin K) ℝ), G.PosDef → (∀ i, G i i = 1) →
      OrderedWitness G (orderedPrecision G) (Option Bool) Set.univ ∧ OrderedLower G (Option Bool) Set.univ ∧ OrderedIff G Set.univ ∧
      ((∀ j, (∑ i, |orderedPredictor G j i|) < 1) → OrderedWitness G (orderedPrecision G) Bool {1, -1} ∧ OrderedLower G Bool {1, -1} ∧ OrderedIff G {1, -1})) ∧
    (∀ (r : ℕ → ℝ) (K : ℕ), (∀ i, i + 1 < K → 0 ≤ r i ∧ r i < 1) → let G := decayingCorrelation r K
      G.PosDef ∧ (∀ i, G i i = 1) ∧ (∀ i, (∑ j, |orderedPredictor G i j|) < 1) ∧ (∀ k (hk : k ≤ K) j, 0 ≤ orderedWeights G hk j) ∧
      (∀ n : ℕ, n + 1 ≤ K → orderedPrecision G (n + 1) = 1 + ∑ j ∈ range n, (1 - r j) / (1 + r j)) ∧ OrderedIff G Set.univ ∧ OrderedIff G {1, -1}) ∧
    (orderedPrecision (decayingCorrelation (fun _ => 1 / 2) 4) 4 = 2 ∧
      ∀ k : ℕ, 0 < k → let a : Unit → ℝ := fun _ => 1 / 2; let n : Unit → ℕ := fun _ => k; let G := decayingCorrelation (fun _ => 1 / 2) k
      (OrderedUniversal G a n (fun _ => le_rfl) Set.univ (fun _ _ => True) 1 ↔ 4 ≤ k) ∧
      (OrderedUniversal G a n (fun _ => le_rfl) {1, -1} (fun _ _ => True) 1 ↔ 4 ≤ k) ∧ ¬ ClusterUniversal a n (fun _ => le_rfl) (1 / 2) 1) := by
  have hdecay : ∀ (r : ℕ → ℝ) (K : ℕ), (∀ i, i + 1 < K → 0 ≤ r i ∧ r i < 1) →
      let G := decayingCorrelation r K
      G.PosDef ∧ (∀ i, G i i = 1) ∧ (∀ i, (∑ j, |orderedPredictor G i j|) < 1) ∧ (∀ k (hk : k ≤ K) j, 0 ≤ orderedWeights G hk j) ∧
      (∀ n : ℕ, n + 1 ≤ K → orderedPrecision G (n + 1) = 1 + ∑ j ∈ range n, (1 - r j) / (1 + r j)) ∧ OrderedIff G Set.univ ∧ OrderedIff G {1, -1} := by
    intro r K hr
    have hR := Decaying.positive r K hr
    have hp := Decaying.predictor_bound r hr
    refine ⟨hR, Decaying.diag r, hp, ?_, fun n hn => (Decaying.weights r hr hn).2,
      orderedIff_of_lib (weightingRepeatsOrderedRealIff _ hR (Decaying.diag r)),
      orderedIff_of_lib (weightingRepeatsOrderedSignIff _ hR (Decaying.diag r) hp)⟩
    intro k hk j
    cases k with
    | zero => exact Fin.elim0 j
    | succ n => exact (Decaying.weights r hr hk).1 j
  refine ⟨?_, ?_, ?_, hdecay, ?_⟩
  · intro Ω ι κ X _ _ _ _ _ p A B L k K hk G C hp hL hprof hpos hG hdiag hC Q R hQ P Y m hP
    exact weightingRepeatsOrderedVector p A B L k K hk G C hp hL hprof hpos hG hdiag hC Q R hQ P Y m (orderedReadings_iff.mp hP)
  · intro Ω ι κ X _ _ _ _ _ p A B L k K hk G C hp hL hprof hpos hG hdiag hC Q R M hR hM hQ hMbound
    dsimp only
    intro P Y m hP
    exact weightingRepeatsOrderedVectorShrinkage p A B L k K hk G C hp hL hprof hpos hG hdiag hC Q R M hR hM hQ hMbound P Y m (orderedReadings_iff.mp hP)
  · intro K G hG hdiag
    exact ⟨orderedWitness_of_lib (weightingRepeatsOrderedTernary G hG hdiag),
      orderedLower_of_lib (weightingRepeatsOrderedRealLower G hG hdiag),
      orderedIff_of_lib (weightingRepeatsOrderedRealIff G hG hdiag),
      fun hpred => ⟨orderedWitness_of_lib (weightingRepeatsOrderedSigns G hG hdiag hpred),
        orderedLower_of_lib (weightingRepeatsOrderedSignLower G hG hdiag hpred),
        orderedIff_of_lib (weightingRepeatsOrderedSignIff G hG hdiag hpred)⟩⟩
  · refine ⟨?_, ?_⟩
    · have hp : orderedPrecision (decayingCorrelation (fun _ => 1 / 2) 4) 4 =
          RepeatedMeasurements.Statistics.Estimation.orderedPrecision
            (RepeatedMeasurements.Statistics.Estimation.decayingCorrelation (fun _ => 1 / 2) 4) 4 := rfl
      rw [hp, (Decaying.weights (fun _ => 1 / 2) (K := 4) (n := 3) (by intros; norm_num) le_rfl).2]
      norm_num [sum_range_succ]
    · intro k hk
      obtain ⟨_, _, _, _, _, hreal, hsign⟩ := hdecay (fun _ => 1 / 2) k (by intros; norm_num)
      refine ⟨half_ordered k hk _ hreal, half_ordered k hk _ hsign, ?_⟩
      rw [clusterUniversal_iff]
      have he := weightingRepeatsClusterIff (fun _ : Unit => 1 / 2) (fun _ => k) k (1 / 2) 1
        (by intros; norm_num) (by norm_num) (fun _ => hk) (fun _ => le_rfl) (by norm_num) (by norm_num)
      rw [he]
      change ¬ ProfilePasses (fun _ : Unit => (1 : ℝ) / 2) (fun _ => 0)
        (fun _ => effectiveCount (1 / 2) k) 1
      rw [half_guard, not_le, effectiveCount]
      have hn : 0 ≤ (k : ℝ) := by positivity
      rw [div_lt_iff₀ (by linarith : 0 < 1 + ((k : ℝ) - 1) * (1 / 2))]
      linarith

end Proofs

end RepeatedMeasurements.Main
