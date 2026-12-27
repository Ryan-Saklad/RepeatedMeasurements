module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsHeterogeneousStatement

@[expose] public section

/-! # Multivariate targets with unequal counts and semidefinite loss -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory Matrix
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

/-- The squared length of a target column in the draw's loss. -/
def repeatColumnMass {ι κ : Type*} [Fintype κ]
    (B : Matrix κ ι ℝ) (L : Matrix κ κ ℝ) (i : ι) : ℝ :=
  (fun j => B j i) ⬝ᵥ L *ᵥ (fun j => B j i)

/-- The count condition is weighted by the diagonal of the induced
quadratic form on the inputs. No inverse of the loss matrix is needed. -/
def VectorRepeatProfile {Ω ι κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq ι]
    (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
    (k : Ω → ι → ℕ) (C : ℝ) : Prop :=
  ∀ i, let w := fun ω => repeatColumnMass (B ω) (L ω) i
       (∀ ω, 0 < p ω → i ∈ A ω → w ω ≠ 0 → 1 < C * k ω i) ∧
       expectation p (fun ω => if i ∈ A ω then w ω / (C * k ω i - 1) else 0) ≤
       expectation p (fun ω => if i ∈ A ω then 0 else w ω)

/-- Apply the common interpolation weights to every output component. -/
def vectorRepeatInterpolate {Ω ι κ : Type*} [DecidableEq ι] {A : Ω → Finset ι}
    (k : Ω → ι → ℕ) (Q : VectorMethod (fun ω => ↥(A ω)) κ) :
    VectorMethod (fun ω => RepeatSlot (A ω) (k ω)) κ :=
  fun ω y j => repeatInterpolate (A := A) k (fun w x => Q w x j) ω y

end

/-- Finiteness of the loss integrals, including draws of zero probability. -/
def IntegrableVectorOutcomeLoss {Ω ι κ : Type*} {S : Ω → Type*} [Fintype ι]
    [∀ ω, Fintype (S ω)] [Fintype κ] (J : (ω : Ω) → S ω → ι)
    (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
    (Q : VectorMethod S κ) (P : ι → Measure ℝ) : Prop :=
  ∀ ω, Integrable (fun y =>
    let e := Q ω y - B ω *ᵥ (fun i => ∫ t, t ∂P i)
    e ⬝ᵥ L ω *ᵥ e) (Measure.pi fun j => P (J ω j))

/-- Any exact rule for vector targets is tested on signs. A single
interpolating method has the stated guarantee for all admissible laws. -/
def WeightingRepeatsVector : Prop :=
  ∀ {Ω ι κ : Type*} [Fintype Ω] [Fintype ι] [Fintype κ] [DecidableEq ι]
      (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
      (k : Ω → ι → ℕ) (C : ℝ),
    IsProbVec p → (∀ ω, (L ω).PosSemidef) → VectorRepeatProfile p A B L k C →
    (∀ ω, ∀ i ∈ A ω, 0 < k ω i) → 1 ≤ C →
    ∀ (Q : VectorMethod (fun ω => ↥(A ω)) κ) (R : ℝ),
      (∀ y : ι → ℝ, (∀ i, |y i| = 1) → vectorSamplingError p A B L Q y ≤ R) →
      let T := vectorRepeatInterpolate k Q
      (∀ ω, Continuous (T ω)) ∧
      ∀ P ∈ outcomeLawsBelow {fun _ : ι => 1},
        IntegrableVectorOutcomeLoss (fun _ l => (l.1 : ι)) B L T P ∧
        vectorOutcomeError p (fun _ l => (l.1 : ι)) B L T P ≤ C * R

/-- The same strict reduction holds for quadratic loss. M can be any
positive bound on the expected squared length of the target on the cube. -/
def WeightingRepeatsVectorShrinkage : Prop :=
  ∀ {Ω ι κ : Type*} [Fintype Ω] [Fintype ι] [Fintype κ] [DecidableEq ι]
      (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
      (k : Ω → ι → ℕ) (C : ℝ),
    IsProbVec p → (∀ ω, (L ω).PosSemidef) → VectorRepeatProfile p A B L k C →
    (∀ ω, ∀ i ∈ A ω, 0 < k ω i) → 1 < C →
    ∀ (Q : VectorMethod (fun ω => ↥(A ω)) κ) (R M : ℝ), 0 ≤ R → 0 < M →
      (∀ y : ι → ℝ, (∀ i, |y i| = 1) → vectorSamplingError p A B L Q y ≤ R) →
      (∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) →
        expectation p (fun ω => (B ω *ᵥ y) ⬝ᵥ L ω *ᵥ (B ω *ᵥ y)) ≤ M) →
      let s := M / (M + (C - 1) * R)
      let T := fun ω y => s • vectorRepeatInterpolate k Q ω y
      (∀ ω, Continuous (T ω)) ∧
      (∀ P ∈ outcomeLawsBelow {fun _ : ι => 1},
        IntegrableVectorOutcomeLoss (fun _ l => (l.1 : ι)) B L T P ∧
        vectorOutcomeError p (fun _ l => (l.1 : ι)) B L T P ≤ C * R / (1 + (C - 1) * R / M)) ∧
      (0 < R → C * R / (1 + (C - 1) * R / M) < C * R)

/-- At factor one, both classes have the same attainable risk bounds
under exact values in the cube and repeated independent outcomes. -/
def WeightingRepeatsVectorExact : Prop :=
  ∀ {Ω ι κ : Type*} [Fintype Ω] [Fintype ι] [Fintype κ] [DecidableEq ι]
      (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
      (k : Ω → ι → ℕ),
    IsProbVec p → (∀ ω, (L ω).PosSemidef) → VectorRepeatProfile p A B L k 1 →
    (∀ ω, ∀ i ∈ A ω, 0 < k ω i) → ∀ R : ℝ,
    ((∃ Q : VectorMethod (fun ω => ↥(A ω)) κ,
      ∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) → vectorSamplingError p A B L Q y ≤ R) ↔
     (∃ T : VectorMethod (fun ω => RepeatSlot (A ω) (k ω)) κ, (∀ ω, Continuous (T ω)) ∧
      ∀ P ∈ outcomeLawsBelow {fun _ : ι => 1},
        IntegrableVectorOutcomeLoss (fun _ l => (l.1 : ι)) B L T P ∧
        vectorOutcomeError p (fun _ l => (l.1 : ι)) B L T P ≤ R)) ∧
    ((∃ W : (ω : Ω) → Matrix κ (A ω) ℝ, ∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) →
        vectorSamplingError p A B L (vectorWeighting W) y ≤ R) ↔
     (∃ V : (ω : Ω) → Matrix κ (RepeatSlot (A ω) (k ω)) ℝ,
      ∀ P ∈ outcomeLawsBelow {fun _ : ι => 1},
        IntegrableVectorOutcomeLoss (fun _ l => (l.1 : ι)) B L (vectorWeighting V) P ∧
        vectorOutcomeError p (fun _ l => (l.1 : ι)) B L (vectorWeighting V) P ≤ R))

end RepeatedMeasurements.Statistics.Estimation
