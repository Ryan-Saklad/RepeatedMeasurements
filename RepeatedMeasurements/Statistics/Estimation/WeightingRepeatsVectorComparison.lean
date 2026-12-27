module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsDirections
import Mathlib.Tactic

@[expose] public section

/-! # Summing the scalar comparisons under a common outcome law -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

open Matrix

namespace RepeatDirections

variable {Ω ι κ : Type*} [Fintype Ω] [Fintype ι] [Fintype κ] [DecidableEq ι]
    {p : Ω → ℝ} {A : Ω → Finset ι} {k : Ω → ι → ℕ} {C : ℝ}
    {B : Ω → Matrix κ ι ℝ} {L U : Ω → Matrix κ κ ℝ}

omit [DecidableEq ι] in
theorem outcome {S : Ω → Type*} [∀ ω, Fintype (S ω)]
    (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (B : Ω → Matrix κ ι ℝ)
    (hU : ∀ ω, L ω = (U ω)ᵀ * U ω) (Q : VectorMethod S κ) (P : ι → Measure ℝ)
    (hi : IntegrableOutcomeLoss (fun z : Ω × κ => J z.1)
      (fun z => (U z.1 * B z.1) z.2) (project U Q) P) :
    IntegrableVectorOutcomeLoss J B L Q P ∧
    vectorOutcomeError p J B L Q P =
      outcomeError (fun z : Ω × κ => p z.1) (fun z => J z.1)
        (fun z => (U z.1 * B z.1) z.2) (project U Q) P := by
  let m (i : ι) := ∫ t, t ∂P i
  let D (ω : Ω) (j : κ) (y : S ω → ℝ) :=
    ((U ω *ᵥ Q ω y) j - ((U ω * B ω) *ᵥ m) j) ^ 2
  let μ (ω : Ω) := Measure.pi fun i => P (J ω i)
  have hd (ω : Ω) (j : κ) (_ : j ∈ univ) : Integrable (D ω j) (μ ω) := hi (ω, j)
  constructor
  · intro ω
    simp only [quadratic hU]
    simp only [mulVec_sub, mulVec_mulVec, Pi.sub_apply]
    exact integrable_finsetSum _ (hd ω)
  · simp only [vectorOutcomeError, quadratic hU, outcomeError, expectation,
      Fintype.sum_prod_type, ← mul_sum]
    simp only [mulVec_sub, mulVec_mulVec, Pi.sub_apply]
    exact sum_congr rfl fun ω _ => congrArg (p ω * ·) (integral_finsetSum _ (hd ω))

/-- One comparison law suffices for all components of the loss, all
target columns and all draws. No union bound over directions is used. -/
theorem scaled {s η E : ℝ} (hp : ∀ ω, 0 ≤ p ω) (hL : ∀ ω, (L ω).PosSemidef)
    (h : VectorRepeatProfile p A B L k C)
    (hk : ∀ ω, ∀ i ∈ A ω, 0 < k ω i) (hC : 1 ≤ C)
    (Q : VectorMethod (fun ω => ↥(A ω)) κ)
    (he : ∀ y : ι → ℝ, (∀ i, |y i| = 1) → vectorSamplingError p A B L Q y ≤ E)
    (h0 : ∀ x t : ℝ, (s * x + (s - 1) * t) ^ 2 ≤ s ^ 2 * C * x ^ 2 + η * t ^ 2)
    {P : ι → Measure ℝ} (hP : P ∈ outcomeLawsBelow {fun _ => 1}) :
    let m := fun i => ∫ t, t ∂P i
    let T := fun ω y => s • vectorRepeatInterpolate k Q ω y
    IntegrableVectorOutcomeLoss (fun _ l => (l.1 : ι)) B L T P ∧
      vectorOutcomeError p (fun _ l => (l.1 : ι)) B L T P ≤
        s ^ 2 * C * E + η * expectation p (fun ω => (B ω *ᵥ m) ⬝ᵥ L ω *ᵥ (B ω *ᵥ m)) := by
  obtain ⟨U, hU⟩ := factors hL
  have hs := RepeatAnalysis.scaled_transfer (fun z : Ω × κ => hp z.1)
    (profile hU h) (fun z => hk z.1) hC (project U Q)
    (fun y hy => (sampling p B hU Q y).trans_le (he y hy)) h0 hP
  dsimp only at hs
  rw [interpolation U k Q s, target p B hU] at hs
  have row := outcome p (fun ω (l : RepeatSlot (A ω) (k ω)) => (l.1 : ι))
    B hU (fun ω y => s • vectorRepeatInterpolate k Q ω y) P hs.1
  exact ⟨row.1, row.2.trans_le hs.2⟩

end RepeatDirections
end

end RepeatedMeasurements.Statistics.Estimation
