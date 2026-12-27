module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsFiniteStatement
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsMissed
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

@[expose] public section

/-! # Omitted target mass and the target's mean square -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

open Matrix

namespace RepeatDirections

variable {Ω ι κ : Type*} [Fintype Ω] [Fintype ι] [Fintype κ] [DecidableEq ι]
    {p : Ω → ℝ} {A : Ω → Finset ι} {k : Ω → ι → ℕ} {C : ℝ}
    {B : Ω → Matrix κ ι ℝ} {L U : Ω → Matrix κ κ ℝ}

/-- The expected squared lengths of all missed target columns form an
exact-experiment lower bound against every sign rule. -/
theorem missed_le (hp : ∀ ω, 0 ≤ p ω) (hL : ∀ ω, (L ω).PosSemidef)
    (Q : VectorMethod (fun ω => ↥(A ω)) κ) {R : ℝ}
    (he : ∀ x : ι → ℝ, (∀ i, |x i| = 1) → vectorSamplingError p A B L Q x ≤ R) :
    expectation p (fun ω => ∑ i, if i ∈ A ω then 0 else repeatColumnMass (B ω) (L ω) i) ≤ R := by
  obtain ⟨U, hU⟩ := factors hL
  refine Eq.trans_le ?_ (RepeatAnalysis.missed_le (fun z : Ω × κ => hp z.1) (project U Q)
    (fun y hy => (sampling p B hU Q y).trans_le (he y hy)))
  simp only [expectation, Fintype.sum_prod_type, ← mul_sum]
  refine sum_congr rfl fun ω _ => congrArg (p ω * ·) ?_
  conv_rhs => rw [sum_comm]
  simp only [column B hU, sum_ite_irrel, sum_const_zero]

omit [DecidableEq ι] in
/-- Cauchy--Schwarz bounds target size by dimension times column mass. -/
theorem target_le (hp : ∀ ω, 0 ≤ p ω) (hL : ∀ ω, (L ω).PosSemidef)
    (B : Ω → Matrix κ ι ℝ) (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    expectation p (fun ω => (B ω *ᵥ x) ⬝ᵥ L ω *ᵥ (B ω *ᵥ x)) ≤
      Fintype.card ι * expectation p (fun ω => ∑ i, repeatColumnMass (B ω) (L ω) i) := by
  obtain ⟨U, hU⟩ := factors hL
  rw [← expectation_const_mul]
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hp ω)
  dsimp only
  rw [quadratic hU, mulVec_mulVec]
  simp only [column B hU]
  conv_rhs => rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro j _
  let z (i : ι) := (U ω * B ω) j i * x i
  refine (sq_sum_le_card_mul_sum_sq (s := univ) (f := z)).trans ?_
  rw [card_univ]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
  rw [show z i = (U ω * B ω) j i * x i from rfl, mul_pow]
  apply mul_le_of_le_one_right (sq_nonneg _)
  exact (sq_abs _).symm.trans_le (by nlinarith [hx i, abs_nonneg (x i)])

end RepeatDirections
end

end RepeatedMeasurements.Statistics.Estimation
