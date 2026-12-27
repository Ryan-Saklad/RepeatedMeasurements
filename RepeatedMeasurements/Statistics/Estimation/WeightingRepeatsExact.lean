module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsProfile
import Mathlib.Tactic

@[expose] public section

/-! # Equality of attainable risk bounds at the repeat threshold -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] {p : Ω → ℝ} {A : Ω → Finset ι}
    {b : Ω → ι → ℝ} {k : Ω → ℕ}

omit [Fintype ι] in
/-- Uniform coverage yields exact recovery at or above the threshold.
The product form includes zero coverage with just one reading. -/
theorem RepeatCoverage.recovery [DecidableEq ι] {ρ : ℝ} {m : ℕ}
    (h : RepeatCoverage p A b ρ) (hp : IsProbVec p) (hρ : 0 ≤ ρ)
    (hm : 0 < m) (hc : 1 ≤ m * (1 - ρ)) : RepeatPlan p A b (fun _ => m) 1 :=
  h.plan hp hρ (fun _ => hm) le_rfl fun _ => by simpa using hc

omit [Fintype Ω] [Fintype ι] in
theorem measurable_repeatMean (k : Ω → ℕ) {Q : Method fun ω => ↥(A ω)}
    (hQ : ∀ ω, Measurable (Q ω)) (ω : Ω) : Measurable (repeatMean k Q ω) := by
  unfold repeatMean expectation
  fun_prop

/-- Restricting the outcome comparison to point masses gives its exact
counterpart by copying the same number to all its slots. -/
theorem samplingError_diagonal {T : Method fun ω => ↥(A ω) × Fin (k ω)}
    {B : ι → ℝ} {E : ℝ}
    (h : ∀ P : ι → Measure ℝ, (∀ i, IsProbabilityMeasure (P i) ∧ ∀ᵐ t ∂P i, |t| ≤ B i) →
      outcomeError p (fun _ l => (l.1 : ι)) b T P ≤ E)
    (x : ι → ℝ) (hx : ∀ i, |x i| ≤ B i) :
    samplingError p A b (fun ω y => T ω fun l => y l.1) x ≤ E := by
  have he := h (fun i => Measure.dirac (x i)) fun i =>
    ⟨inferInstance, by simpa using hx i⟩
  rw [outcomeError_dirac] at he
  exact he

theorem weightingRepeatsExact : WeightingRepeatsExact := by
  intro Ω ι _ _ p A b k hp h B E
  constructor
  · rintro ⟨Q, hm, he⟩
    refine ⟨repeatMean k Q, measurable_repeatMean k hm, fun P hP => ?_⟩
    have prob (i : ι) := (hP i).1
    simpa only [one_mul] using h.transfer_bounded hp hm he (P := P) fun i => (hP i).2
  · rintro ⟨T, hm, he⟩
    refine ⟨fun ω y => T ω fun l => y l.1, fun ω => ?_, samplingError_diagonal he⟩
    exact (hm ω).comp (Measurable.of_eval fun _ => measurable_pi_apply _)

omit [Fintype Ω] [Fintype ι] in
/-- Repeating a weighting splits each original coefficient equally
between the independent records. -/
theorem repeatMean_weighting (k : Ω → ℕ) (w : (ω : Ω) → A ω → ℝ) :
    repeatMean k (weighting w) = weighting (fun ω l => (1 / (k ω : ℝ)) * w ω l.1) := by
  funext ω y
  simp only [repeatMean, expectation, uniformVec_apply, Fintype.card_fin, weighting, Fintype.sum_prod_type, mul_sum, mul_assoc]
  rw [sum_comm]

theorem weightingRepeatsLinearExact : WeightingRepeatsLinearExact := by
  intro Ω ι _ _ p A b k hp h B E
  constructor
  · rintro ⟨w, he⟩
    have hm (ω) : Measurable (weighting w ω) := by unfold weighting; fun_prop
    refine ⟨fun ω l => (1 / (k ω : ℝ)) * w ω l.1, fun P hP => ?_⟩
    have prob (i : ι) := (hP i).1
    simpa only [one_mul, repeatMean_weighting] using
      h.transfer_bounded hp hm he (P := P) fun i => (hP i).2
  · rintro ⟨v, he⟩
    let w (ω : Ω) (j : A ω) := ∑ s : Fin (k ω), v ω (j, s)
    have hw : weighting w = fun ω y => weighting v ω (fun l => y l.1) := by
      funext ω y
      simp only [w, weighting, Fintype.sum_prod_type, sum_mul]
    refine ⟨w, ?_⟩
    rw [hw]
    exact samplingError_diagonal he

end

end RepeatedMeasurements.Statistics.Estimation
