module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsTransfer
import Mathlib.Tactic

@[expose] public section

/-! # Pointwise guarantees for bounded independent readings -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

namespace RepeatPlan

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] {p : Ω → ℝ} {A : Ω → Finset ι}
    {b : Ω → ι → ℝ} {P : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (P i)]
    {Q : Method fun ω => ↥(A ω)} {k : Ω → ℕ} {C E : ℝ}

/-- A uniform exact risk bound forces square integrability on every
positive-probability draw. This avoids imposing a separate bound on Q. -/
theorem method_lp (hp : IsProbVec p) (hm : ∀ ω, Measurable (Q ω))
    (hM : ∀ i, MemLp (fun t => t) 2 (P i))
    (hs : ∀ᵐ y ∂Measure.pi P, samplingError p A b Q y ≤ E)
    (ω : Ω) (hw : 0 < p ω) :
    MemLp (fun y : ι → ℝ => Q ω (fun j => y j)) 2 (Measure.pi P) := by
  let Y (y : ι → ℝ) := Q ω (fun j => y j)
  let T (y : ι → ℝ) := ∑ i, b ω i * y i
  have hY : Measurable Y := (hm ω).comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hT : MemLp T 2 (Measure.pi P) := target_lp hM (b ω)
  have hL : MemLp (fun y => Y y - T y) 2 (Measure.pi P) := by
    apply (memLp_two_iff_integrable_sq (hY.aestronglyMeasurable.sub hT.aestronglyMeasurable)).mpr
    have hf : Measurable T := by unfold T; fun_prop
    apply Integrable.of_bound (((hY.sub hf).pow_const 2).aestronglyMeasurable) (E / p ω)
    filter_upwards [hs] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), le_div_iff₀ hw, mul_comm]
    let L (w : Ω) := p w * (Q w (fun j => y j) - ∑ i, b w i * y i) ^ 2
    exact (single_le_sum (f := L) (fun w _ => mul_nonneg (hp.nonneg w) (sq_nonneg _))
      (mem_univ ω)).trans hy
  have he : (fun y => Y y - T y) + T = Y := by ext; simp
  change MemLp Y 2 (Measure.pi P)
  rw [← he]
  exact hL.add hT

/-- The exact bound is needed only at the realized full records. -/
theorem transfer_ae (h : RepeatPlan p A b k C) (hp : IsProbVec p)
    (hm : ∀ ω, Measurable (Q ω)) (hP : ∀ i, Integrable (fun t => t ^ 2) (P i))
    (hs : ∀ᵐ y ∂Measure.pi P, samplingError p A b Q y ≤ E) :
    outcomeError p (fun _ l => (l.1 : ι)) b (repeatMean k Q) P ≤ C * E := by
  have hM (i : ι) : MemLp (fun t => t) 2 (P i) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr (hP i)
  have hQ := method_lp hp hm hM hs
  refine (weightingRepeatsTransfer p A b k C hp h Q P (fun i => ⟨inferInstance, hP i⟩)
    (fun ω hw => ⟨hm ω, hQ ω hw⟩)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans h.1)
  have hi := (sampling_integral hp b hM hQ).1
  exact (integral_mono_ae hi (integrable_const E) hs).trans_eq (by simp)

/-- Bounded laws allow arbitrary, draw-dependent repeat counts satisfying
the plan. A coordinate can even be fixed by setting its bound to zero. -/
theorem transfer_bounded (h : RepeatPlan p A b k C) (hp : IsProbVec p)
    (hm : ∀ ω, Measurable (Q ω)) {B : ι → ℝ}
    (hs : ∀ y : ι → ℝ, (∀ i, |y i| ≤ B i) → samplingError p A b Q y ≤ E)
    (hP : ∀ i, ∀ᵐ t ∂P i, |t| ≤ B i) :
    outcomeError p (fun _ l => (l.1 : ι)) b (repeatMean k Q) P ≤ C * E := by
  have hM (i : ι) : MemLp (fun t => t) 2 (P i) := .of_bound (by fun_prop) (B i) (hP i)
  have box : ∀ᵐ y ∂Measure.pi P, ∀ i, |y i| ≤ B i :=
    ae_all_iff.2 fun i => (measurePreserving_eval P i).quasiMeasurePreserving.ae (hP i)
  exact h.transfer_ae hp hm (fun i => (hM i).integrable_sq) (box.mono hs)

end RepeatPlan

theorem weightingRepeatsBounded : WeightingRepeatsBounded := by
  intro Ω ι _ _ _ p A b ρ k C hp hc hρ hk hC he Q B E hm hs P hP
  have prob (i : ι) := (hP i).1
  exact (hc.plan hp hρ (fun _ => hk) hC fun _ => he).transfer_bounded hp hm hs
    (fun i => (hP i).2)

end

end RepeatedMeasurements.Statistics.Estimation
