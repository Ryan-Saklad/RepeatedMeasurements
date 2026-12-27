module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsBounded
import Mathlib.Tactic

@[expose] public section

/-! # Sign records require no regularity of the estimator -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

namespace RepeatPlan

open RepeatedMeasurements.Foundations.Choice (boolSign)

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] {p : Ω → ℝ} {A : Ω → Finset ι}
    {b : Ω → ι → ℝ} {P : ι → Measure ℝ} {Q : Method fun ω => ↥(A ω)}
    {k : Ω → ℕ} {C E : ℝ}

/-- A measurable extension of the values at signs. -/
private def signExtension {S : Type*} (q : (S → ℝ) → ℝ) (y : S → ℝ) : ℝ :=
  q fun i => boolSign (decide (0 < y i))

private theorem signExtension_measurable {S : Type*} [Fintype S] (q : (S → ℝ) → ℝ) :
    Measurable (signExtension q) := by
  have hm : Measurable fun t : ℝ => decide (0 < t) :=
    measurable_to_bool (by
      simpa [Set.preimage] using measurableSet_lt measurable_const measurable_id)
  have hq : Measurable (fun u : S → Bool => q fun i => boolSign (u i)) := .of_discrete
  exact hq.comp (Measurable.of_eval fun i => hm.comp (measurable_pi_apply i))

private theorem signExtension_eq {S : Type*} (q : (S → ℝ) → ℝ)
    (y : S → ℝ) (hy : ∀ i, |y i| = 1) : signExtension q y = q y := by
  unfold signExtension
  apply congrArg q
  funext i
  rcases eq_or_eq_neg_of_abs_eq (hy i) with he | he <;> norm_num [he]

theorem abs_one_of_signs {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : μ {1, -1} = 1) : ∀ᵐ t ∂μ, |t| = 1 := by
  have hmem : ({1, -1} : Set ℝ) ∈ ae μ :=
    (mem_ae_iff_prob_eq_one (Set.toFinite _).measurableSet).2 h
  filter_upwards [hmem] with t ht
  rcases ht with rfl | rfl <;> norm_num

/-- Compare the original method on independent signs with its worst sign
population. The measurable extension is used only to establish the identity. -/
theorem transfer_signs (h : RepeatPlan p A b k C) (hp : IsProbVec p)
    (hs : ∀ y : ι → ℝ, (∀ i, |y i| = 1) → samplingError p A b Q y ≤ E)
    (hP : ∀ i, IsProbabilityMeasure (P i) ∧ P i {1, -1} = 1) :
    outcomeError p (fun _ l => (l.1 : ι)) b (repeatMean k Q) P ≤ C * E := by
  classical
  have prob (i : ι) := (hP i).1
  let R : Method (fun ω => ↥(A ω)) := fun ω => signExtension (Q ω)
  have he : outcomeError p (fun _ l => (l.1 : ι)) b (repeatMean k Q) P =
      outcomeError p (fun _ l => (l.1 : ι)) b (repeatMean k R) P := by
    rw [outcomeError_of_signs _ _ _ _ hP, outcomeError_of_signs _ _ _ _ hP]
    refine sum_congr rfl fun ω _ => congrArg (p ω * ·) ?_
    refine sum_congr rfl fun σ _ => congrArg (_ * ·) ?_
    have hv (s : Fin (k ω)) :
        R ω (fun j => boolSign (σ (j, s))) = Q ω (fun j => boolSign (σ (j, s))) := by
      apply signExtension_eq
      intro j
      cases σ (j, s) <;> norm_num
    simp only [repeatMean, hv]
  have hsign (i : ι) := abs_one_of_signs (hP i).2
  have hM (i : ι) : MemLp (fun t => t) 2 (P i) :=
    .of_bound (by fun_prop) 1 ((hsign i).mono fun _ h' => h'.le)
  have hall : ∀ᵐ y ∂Measure.pi P, ∀ i, |y i| = 1 :=
    ae_all_iff.2 fun i => (measurePreserving_eval P i).quasiMeasurePreserving.ae (hsign i)
  rw [he]
  apply h.transfer_ae hp (fun ω => signExtension_measurable _) (fun i => (hM i).integrable_sq)
  filter_upwards [hall] with y hy
  have hv (ω) : signExtension (Q ω) (fun j => y j) = Q ω (fun j => y j) :=
    signExtension_eq _ _ fun j => hy j
  simpa only [samplingError, hv] using hs y hy

end RepeatPlan

theorem weightingRepeatsSigns : WeightingRepeatsSigns := by
  intro Ω ι _ _ _ p A b ρ k C hp hc hρ hk hC he Q E hs P hP
  exact (hc.plan hp hρ (fun _ => hk) hC fun _ => he).transfer_signs hp hs hP

end

end RepeatedMeasurements.Statistics.Estimation
