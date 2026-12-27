module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsClassStatement
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsHeterogeneous
import Mathlib.Tactic

@[expose] public section

/-! # Closure of the weighting class and recovery from binary laws -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

open RepeatAnalysis

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] {p : Ω → ℝ}
    {A : Ω → Finset ι} {b : Ω → ι → ℝ} {k : Ω → ι → ℕ}

omit [Fintype Ω] [Fintype ι] in
/-- Interpolating a linear rule at the site means splits the weight of
each selected site equally between its own observations. -/
theorem repeatInterpolate_weighting (k : Ω → ι → ℕ) (w : (ω : Ω) → A ω → ℝ) :
    repeatInterpolate k (weighting w) =
      weighting (fun ω l => w ω l.1 * uniformVec (Fin (k ω l.1)) l.2) := by
  funext ω y
  unfold repeatInterpolate weighting
  rw [interpolate_linear, Fintype.sum_sigma]
  simp only [expectation, mul_sum, mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem signs_mem_unit_moments {P : ι → Measure ℝ}
    (hP : ∀ i, IsProbabilityMeasure (P i) ∧ P i {1, -1} = 1) :
    P ∈ outcomeLawsBelow {fun _ => 1} := by
  have hp (i : ι) := (hP i).1
  have he (i : ι) : (fun t : ℝ => t ^ 2) =ᵐ[P i] (fun _ => 1) := by
    filter_upwards [RepeatPlan.abs_one_of_signs (hP i).2] with t ht
    exact (sq_abs t).symm.trans (by simp [ht])
  exact ⟨fun i => ⟨hp i, (integrable_const _).congr (he i).symm⟩,
    _, rfl, fun i => (integral_congr_ae (he i)).trans_le (by simp)⟩

theorem weightingRepeatsLinearSigns : WeightingRepeatsLinearSigns := by
  intro Ω ι _ _ _ p A b k hp h hk E
  constructor
  · rintro ⟨w, he⟩
    have hr := (weightingRepeatsHeterogeneous p A b k 1 hp h hk le_rfl (weighting w) E he).2
    rw [repeatInterpolate_weighting] at hr
    exact ⟨_, fun P hP => ⟨(hr P hP).1, (hr P hP).2.trans_eq (one_mul E)⟩⟩
  · rintro ⟨v, hv⟩
    let w (ω : Ω) (j : A ω) := ∑ r, v ω ⟨j, r⟩
    refine ⟨w, ?_⟩
    intro x hx
    have hp' : ∀ i, IsProbabilityMeasure (Measure.dirac (x i)) ∧
        Measure.dirac (x i) {1, -1} = 1 := fun i => ⟨inferInstance, dirac_signs (hx i)⟩
    have he := (hv _ (signs_mem_unit_moments hp')).2
    rw [outcomeError_dirac] at he
    simpa only [samplingError, weighting, w, Fintype.sum_sigma, sum_mul] using he

theorem weightingRepeatsBinaryExact : WeightingRepeatsBinaryExact := by
  intro Ω ι _ _ _ p A b k hp h hk E
  have he := weightingRepeatsHeterogeneousExact p A b k hp h hk E
  constructor
  · intro hq
    obtain ⟨T, _, hT⟩ := he.mp hq
    exact ⟨T, fun P hP => (hT P (signs_mem_unit_moments hP)).2⟩
  · rintro ⟨T, hT⟩
    let Q : Method (fun ω => ↥(A ω)) := fun ω y => T ω (fun l => y l.1)
    have hs (x : ι → ℝ) (hx : ∀ i, |x i| = 1) : samplingError p A b Q x ≤ E := by
      have ha := hT (fun i => Measure.dirac (x i)) fun i =>
        ⟨inferInstance, dirac_signs (hx i)⟩
      rw [outcomeError_dirac] at ha
      exact ha
    have hr := weightingRepeatsHeterogeneous p A b k 1 hp h hk le_rfl Q E hs
    exact he.mpr ⟨repeatInterpolate k Q, hr.1, fun P hP =>
      ⟨(hr.2 P hP).1, (hr.2 P hP).2.trans_eq (one_mul E)⟩⟩

end

end RepeatedMeasurements.Statistics.Estimation
