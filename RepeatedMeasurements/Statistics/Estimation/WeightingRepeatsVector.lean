module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsVectorComparison
import RepeatedMeasurements.Foundations.Probability.ProductBlocks
import Mathlib.Tactic

@[expose] public section

/-! # Joint transfer for vector targets and quadratic losses -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

open Matrix RepeatAnalysis RepeatDirections

variable {Ω ι κ : Type*} [Fintype Ω] [Fintype ι] [Fintype κ] [DecidableEq ι]
    {p : Ω → ℝ} {A : Ω → Finset ι} {k : Ω → ι → ℕ} {C : ℝ}
    {B : Ω → Matrix κ ι ℝ} {L : Ω → Matrix κ κ ℝ}

omit [Fintype Ω] [Fintype ι] [Fintype κ] in
theorem continuous_vectorRepeatInterpolate (Q : VectorMethod (fun ω => ↥(A ω)) κ) (ω : Ω) :
    Continuous (vectorRepeatInterpolate k Q ω) :=
  continuous_pi fun j => continuous_repeated (k := k ω) fun y => Q ω y j

omit [Fintype Ω] [Fintype ι] [Fintype κ] in
/-- Each column of an exact weighting is split equally among the
corresponding observations. The multiplicative output scale preserves
linearity. -/
theorem vectorRepeatInterpolate_weighting (k : Ω → ι → ℕ) (s : ℝ)
    (W : (ω : Ω) → Matrix κ (A ω) ℝ) :
    (fun ω y => s • vectorRepeatInterpolate k (vectorWeighting W) ω y) =
      vectorWeighting (fun ω => Matrix.of fun j (l : RepeatSlot (A ω) (k ω)) =>
        s * (W ω j l.1 * uniformVec (Fin (k ω l.1)) l.2)) := by
  funext ω y j
  change s * repeatInterpolate k (weighting fun w => W w j) ω y = _
  rw [repeatInterpolate_weighting]
  simp only [vectorWeighting, weighting, mulVec, dotProduct, Matrix.of_apply, mul_sum, mul_assoc]

/-- Scalarize each squared loss, retaining the same draw law on all
output coordinates and the same adversary for the whole sum. -/
theorem weightingRepeatsVector : WeightingRepeatsVector := by
  intro Ω ι κ _ _ _ _ p A B L k C hp hL h hk hC Q R he
  refine ⟨continuous_vectorRepeatInterpolate Q, ?_⟩
  intro P hP
  have h0 (x t : ℝ) : ((1 : ℝ) * x + (1 - 1) * t) ^ 2 ≤ 1 ^ 2 * C * x ^ 2 + 0 * t ^ 2 := by
    simpa using le_mul_of_one_le_left (sq_nonneg x) hC
  simpa only [one_smul, one_mul, one_pow, zero_mul, add_zero] using
    scaled hp.nonneg hL h hk hC Q he h0 hP

theorem weightingRepeatsVectorShrinkage : WeightingRepeatsVectorShrinkage := by
  intro Ω ι κ _ _ _ _ p A B L k C hp hL h hk hC Q R M hR hM he hm
  let s := M / (M + (C - 1) * R)
  have hc : 0 < C := zero_lt_one.trans hC
  have hd : 0 < C - 1 := sub_pos.mpr hC
  refine ⟨fun ω => (continuous_vectorRepeatInterpolate (k := k) Q ω).const_smul s, ?_, ?_⟩
  · intro P hP
    have ht := scaled hp.nonneg hL h hk hC.le Q he (shrink_intercept hC s) hP
    exact ⟨ht.1, ht.2.trans ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hm _ (mean_cube hP))
        (show 0 ≤ C / (C - 1) * (1 - s) ^ 2 by positivity))).trans_eq (shrink_identity hC hM hR))⟩
  · intro hR'
    exact div_lt_self (by positivity) (lt_add_of_pos_right _ (by positivity))

omit [DecidableEq ι] in
/-- Repeating a deterministic reading implements the exact design. -/
theorem vectorOutcomeError_repeated_dirac
    (T : VectorMethod (fun ω => RepeatSlot (A ω) (k ω)) κ) (x : ι → ℝ) :
    vectorOutcomeError p (fun _ l => (l.1 : ι)) B L T (fun i => Measure.dirac (x i)) =
    vectorSamplingError p A B L (fun ω y => T ω fun l => y l.1) x := by
  refine sum_congr rfl fun ω _ => congrArg (p ω * ·) ?_
  simp only [pi_dirac_eq, integral_dirac]

theorem weightingRepeatsVectorExact : WeightingRepeatsVectorExact := by
  intro Ω ι κ _ _ _ _ p A B L k hp hL h hk R
  have ht (Q : VectorMethod (fun ω => ↥(A ω)) κ)
      (he : ∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) → vectorSamplingError p A B L Q y ≤ R) :=
    weightingRepeatsVector p A B L k 1 hp hL h hk le_rfl Q R fun y hy => he y fun i => (hy i).le
  have hd (y : ι → ℝ) (hy : ∀ i, |y i| ≤ 1) :
      (fun i => Measure.dirac (y i)) ∈ outcomeLawsBelow {fun _ => 1} := by
    refine ⟨fun _ => ⟨inferInstance, integrable_dirac (by simp)⟩, _, rfl, fun i => ?_⟩
    rw [integral_dirac]
    nlinarith [(abs_le.mp (hy i)).1, (abs_le.mp (hy i)).2]
  constructor
  · constructor
    · rintro ⟨Q, hQ⟩
      exact ⟨_, (ht Q hQ).1, fun P hP => ⟨((ht Q hQ).2 P hP).1,
        ((ht Q hQ).2 P hP).2.trans_eq (one_mul R)⟩⟩
    · rintro ⟨T, _, hT⟩
      exact ⟨fun ω y => T ω fun l => y l.1, fun y hy =>
        (vectorOutcomeError_repeated_dirac T y).symm.trans_le (hT _ (hd y hy)).2⟩
  · constructor
    · rintro ⟨W, hW⟩
      have hv := (ht _ hW).2
      have hh := vectorRepeatInterpolate_weighting k 1 W
      simp only [one_smul, one_mul] at hh
      change vectorRepeatInterpolate k (vectorWeighting W) = _ at hh
      rw [hh] at hv
      exact ⟨_, fun P hP => ⟨(hv P hP).1, (hv P hP).2.trans_eq (one_mul R)⟩⟩
    · rintro ⟨V, hV⟩
      let W (ω : Ω) : Matrix κ (A ω) ℝ := Matrix.of fun t j => ∑ r, V ω t ⟨j, r⟩
      have hw : (fun ω y => vectorWeighting V ω (fun l => y l.1)) = vectorWeighting W := by
        funext ω y j
        simp only [vectorWeighting, mulVec, dotProduct, Fintype.sum_sigma, W, Matrix.of_apply,
          sum_mul]
      refine ⟨W, fun y hy => ?_⟩
      rw [← hw, ← vectorOutcomeError_repeated_dirac]
      exact (hV _ (hd y hy)).2

end

end RepeatedMeasurements.Statistics.Estimation
