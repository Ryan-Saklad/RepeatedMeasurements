module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsDependentExactStatement
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsDependentVector
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsFinite
import Mathlib.Tactic

@[expose] public section

/-! # Deterministic sequences, exact recovery and a finite-dimensional improvement -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

open RepeatAnalysis Matrix

variable {Ω ι κ X : Type*} [Fintype Ω] [Fintype ι] [Fintype κ] [MeasurableSpace X]
    {p : Ω → ℝ} {A : Ω → Finset ι} {k : Ω → ι → ℕ} {K : ℕ}
    {B : Ω → Matrix κ ι ℝ} {L : Ω → Matrix κ κ ℝ} {r R : ℝ}

omit [Fintype ι] in
theorem ClusterReadings.deterministic (x : X) (hr : 0 ≤ r) {m : ι → ℝ} (hm : ∀ i, |m i| ≤ 1) :
    ClusterReadings (K := K) (fun _ => Measure.dirac x) (fun i _ _ => m i) m r := by
  have hv (i : ι) : (m i) ^ 2 ≤ 1 := by nlinarith [sq_abs (m i), hm i, abs_nonneg (m i)]
  refine ⟨fun _ => inferInstance, hm, fun _ _ => memLp_const _, fun i j => ?_,
    fun i j => ?_, fun i j l _ => ?_⟩
  · simp
  · simpa using hv i
  · simpa [ProbabilityTheory.covariance] using mul_nonneg hr (sub_nonneg.mpr (hv i))

/-- Restrict the estimator to deterministic sequences to get an exact
rule with the same risk bound. -/
theorem ClusterGuarantee.exact [Nonempty X] {hk : ∀ ω i, k ω i ≤ K}
    {T : VectorMethod (fun ω => RepeatSlot (A ω) (k ω)) κ}
    (h : ClusterGuarantee X p hk B L r T R) (hr : 0 ≤ r)
    (m : ι → ℝ) (hm : ∀ i, |m i| ≤ 1) :
    vectorSamplingError p A B L (fun ω y => T ω fun l => y l.1) m ≤ R := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hb := (h _ _ _ (ClusterReadings.deterministic x hr hm)).2
  refine Eq.trans_le ?_ hb
  apply congrArg (expectation p)
  funext ω
  let e := T ω (fun l => m l.1) - B ω *ᵥ m
  change e ⬝ᵥ L ω *ᵥ e =
    ∫ _ : ι → X, e ⬝ᵥ L ω *ᵥ e ∂Measure.pi (fun _ => Measure.dirac x)
  simp

theorem weightingRepeatsDependentExact : WeightingRepeatsDependentExact := by
  intro Ω ι κ X _ _ _ _ _ _ p A B L k K hk r hp hL h hpos hr hr' R
  have ht (Q : VectorMethod (fun ω => ↥(A ω)) κ)
      (he : ∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) → vectorSamplingError p A B L Q y ≤ R) :
      ClusterGuarantee X p hk B L r (vectorRepeatInterpolate k Q) R := by
    intro P Y m hP
    simpa only [one_mul] using weightingRepeatsDependentVector p A B L k K hk r 1 hp hL h hpos
      hr hr' le_rfl Q R (fun y hy => he y fun i => (hy i).le) P Y m hP
  constructor
  · constructor
    · rintro ⟨Q, hQ⟩
      exact ⟨_, continuous_vectorRepeatInterpolate Q, ht Q hQ⟩
    · rintro ⟨T, _, hT⟩
      exact ⟨_, hT.exact hr⟩
  · constructor
    · rintro ⟨W, hW⟩
      have hv := ht _ hW
      have hh := vectorRepeatInterpolate_weighting k 1 W
      simp only [one_smul, one_mul] at hh
      change vectorRepeatInterpolate k (vectorWeighting W) = _ at hh
      rw [hh] at hv
      exact ⟨_, hv⟩
    · rintro ⟨V, hV⟩
      let W (ω : Ω) : Matrix κ (A ω) ℝ := Matrix.of fun t j => ∑ r, V ω t ⟨j, r⟩
      have hw : (fun ω y => vectorWeighting V ω (fun l => y l.1)) = vectorWeighting W := by
        funext ω y j
        simp only [vectorWeighting, mulVec, dotProduct, Fintype.sum_sigma, W, Matrix.of_apply,
          sum_mul]
      refine ⟨W, ?_⟩
      rw [← hw]
      exact hV.exact hr

theorem weightingRepeatsDependentFinite : WeightingRepeatsDependentFinite := by
  intro Ω ι κ X _ _ _ _ _ _ p A B L k K hk r C a hp hL h hpos hr hr' hC ha ho Q R he
  let n := (Fintype.card ι : ℝ)
  let s := 1 / (1 + (C - 1) * a / n)
  have hn : 0 < n := by unfold n; positivity
  have hc : 0 < C := zero_lt_one.trans hC
  have hd : 0 < C - 1 := sub_pos.mpr hC
  have hs : 0 < s := by unfold s; positivity
  have hs' : s < 1 := div_lt_self zero_lt_one (lt_add_of_pos_right _ (by positivity))
  refine ⟨hs, hs', fun P Y m hP => ?_⟩
  have hW : expectation p (fun ω => ∑ i, repeatColumnMass (B ω) (L ω) i) ≤ R / a := by
    rw [le_div_iff₀ ha, mul_comm]
    exact le_trans ho (RepeatDirections.missed_le hp.nonneg hL Q he)
  have hm := (RepeatDirections.target_le hp.nonneg hL B _ hP.unit).trans
    (mul_le_mul_of_nonneg_left hW hn.le)
  have ht := RepeatDirections.clustered_scaled hp.nonneg hL h hk hpos hr hr' hC.le Q he
    (shrink_intercept hC s) hP
  exact ⟨ht.1, ht.2.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hm (show 0 ≤ C / (C - 1) * (1 - s) ^ 2 by positivity))).trans_eq
      (finite_identity hC ha hn R))⟩

end

end RepeatedMeasurements.Statistics.Estimation
