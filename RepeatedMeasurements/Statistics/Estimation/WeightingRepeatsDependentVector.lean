module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsDependent
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsVector
import Mathlib.Tactic

@[expose] public section

/-! # Joint scoring of correlated readings -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

open Matrix

namespace RepeatDirections

variable {Ω ι κ : Type*} [Fintype Ω] [Fintype ι] [Fintype κ] [DecidableEq ι]
    {p : Ω → ℝ} {A : Ω → Finset ι} {k : Ω → ι → ℕ} {C : ℝ}
    {B : Ω → Matrix κ ι ℝ} {L U : Ω → Matrix κ κ ℝ}

variable {r : ℝ} {K : ℕ} {X : Type*} [MeasurableSpace X]
    {P : ι → Measure X} {Y : ι → Fin K → X → ℝ} {m : ι → ℝ}

variable {ν : ℕ → ℝ} {g : PrefixScore}

omit [Fintype ι] in
/-- Each output row receives the original weight of the draw. The
resulting weights need only be nonnegative, so no dimension factor enters. -/
theorem precision_profile (hU : ∀ ω, L ω = (U ω)ᵀ * U ω) (h : VectorPrecisionProfile p A B L k ν C) :
    PrecisionProfile (fun z : Ω × κ => p z.1) (fun z => A z.1)
      (fun z => (U z.1 * B z.1) z.2) (fun z => k z.1) ν C := by
  intro i
  constructor
  · rintro ⟨ω, j⟩ hw hi hn
    apply (h i).1 ω hw hi
    dsimp
    rw [column B hU]
    exact ne_of_gt ((sq_pos_of_ne_zero hn).trans_le
      (single_le_sum (f := fun t => ((U ω * B ω) t i) ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ j)))
  · have he := (h i).2
    simp only [expectation, Fintype.sum_prod_type, ← mul_sum]
    simp only [expectation, column B hU] at he
    simpa only [← sum_div, sum_ite_irrel, sum_const_zero] using he

omit [Fintype ι] in
theorem clustered_profile (hU : ∀ ω, L ω = (U ω)ᵀ * U ω) (h : VectorClusterProfile p A B L k r C) :
    ClusterProfile (fun z : Ω × κ => p z.1) (fun z => A z.1)
      (fun z => (U z.1 * B z.1) z.2) (fun z => k z.1) r C :=
  precision_profile (ν := effectiveCount r) hU h

omit [DecidableEq ι] in
theorem clustered_loss {R : ℝ} (hU : ∀ ω, L ω = (U ω)ᵀ * U ω)
    (hk : ∀ ω i, k ω i ≤ K) (T : VectorMethod (fun ω => RepeatSlot (A ω) (k ω)) κ)
    (h : ClusterBound (fun z : Ω × κ => p z.1) P
      (clusterLoss (A := fun z : Ω × κ => A z.1) (k := fun z => k z.1)
        (fun z i => hk z.1 i) (fun z => (U z.1 * B z.1) z.2) (project U T) Y m) R) :
    ClusterBound p P (clusterVectorLoss hk B L T Y m) R := by
  let D (ω : Ω) (j : κ) (z : ι → X) :=
    ((U ω *ᵥ T ω (clusterSample (hk ω) Y z)) j - ((U ω * B ω) *ᵥ m) j) ^ 2
  have hi (ω : Ω) (j : κ) (_ : j ∈ univ) :
      Integrable (D ω j) (Measure.pi P) := h.1 (ω, j)
  have hd : clusterVectorLoss hk B L T Y m = fun ω z => ∑ j, D ω j z := by
    funext ω z
    unfold clusterVectorLoss D
    rw [quadratic hU, mulVec_sub, mulVec_mulVec]
    rfl
  rw [hd]
  refine ⟨fun ω => integrable_finsetSum _ (hi ω), Eq.trans_le ?_ h.2⟩
  simp only [expectation, Fintype.sum_prod_type, ← mul_sum]
  exact sum_congr rfl fun ω _ => congrArg (p ω * ·) (integral_finsetSum _ (hi ω))

theorem summarized_scaled {s η E : ℝ} (hp : ∀ ω, 0 ≤ p ω) (hL : ∀ ω, (L ω).PosSemidef)
    (h : VectorPrecisionProfile p A B L k ν C)
    (hk : ∀ ω i, k ω i ≤ K) (hpos : ∀ ω, ∀ i ∈ A ω, 0 < k ω i)
    (hC : 1 ≤ C)
    (Q : VectorMethod (fun ω => ↥(A ω)) κ)
    (he : ∀ y : ι → ℝ, (∀ i, |y i| = 1) → vectorSamplingError p A B L Q y ≤ E)
    (h0 : ∀ x t : ℝ, (s * x + (s - 1) * t) ^ 2 ≤ s ^ 2 * C * x ^ 2 + η * t ^ 2)
    (hP : ScoredReadings P Y m g ν) :
    ClusterBound p P (clusterVectorLoss hk B L (fun ω y => s • vectorScoreInterpolate g k Q ω y) Y m)
      (s ^ 2 * C * E + η * expectation p (fun ω => (B ω *ᵥ m) ⬝ᵥ L ω *ᵥ (B ω *ᵥ m))) := by
  obtain ⟨U, hU⟩ := factors hL
  have hs := RepeatAnalysis.summarized (fun z : Ω × κ => hp z.1)
    (precision_profile hU h) (fun z => hk z.1) (fun z => hpos z.1) hC (project U Q)
    (fun y hy => (sampling p B hU Q y).trans_le (he y hy)) h0 hP
  rw [score_interpolation g U k Q s, target p B hU] at hs
  exact clustered_loss hU hk (fun ω y => s • vectorScoreInterpolate g k Q ω y) hs

theorem clustered_scaled {s η E : ℝ} (hp : ∀ ω, 0 ≤ p ω) (hL : ∀ ω, (L ω).PosSemidef)
    (h : VectorClusterProfile p A B L k r C)
    (hk : ∀ ω i, k ω i ≤ K) (hpos : ∀ ω, ∀ i ∈ A ω, 0 < k ω i)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hC : 1 ≤ C)
    (Q : VectorMethod (fun ω => ↥(A ω)) κ)
    (he : ∀ y : ι → ℝ, (∀ i, |y i| = 1) → vectorSamplingError p A B L Q y ≤ E)
    (h0 : ∀ x t : ℝ, (s * x + (s - 1) * t) ^ 2 ≤ s ^ 2 * C * x ^ 2 + η * t ^ 2)
    (hP : ClusterReadings P Y m r) :
    ClusterBound p P (clusterVectorLoss hk B L (fun ω y => s • vectorRepeatInterpolate k Q ω y) Y m)
      (s ^ 2 * C * E + η * expectation p (fun ω => (B ω *ᵥ m) ⬝ᵥ L ω *ᵥ (B ω *ᵥ m))) := by
  have ht := summarized_scaled hp hL (ν := effectiveCount r) h hk hpos hC Q he h0 (hP.scored hr hr')
  have heq : vectorScoreInterpolate (fun n => expectation (uniformVec (Fin n))) k Q = vectorRepeatInterpolate k Q := rfl
  rw [heq] at ht
  exact ht

end RepeatDirections

open RepeatDirections RepeatAnalysis

theorem weightingRepeatsDependentVector : WeightingRepeatsDependentVector := by
  intro Ω ι κ X _ _ _ _ _ p A B L k K hk r C hp hL h hpos hr hr' hC Q R he P Y m hP
  have h0 (x t : ℝ) : ((1 : ℝ) * x + (1 - 1) * t) ^ 2 ≤ 1 ^ 2 * C * x ^ 2 + 0 * t ^ 2 := by
    simpa using le_mul_of_one_le_left (sq_nonneg x) hC
  simpa only [one_smul, one_mul, one_pow, zero_mul, add_zero] using
    clustered_scaled hp.nonneg hL h hk hpos hr hr' hC Q he h0 hP

theorem weightingRepeatsDependentVectorShrinkage : WeightingRepeatsDependentVectorShrinkage := by
  intro Ω ι κ X _ _ _ _ _ p A B L k K hk r C hp hL h hpos hr hr' hC Q R M hR hM he hm
    s T P Y m hP
  have hc : 0 < C := zero_lt_one.trans hC
  have hd : 0 < C - 1 := sub_pos.mpr hC
  have ht := clustered_scaled hp.nonneg hL h hk hpos hr hr' hC.le Q he (shrink_intercept hC s) hP
  exact ⟨ht.1, ht.2.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hm _ hP.unit)
      (show 0 ≤ C / (C - 1) * (1 - s) ^ 2 by positivity))).trans_eq (shrink_identity hC hM hR))⟩

end

end RepeatedMeasurements.Statistics.Estimation
