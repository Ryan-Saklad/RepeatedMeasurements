module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsSiteMeans
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsDependentStatement
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsEffectiveCore
import Mathlib.Tactic

@[expose] public section

/-! # Variance of an average of correlated readings at one site -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

namespace ClusterReadings

variable {ι X : Type*} [MeasurableSpace X] {K k : ℕ}
    {P : ι → Measure X} {Y : ι → Fin K → X → ℝ} {m : ι → ℝ} {r : ℝ}

theorem available (h : ClusterReadings P Y m r) (i : ι) : 0 ≤ 1 - m i ^ 2 := by
  have hm := h.unit i
  nlinarith [sq_abs (m i), abs_nonneg (m i)]

/-- Off-diagonal covariances need only satisfy a one-sided constraint. -/
theorem covariance_bound (h : ClusterReadings P Y m r) (i : ι) (j l : Fin K) :
    cov[Y i j, Y i l; P i] ≤
      r * (1 - m i ^ 2) + if j = l then (1 - r) * (1 - m i ^ 2) else 0 := by
  by_cases he : j = l
  · subst l
    have hp := h.prob i
    rw [covariance_self (h.square i j).aemeasurable, variance_eq_sub (h.square i j),
      h.mean, ite_eq_left rfl]
    refine (sub_le_sub (h.moment i j) le_rfl).trans ?_
    exact le_of_eq (by ring)
  · simpa only [ite_eq_right he, add_zero] using h.pair i j l he

theorem variance_sum_bound (h : ClusterReadings P Y m r) (i : ι) (hk : k ≤ K) :
    Var[fun z => ∑ j : Fin k, Y i (Fin.castLE hk j) z; P i] ≤
      k * (1 + ((k : ℝ) - 1) * r) * (1 - m i ^ 2) := by
  have hp := h.prob i
  rw [variance_fun_sum (fun j => h.square i (Fin.castLE hk j))]
  refine (sum_le_sum fun j _ => sum_le_sum fun l _ =>
    h.covariance_bound i (Fin.castLE hk j) (Fin.castLE hk l)).trans ?_
  simp [sum_add_distrib, Fin.castLE_inj]
  exact le_of_eq (by ring)

open RepeatAnalysis

/-- Center the empirical mean of a requested prefix. For zero length,
the centered sum vanishes and the variance bound is read as zero. -/
theorem moments (h : ClusterReadings P Y m r) (hr : 0 ≤ r) (i : ι) (hk : k ≤ K) :
    let Z (z : X) := deviation (m i) (fun j => Y i (Fin.castLE hk j) z)
    MemLp Z 2 (P i) ∧ (∫ z, Z z ∂P i) = 0 ∧
      (∫ z, Z z ^ 2 ∂P i) ≤ (1 - m i ^ 2) / effectiveCount r k := by
  intro Z
  have hp := h.prob i
  have hf (j : Fin k) :
      MemLp (fun z => uniformVec (Fin k) j * (Y i (Fin.castLE hk j) z - m i)) 2 (P i) :=
    ((h.square i _).sub (memLp_const _)).const_mul _
  have hm : MemLp Z 2 (P i) := memLp_finsetSum univ (fun j _ => hf j)
  have he : (∫ z, Z z ∂P i) = 0 := by
    unfold Z deviation expectation
    rw [integral_finsetSum _ (fun j _ => (hf j).integrable one_le_two)]
    refine sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, integral_sub ((h.square _ _).integrable one_le_two) (integrable_const _),
      h.mean]
    simp
  refine ⟨hm, he, ?_⟩
  by_cases h0 : k = 0
  · subst k
    simp [Z, deviation, expectation]
  have hk' := Nat.pos_of_ne_zero h0
  let F (z : X) := ∑ j : Fin k, Y i (Fin.castLE hk j) z
  have hF : MemLp F 2 (P i) := memLp_finsetSum _ fun j _ => h.square i _
  have heq : Z = fun z => (1 / (k : ℝ)) * F z - m i := by
    funext z
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact (mean_add_deviation _ hk' (fun j => Y i (Fin.castLE hk j) z)).trans
      (by simp [expectation, uniformVec_apply, F, mul_sum])
  have hv := variance_eq_sub hm
  rw [he, zero_pow (by decide : 2 ≠ 0), sub_zero] at hv
  change Var[Z; P i] = ∫ z, Z z ^ 2 ∂P i at hv
  rw [← hv, heq, variance_sub_const (hF.const_mul _).aestronglyMeasurable, variance_const_mul]
  refine (mul_le_mul_of_nonneg_left (h.variance_sum_bound i hk) (sq_nonneg _)).trans ?_
  have hp' : (0 : ℝ) < k := by positivity
  have hd := design_effect_pos hr hk'
  rw [effectiveCount]
  exact le_of_eq (by field_simp)

end ClusterReadings
end

end RepeatedMeasurements.Statistics.Estimation
