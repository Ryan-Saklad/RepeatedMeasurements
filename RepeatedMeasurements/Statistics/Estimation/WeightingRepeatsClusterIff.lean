module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsClusterSigns
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsDependentExact
import Mathlib.Tactic

@[expose] public section

/-! # The sharp universal criterion for each finite frequency profile -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

open RepeatedMeasurements.Foundations.Choice

namespace ClusterUniversal

variable {τ Ω ι : Type*} [Fintype τ] [DecidableEq τ] [Fintype Ω] [DecidableEq ι]
    {a : τ → ℝ} {p : Ω → ℝ} {A : Ω → Finset ι} {label : Ω → τ} {i : ι}

theorem frequency_sum
    (hf : ∀ t, expectation p (fun ω => if label ω = t ∧ i ∈ A ω then 1 else 0) = a t)
    (f : τ → ℝ) :
    expectation p (fun ω => if i ∈ A ω then f (label ω) else 0) = ∑ t, a t * f t := by
  let F (t : τ) (ω : Ω) := (if label ω = t ∧ i ∈ A ω then 1 else 0 : ℝ) * f t
  calc
    _ = expectation p (fun ω => ∑ t, F t ω) := by
      apply congrArg (expectation p)
      funext ω
      by_cases h : i ∈ A ω <;> simp [F, h]
    _ = _ := by simp only [expectation_sum univ p F, F, expectation_mul_const, hf]

theorem precision_profile {k : τ → ℕ} {ν : ℕ → ℝ} {C : ℝ} (hp : IsProbVec p)
    (hf : ∀ i t, expectation p (fun ω => if label ω = t ∧ i ∈ A ω then 1 else 0) = a t)
    (hg : ∀ t, 0 < a t → 1 < C * ν (k t))
    (hc : (∑ t, a t / (C * ν (k t) - 1)) ≤ 1 - ∑ t, a t)
    (b : ι → ℝ) :
    PrecisionProfile p A (fun _ => b) (fun ω _ => k (label ω)) ν C := by
  intro i
  constructor
  · intro ω hw hi _
    apply hg
    rw [← hf i]
    let F (z : Ω) := p z * (if label z = label ω ∧ i ∈ A z then 1 else 0 : ℝ)
    have hn (z : Ω) (_ : z ∈ univ) : 0 ≤ F z :=
      mul_nonneg (hp.nonneg z) (ite_nonneg zero_le_one le_rfl)
    exact (show 0 < F ω by simpa [F, hi] using hw).trans_le (single_le_sum hn (mem_univ ω))
  · have hm (ω : Ω) : (if i ∈ A ω then 0 else b i ^ 2) =
        b i ^ 2 - (if i ∈ A ω then b i ^ 2 else 0) := by split_ifs <;> simp
    simp only [hm, expectation_sub, expectation_const_of_sum hp.sum_eq_one]
    rw [frequency_sum (hf i) (fun t => b i ^ 2 / (C * ν (k t) - 1)),
      frequency_sum (hf i) (fun _ => b i ^ 2)]
    have h := mul_le_mul_of_nonneg_right hc (sq_nonneg (b i))
    rw [sub_mul, one_mul, sum_mul, sum_mul] at h
    refine Eq.trans_le (sum_congr rfl fun t _ => ?_) h
    ring

theorem profile {k : τ → ℕ} {r C : ℝ} (hp : IsProbVec p)
    (hf : ∀ i t, expectation p (fun ω => if label ω = t ∧ i ∈ A ω then 1 else 0) = a t)
    (hg : ∀ t, 0 < a t → 1 < C * effectiveCount r (k t))
    (hc : (∑ t, a t / (C * effectiveCount r (k t) - 1)) ≤ 1 - ∑ t, a t)
    (b : ι → ℝ) :
    ClusterProfile p A (fun _ => b) (fun ω _ => k (label ω)) r C :=
  precision_profile (ν := effectiveCount r) hp hf hg hc b

end ClusterUniversal

namespace ClusterUniversal

variable {σ : Type} [DecidableEq σ] {Ω' : Type} [Fintype Ω']
    {a : σ → ℝ} {k : σ → ℕ} {K N : ℕ} {hk : ∀ t, k t ≤ K} {r C : ℝ}
    {p : Ω' → ℝ} {A : Ω' → Finset (Fin N)} {label : Ω' → σ}

/-- The lower experiments are legitimate tests of the same rule. The
finite expectation over selected words is the loss integral over all
independent site sequences. -/
theorem no_gap (hu : ClusterUniversal a k hk r C) (hn : 0 < N) (hp : IsProbVec p)
    (hf : ∀ i t, expectation p (fun ω => if label ω = t ∧ i ∈ A ω then 1 else 0) = a t) :
    ¬ClusterCounterexample p A (fun ω => k (label ω)) (fun ω => hk (label ω)) r C := by
  rintro ⟨E, L, gap, ⟨w, hw⟩, lower⟩
  obtain ⟨T, hT⟩ := hu N hn p A label hp hf (weighting w) E
    (fun y hy => hw y fun i => (hy i).le)
  let F (ω : Ω') (y : ↥(A ω) → Fin (k (label ω)) → Bool) :=
    T ω (fun j => boolSign (y j.1 j.2))
  obtain ⟨x, P, hP, hL⟩ := lower F
  have upper := (hT _ _ _ _ (hP.admissible (Fin N))).2
  apply not_le.mpr gap
  refine hL.trans (Eq.trans_le ?_ upper)
  apply congrArg (expectation p)
  funext ω
  let _ : NeZero N := ⟨hn.ne'⟩
  have ht : (∑ i, uniformVec (Fin N) i * x) = x :=
    expectation_const_of_sum isProbVec_uniformVec.sum_eq_one _
  unfold clusterLoss
  rw [ht]
  exact (hP.restrict_expectation (A ω)
    (fun z => (F ω (fun i => z i ∘ Fin.castLE (hk (label ω))) - x) ^ 2)).symm

end ClusterUniversal

/-- The upper comparison and the finite lower examples meet exactly,
including at the singular threshold and at full coverage. -/
theorem weightingRepeatsClusterIff : WeightingRepeatsClusterIff := by
  intro τ _ _ _ a k K r C ha ha' hpos hk hr hr'
  constructor
  · intro hu
    by_contra hf
    push Not at hf
    have hg : C < 1 ∨ (∃ t, 0 < a t ∧ C * effectiveCount r (k t) ≤ 1) ∨
        1 - ∑ t, a t < ∑ t, a t / (C * effectiveCount r (k t) - 1) := by
      by_cases hc : C < 1
      · exact Or.inl hc
      refine Or.inr ?_
      by_cases ht : ∃ t, 0 < a t ∧ C * effectiveCount r (k t) ≤ 1
      · exact Or.inl ht
      push Not at ht
      exact Or.inr (hf (not_lt.mp hc) ht)
    obtain ⟨Ω, _, N, hn, p, A, label, hp, hfreq, gap⟩ :=
      weightingRepeatLowerCluster a k K r C ha ha' hpos hk hr hr' hg
    exact hu.no_gap hn hp hfreq gap
  · rintro ⟨hC, hg, hc⟩ Ω _ N hn p A label hp hf Q R he
    have h := ClusterUniversal.profile hp hf hg hc (uniformVec (Fin N))
    refine ⟨repeatInterpolate (fun ω _ => k (label ω)) Q, ?_⟩
    intro X _ P Y m hP
    exact weightingRepeatsDependent p A _ (fun ω _ => k (label ω)) K
      (fun ω _ => hk (label ω)) r C hp h (fun ω _ _ => hpos (label ω)) hr hr' hC Q R he P Y m hP

end

end RepeatedMeasurements.Statistics.Estimation
