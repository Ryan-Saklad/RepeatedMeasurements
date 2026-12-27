module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsRisks
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsScoreStatement
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsClusterMoments
import Mathlib.Tactic

@[expose] public section

/-! # Transfer for real-valued summaries of correlated readings -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

variable {ι X : Type*} [MeasurableSpace X] {K : ℕ}
    {P : ι → Measure X} {Y : ι → Fin K → X → ℝ} {m : ι → ℝ}
    {g : PrefixScore} {ν : ℕ → ℝ}

theorem ScoredReadings.available (h : ScoredReadings P Y m g ν) (i : ι) :
    0 ≤ 1 - m i ^ 2 := by
  have hm := h.unit i
  nlinarith [sq_abs (m i), abs_nonneg (m i)]

/-- The original pairwise comparison uses the arithmetic mean. -/
theorem ClusterReadings.scored {r : ℝ} (h : ClusterReadings P Y m r)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ScoredReadings P Y m (fun k => expectation (uniformVec (Fin k))) (effectiveCount r) := by
  refine ⟨h.prob, h.unit, fun hk _ => effectiveCount_ge_one hr hr' hk, ?_⟩
  intro i k hk hpos
  have hcenter : (fun z => expectation (uniformVec (Fin k))
      (fun j => Y i (Fin.castLE hk j) z) - m i) =
      fun z => RepeatAnalysis.deviation (m i) (fun j => Y i (Fin.castLE hk j) z) := by
    funext z
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm]
    exact (RepeatAnalysis.mean_add_deviation _ hpos _).symm
  rw [hcenter]
  exact h.moments hr i hk

namespace RepeatAnalysis

variable [Fintype ι] [DecidableEq ι]

/-- Orthogonality on independent sites only uses the variance of
each site's extracted summary, even if the summary is nonlinear. -/
theorem score_row {R : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (R i)]
    (hp : ScoredReadings P Y m g ν)
    (hs : ∀ i, R i {1, -1} = 1) (hm : ∀ i, (∫ t, t ∂R i) = m i)
    (hv : ∀ i, (∫ t, (t - m i) ^ 2 ∂R i) = 1 - m i ^ 2)
    {A : Finset ι} {k : ι → ℕ} (hk : ∀ i, k i ≤ K) (hpos : ∀ i ∈ A, 0 < k i)
    {C : ℝ} (hC : 1 ≤ C) (b : ι → ℝ) (q : (↥A → ℝ) → ℝ)
    {s D : ℝ} (h0 : ∀ x, (s * x + (s - 1) * (∑ i, b i * m i)) ^ 2 ≤
      s ^ 2 * C * x ^ 2 + D) :
    let L (y : ι → X) :=
      (s * signInterpolate q (fun j => g (k j)
        (fun t => Y j (Fin.castLE (hk j) t) (y j))) - ∑ i, b i * m i) ^ 2
    let T (x : ι → ℝ) := (q (fun j => x j) - ∑ i, b i * x i) ^ 2
    Integrable L (Measure.pi P) ∧ Integrable T (Measure.pi R) ∧
      ((∀ i ∈ A, b i ≠ 0 → 1 < C * ν (k i)) →
        (∫ y, L y ∂Measure.pi P) ≤ s ^ 2 * C * ((∫ x, T x ∂Measure.pi R) +
          ∑ i, effectiveCharge A (fun j => ν (k j)) b C i * (1 - m i ^ 2)) + D) := by
  intro L T
  have prob (i) := hp.prob i
  obtain ⟨a, ha, he⟩ := expansion A (fun x => q x - ∑ i, b i * m i) m
  simp_rw [interpolate_shift] at he
  let Z (i : ι) (z : X) :=
    if 0 < k i then g (k i) (fun j => Y i (Fin.castLE (hk i) j) z) - m i else 0
  let w (i : ι) := ∫ z, Z i z ^ 2 ∂P i
  have hz (i : ι) : MemLp (Z i) 2 (P i) ∧ (∫ z, Z i z ∂P i) = 0 ∧
      w i ≤ 1 - m i ^ 2 ∧ (0 < k i → w i ≤ (1 - m i ^ 2) / ν (k i)) := by
    by_cases hi : 0 < k i
    · obtain ⟨hsq, heq, hvar⟩ := hp.summary i (hk i) hi
      simp only [w, Z, ite_eq_left hi]
      exact ⟨hsq, heq, hvar.trans (div_le_self (hp.available i) (hp.one hi (hk i))),
        fun _ => hvar⟩
    · simp [w, Z, hi, hp.available i]
  have hw (i : ι) : 0 ≤ w i ∧ w i ≤ 1 - m i ^ 2 :=
    ⟨integral_nonneg (fun _ => sq_nonneg _), (hz i).2.2.1⟩
  let c := adjust s ((s - 1) * (∑ i, b i * m i)) a
  have hL : L = fun y => evaluate c (fun i => Z i (y i)) ^ 2 := by
    funext y
    have hd : (fun j : ↥A => m j + Z j (y j)) =
        fun j : ↥A => g (k j)
          (fun t => Y j (Fin.castLE (hk j) t) (y j)) :=
      funext fun j => by simp [Z, hpos j j.property]
    unfold L c
    rw [evaluate_adjust, ← he, hd]
    ring
  have hs' := integrated_energy (μ := P) (Z := Z) (fun i => (hz i).1) (fun i => (hz i).2.1) c
  have ht := exact_energy hs hm hv he
  rw [hL]
  refine ⟨hs'.1, ht.1, fun hg => ?_⟩
  rw [hs'.2]
  unfold T
  rw [ht.2]
  exact energy_sites (k := fun i => ν (k i)) ha
    (fun i hi => zero_lt_one.trans_le (hp.one (hpos i hi) (hk i))) hC hw (fun i hi => (hz i).2.2.2 (hpos i hi)) hg (h0 _)

end RepeatAnalysis

end

end RepeatedMeasurements.Statistics.Estimation
