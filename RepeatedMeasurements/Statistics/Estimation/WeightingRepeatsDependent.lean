module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsScoreRow
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsHeterogeneous
import Mathlib.Tactic

@[expose] public section

/-! # Transferring exact guarantees under a within-site covariance cap -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

namespace RepeatAnalysis

open RepeatedMeasurements.Foundations.Choice (boolSign)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {Ω X : Type*} [Fintype Ω] [MeasurableSpace X] {K : ℕ} {r C : ℝ}
    {p : Ω → ℝ} {A : Ω → Finset ι} {b : Ω → ι → ℝ} {k : Ω → ι → ℕ}

variable {ν : ℕ → ℝ} {g : PrefixScore}

theorem precision_charge (h : PrecisionProfile p A b k ν C) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    (expectation p fun ω => ∑ i,
      effectiveCharge (A ω) (fun j => ν (k ω j)) (b ω) C i * v i) ≤ 0 := by
  rw [expectation_sum univ p (fun i ω =>
    effectiveCharge (A ω) (fun j => ν (k ω j)) (b ω) C i * v i)]
  refine sum_nonpos fun i _ => ?_
  simp only [expectation_mul_const, effectiveCharge, expectation_sub]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h i).2) (hv i)

/-- The sampled inputs are prefixes of one sequence per site. Every
draw uses the same comparison law. The weights need not be normalized,
so multiple output directions can be summed without renormalizing. -/
theorem summarized {s η E : ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (h : PrecisionProfile p A b k ν C)
    (hk : ∀ ω i, k ω i ≤ K) (hpos : ∀ ω, ∀ i ∈ A ω, 0 < k ω i)
    (hC : 1 ≤ C)
    (Q : Method fun ω => ↥(A ω))
    (he : ∀ y : ι → ℝ, (∀ i, |y i| = 1) → samplingError p A b Q y ≤ E)
    (h0 : ∀ x t : ℝ, (s * x + (s - 1) * t) ^ 2 ≤ s ^ 2 * C * x ^ 2 + η * t ^ 2)
    {P : ι → Measure X} {Y : ι → Fin K → X → ℝ} {m : ι → ℝ} (hP : ScoredReadings P Y m g ν) :
    ClusterBound p P (clusterLoss hk b (fun ω y => s * scoreInterpolate g k Q ω y) Y m)
      (s ^ 2 * C * E + η * expectation p (fun ω => (∑ i, b ω i * m i) ^ 2)) := by
  choose R hR using fun i => exists_sign_law (hP.unit i)
  have hprob (i : ι) := (hR i).1
  have row (ω : Ω) := score_row (R := R) hP (fun i => (hR i).2.1)
    (fun i => (hR i).2.2.1) (fun i => (hR i).2.2.2)
    (hk ω) (hpos ω) hC (b ω) (Q ω) (D := η * (∑ i, b ω i * m i) ^ 2) (s := s)
    (fun x => h0 x _)
  let T (ω : Ω) (x : ι → ℝ) := (Q ω (fun j => x j) - ∑ i, b ω i * x i) ^ 2
  let D (ω : Ω) := ∑ i,
    effectiveCharge (A ω) (fun j => ν (k ω j)) (b ω) C i * (1 - m i ^ 2)
  refine ⟨fun ω => (row ω).1, ?_⟩
  rw [← expectation_const_mul]
  exact aggregate (s := s) (R := R) hp (fun i => (hR i).2.1) hC _ D _ T he
    (fun ω => (row ω).2.1) (precision_charge h hP.available)
    (fun ω hw => (row ω).2.2 fun i hi => (h i).1 ω hw hi)

theorem cluster_charge (h : ClusterProfile p A b k r C) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    (expectation p fun ω => ∑ i,
      effectiveCharge (A ω) (fun j => effectiveCount r (k ω j)) (b ω) C i * v i) ≤ 0 :=
  precision_charge (ν := effectiveCount r) h hv

/-- Transfer using the arithmetic mean under a pairwise ceiling. -/
theorem clustered {s η E : ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (h : ClusterProfile p A b k r C)
    (hk : ∀ ω i, k ω i ≤ K) (hpos : ∀ ω, ∀ i ∈ A ω, 0 < k ω i)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hC : 1 ≤ C)
    (Q : Method fun ω => ↥(A ω))
    (he : ∀ y : ι → ℝ, (∀ i, |y i| = 1) → samplingError p A b Q y ≤ E)
    (h0 : ∀ x t : ℝ, (s * x + (s - 1) * t) ^ 2 ≤ s ^ 2 * C * x ^ 2 + η * t ^ 2)
    {P : ι → Measure X} {Y : ι → Fin K → X → ℝ} {m : ι → ℝ} (hP : ClusterReadings P Y m r) :
    ClusterBound p P (clusterLoss hk b (fun ω y => s * repeatInterpolate k Q ω y) Y m)
      (s ^ 2 * C * E + η * expectation p (fun ω => (∑ i, b ω i * m i) ^ 2)) := by
  have ht := summarized hp (ν := effectiveCount r) h hk hpos hC Q he h0 (hP.scored hr hr')
  have heq : scoreInterpolate (fun n => expectation (uniformVec (Fin n))) k Q = repeatInterpolate k Q := rfl
  rw [heq] at ht
  exact ht

end RepeatAnalysis

theorem weightingRepeatsDependent : WeightingRepeatsDependent := by
  intro Ω ι X _ _ _ _ p A b k K hk r C hp h hpos hr hr' hC Q R he P Y m hP
  have h0 (x t : ℝ) : ((1 : ℝ) * x + (1 - 1) * t) ^ 2 ≤ 1 ^ 2 * C * x ^ 2 + 0 * t ^ 2 := by
    simpa using le_mul_of_one_le_left (sq_nonneg x) hC
  simpa only [one_mul, one_pow, zero_mul, add_zero] using
    RepeatAnalysis.clustered hp.nonneg h hk hpos hr hr' hC Q he h0 hP

end

end RepeatedMeasurements.Statistics.Estimation
