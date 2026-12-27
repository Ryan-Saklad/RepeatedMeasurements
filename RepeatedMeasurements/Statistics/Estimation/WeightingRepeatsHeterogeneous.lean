module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsSingleSite
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

@[expose] public section

/-! # A fixed exact sign rule for unequal counts and unit second moments -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

open RepeatAnalysis

/-- Sum the comparisons under one sign-population law. The corrections
can have either sign individually. Their average is nonpositive. -/
theorem RepeatAnalysis.aggregate {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    {p : Ω → ℝ} {R : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (R i)]
    {s C E : ℝ} (hp : ∀ ω, 0 ≤ p ω) (hR : ∀ i, R i {1, -1} = 1)
    (hC : 1 ≤ C) (L D G : Ω → ℝ) (T : Ω → (ι → ℝ) → ℝ)
    (hE : ∀ y : ι → ℝ, (∀ i, |y i| = 1) → expectation p (fun ω => T ω y) ≤ E)
    (hi : ∀ ω, Integrable (T ω) (Measure.pi R))
    (hd : expectation p D ≤ 0)
    (bound : ∀ ω, 0 < p ω →
      L ω ≤ s ^ 2 * C * ((∫ x, T ω x ∂Measure.pi R) + D ω) + G ω) :
    expectation p L ≤ s ^ 2 * C * E + expectation p G := by
  let F (ω : Ω) := ∫ x, T ω x ∂Measure.pi R
  have hs : ∀ᵐ x ∂Measure.pi R, ∀ i, |x i| = 1 :=
    ae_all_iff.2 fun i => (measurePreserving_eval R i).quasiMeasurePreserving.ae
      (RepeatPlan.abs_one_of_signs (hR i))
  have hi (ω : Ω) (_ : ω ∈ univ) : Integrable (fun x => p ω * T ω x) (Measure.pi R) :=
    (hi ω).const_mul _

  have hf : expectation p F ≤ E := by
    calc
      _ = ∫ x, ∑ ω, p ω * T ω x ∂Measure.pi R := by
        rw [integral_finsetSum _ hi]
        exact sum_congr rfl fun _ _ => (integral_const_mul _ _).symm
      _ ≤ ∫ _ : ι → ℝ, E ∂Measure.pi R :=
        integral_mono_ae (integrable_finsetSum _ hi) (integrable_const E) (hs.mono hE)
      _ = E := by simp
  calc
    _ ≤ expectation p (fun ω => s ^ 2 * C * (F ω + D ω) + G ω) := by
      apply sum_le_sum
      intro ω _
      rcases (hp ω).eq_or_lt with hw | hw
      · simp only [← hw, zero_mul, le_refl]
      · exact mul_le_mul_of_nonneg_left (bound ω hw) hw.le

    _ = s ^ 2 * C * (expectation p F + expectation p D) +
        expectation p G := by
      rw [expectation_add, expectation_const_mul, expectation_add]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
      ((add_le_of_nonpos_right hd).trans hf)
      (mul_nonneg (sq_nonneg s) (zero_le_one.trans hC))) le_rfl

/-- A scalar adjustment of the output can use the slack in the constant
coefficient of the orthogonal expansion. The comparison is pointwise
in the underlying family of laws. The weights need not sum to one,
which also permits summing over loss components. -/
theorem RepeatAnalysis.scaled_transfer {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {p : Ω → ℝ} {A : Ω → Finset ι} {b : Ω → ι → ℝ} {k : Ω → ι → ℕ}
    {C s η E : ℝ} (hp : ∀ ω, 0 ≤ p ω) (h : RepeatProfile p A b k C)
    (hk : ∀ ω, ∀ i ∈ A ω, 0 < k ω i) (hC : 1 ≤ C) (Q : Method fun ω => ↥(A ω))
    (hE : ∀ y : ι → ℝ, (∀ i, |y i| = 1) → samplingError p A b Q y ≤ E)
    (h0 : ∀ x t : ℝ, (s * x + (s - 1) * t) ^ 2 ≤ s ^ 2 * C * x ^ 2 + η * t ^ 2)
    {P : ι → Measure ℝ} (hP : P ∈ outcomeLawsBelow {fun _ => 1}) :
    let m := fun i => ∫ t, t ∂P i
    let S := fun ω y => s * repeatInterpolate k Q ω y
    IntegrableOutcomeLoss (fun _ l => (l.1 : ι)) b S P ∧
      outcomeError p (fun _ l => (l.1 : ι)) b S P ≤
        s ^ 2 * C * E + η * expectation p (fun ω => (∑ i, b ω i * m i) ^ 2) := by
  intro m S
  have prob (i : ι) := (hP.1 i).1
  have hM (i : ι) : MemLp (fun t => t) 2 (P i) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr (hP.1 i).2
  let v (i : ι) := 1 - m i ^ 2
  obtain ⟨R, hR⟩ := comparison_laws hP
  have hprob (i : ι) := (hR i).1
  have hv (i : ι) : 0 ≤ v i :=
    (ProbabilityTheory.variance_nonneg _ _).trans (hR i).2.2.2.2
  have row (ω : Ω) := scaled_row (m := m) (v := v) (R := R) hM
    (fun _ => rfl) (fun i => (hR i).2.1) (fun i => (hR i).2.2.1)
    (fun i => (hR i).2.2.2.1) (fun i => (hR i).2.2.2.2) (hk ω) hC (b ω) (Q ω)
    (D := η * (∑ i, b ω i * m i) ^ 2) (s := s)
    (fun x => h0 x _)
  let T (ω : Ω) (x : ι → ℝ) := (Q ω (fun j => x j) - ∑ i, b ω i * x i) ^ 2
  let D (ω : Ω) := ∑ i, charge (A ω) (k ω) (b ω) C i * v i
  refine ⟨fun ω => (row ω).1, ?_⟩
  rw [← expectation_const_mul]
  exact aggregate (s := s) (R := R) hp (fun i => (hR i).2.1) hC _ D _ T hE
    (fun ω => (row ω).2.1) (mean_charge_nonpos h hv)
    (fun ω hw => (row ω).2.2 fun i hi => (h i).1 ω hw hi)

/-- **Transfer by interpolation.** All observations for a site enter
through its empirical mean. The same comparison sign law is used across
draws, including those in which some of its coordinates are unobserved. -/
theorem weightingRepeatsHeterogeneous : WeightingRepeatsHeterogeneous := by
  intro Ω ι _ _ _ p A b k C hp h hk hC Q E hE
  refine ⟨fun ω => continuous_repeated (Q ω), ?_⟩
  intro P hP
  have h0 (x t : ℝ) : ((1 : ℝ) * x + (1 - 1) * t) ^ 2 ≤ 1 ^ 2 * C * x ^ 2 + 0 * t ^ 2 := by
    simpa using le_mul_of_one_le_left (sq_nonneg x) hC
  simpa only [one_mul, one_pow, zero_mul, add_zero] using scaled_transfer hp.nonneg h hk hC Q hE h0 hP

theorem weightingRepeatsHeterogeneousExact : WeightingRepeatsHeterogeneousExact := by
  intro Ω ι _ _ _ p A b k hp h hk E
  constructor
  · rintro ⟨Q, hQ⟩
    have ht := weightingRepeatsHeterogeneous p A b k 1 hp h hk le_rfl Q E
      fun y hy => hQ y fun i => (hy i).le
    exact ⟨repeatInterpolate k Q, ht.1, fun P hP => ⟨(ht.2 P hP).1,
      (ht.2 P hP).2.trans_eq (one_mul E)⟩⟩
  · rintro ⟨T, _, hT⟩
    refine ⟨fun ω x => T ω fun j => x j.1, ?_⟩
    intro y hy
    have hd : (fun i => Measure.dirac (y i)) ∈ outcomeLawsBelow {fun _ => 1} := by
      refine ⟨fun _ => ⟨inferInstance, integrable_dirac (by simp)⟩, _, rfl, fun i => ?_⟩
      rw [integral_dirac]
      nlinarith [(abs_le.mp (hy i)).1, (abs_le.mp (hy i)).2]
    have he := (hT _ hd).2
    rw [outcomeError_dirac] at he
    exact he

end

end RepeatedMeasurements.Statistics.Estimation
