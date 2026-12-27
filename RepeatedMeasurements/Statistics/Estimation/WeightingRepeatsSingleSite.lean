module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsRisks
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

@[expose] public section

/-! # Comparing every draw with the same sign population -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

namespace RepeatAnalysis

open RepeatedMeasurements.Foundations.Choice (boolSign)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Each draw has its own list of repeat counts and target. Both risks
are integrable before the frequency assumptions enter. The signed
correction can have either sign until draws are averaged. -/
theorem scaled_row {P R : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (R i)]
    (hP : ∀ i, MemLp (fun t => t) 2 (P i)) {m v : ι → ℝ}
    (hm : ∀ i, m i = ∫ t, t ∂P i) (hr : ∀ i, R i {1, -1} = 1)
    (hrm : ∀ i, (∫ t, t ∂R i) = m i)
    (hrv : ∀ i, (∫ t, (t - m i) ^ 2 ∂R i) = v i)
    (hvar : ∀ i, Var[fun t => t; P i] ≤ v i)
    {A : Finset ι} {k : ι → ℕ} (hk : ∀ i ∈ A, 0 < k i)
    {C : ℝ} (hC : 1 ≤ C) (b : ι → ℝ) (q : (↥A → ℝ) → ℝ)
    {s D : ℝ} (h0 : ∀ x, (s * x + (s - 1) * (∑ i, b i * m i)) ^ 2 ≤
      s ^ 2 * C * x ^ 2 + D) :
    let L (y : RepeatSlot A k → ℝ) :=
      (s * signInterpolate q (fun j => expectation (uniformVec (Fin (k j)))
        (fun r => y ⟨j, r⟩)) - ∑ i, b i * m i) ^ 2
    let T (x : ι → ℝ) := (q (fun j => x j) - ∑ i, b i * x i) ^ 2
    let ν := Measure.pi fun l : RepeatSlot A k => P l.1
    Integrable L ν ∧ Integrable T (Measure.pi R) ∧
      ((∀ i ∈ A, b i ≠ 0 → 1 < C * k i) →
        (∫ y, L y ∂ν) ≤ s ^ 2 * C * ((∫ x, T x ∂Measure.pi R) +
          ∑ i, charge A k b C i * v i) + D) := by
  intro L T ν
  obtain ⟨a, ha, he⟩ := expansion A (fun x => q x - ∑ i, b i * m i) m
  simp_rw [interpolate_shift] at he
  have hg (x : ↥A → ℝ) : signInterpolate (fun y => s * q y) x = s * signInterpolate q x :=
    expectation_const_mul _ _ _
  have he' (z : ι → ℝ) :
      signInterpolate (fun y => s * q y) (fun j => m j + z j) - (∑ i, b i * m i) =
      evaluate (adjust s ((s - 1) * (∑ i, b i * m i)) a) z := by
    rw [evaluate_adjust, ← he, hg]
    ring
  have hs := sampled_energy hP hk hm he'
  simp_rw [hg] at hs
  have ht := exact_energy hr hrm hrv he
  refine ⟨hs.1, ht.1, fun hg => ?_⟩
  rw [hs.2, ht.2]

  have hw (i : ι) : 0 ≤ Var[fun t => t; P i] / k i ∧
      Var[fun t => t; P i] / k i ≤ v i := by
    have hN := ProbabilityTheory.variance_nonneg (fun t => t) (P i)
    refine ⟨div_nonneg hN (by positivity), le_trans ?_ (hvar i)⟩
    by_cases hi : k i = 0
    · simpa only [hi, Nat.cast_zero, div_zero] using hN
    · exact div_le_self hN (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi)
  exact energy_le ha hk hC hw
    (fun i _ => div_le_div_of_nonneg_right (hvar i) (by positivity)) hg (h0 _)

/-- The unscaled estimate leaves the constant coefficient unchanged. -/
theorem heterogeneous_row {P R : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (R i)]
    (hP : ∀ i, MemLp (fun t => t) 2 (P i)) {m v : ι → ℝ}
    (hm : ∀ i, m i = ∫ t, t ∂P i) (hr : ∀ i, R i {1, -1} = 1)
    (hrm : ∀ i, (∫ t, t ∂R i) = m i)
    (hrv : ∀ i, (∫ t, (t - m i) ^ 2 ∂R i) = v i)
    (hvar : ∀ i, Var[fun t => t; P i] ≤ v i)
    {A : Finset ι} {k : ι → ℕ} (hk : ∀ i ∈ A, 0 < k i)
    {C : ℝ} (hC : 1 ≤ C) (b : ι → ℝ) (q : (↥A → ℝ) → ℝ) :
    let L (y : RepeatSlot A k → ℝ) :=
      (signInterpolate q (fun j => expectation (uniformVec (Fin (k j)))
        (fun r => y ⟨j, r⟩)) - ∑ i, b i * m i) ^ 2
    let T (x : ι → ℝ) := (q (fun j => x j) - ∑ i, b i * x i) ^ 2
    let ν := Measure.pi fun l : RepeatSlot A k => P l.1
    Integrable L ν ∧ Integrable T (Measure.pi R) ∧
      ((∀ i ∈ A, b i ≠ 0 → 1 < C * k i) →
        (∫ y, L y ∂ν) ≤ C * ((∫ x, T x ∂Measure.pi R) +
          ∑ i, charge A k b C i * v i)) := by
  have h0 (x : ℝ) : ((1 : ℝ) * x + (1 - 1) * (∑ i, b i * m i)) ^ 2 ≤
      1 ^ 2 * C * x ^ 2 + 0 := by
    simpa using le_mul_of_one_le_left (sq_nonneg x) hC
  simpa only [one_mul, one_pow, add_zero] using
    scaled_row hP hm hr hrm hrv hvar hk hC b q h0

end RepeatAnalysis

end

end RepeatedMeasurements.Statistics.Estimation
