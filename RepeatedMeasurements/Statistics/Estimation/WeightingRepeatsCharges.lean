module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsExpansion
import Mathlib.Tactic

@[expose] public section

/-! # The cost of each singleton in the product expansion -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

namespace RepeatAnalysis

open RepeatedMeasurements.Foundations.Choice (boolSign)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The signed charge against variance at a single site. An unobserved
site contributes the negative of its squared target coefficient. -/
def charge (A : Finset ι) (k : ι → ℕ) (b : ι → ℝ) (C : ℝ) (i : ι) : ℝ :=
  (if i ∈ A then b i ^ 2 / (C * k i - 1) else 0) - (if i ∈ A then 0 else b i ^ 2)

private theorem singleton_square (x b K : ℝ) (h : 1 < K) :
    x ^ 2 / K ≤ (x - b) ^ 2 + b ^ 2 / (K - 1) := by
  have hp : 0 < K := zero_lt_one.trans h
  have hd : 0 < K - 1 := by linarith
  field_simp
  nlinarith only [sq_nonneg ((K - 1) * x - K * b)]

private theorem singleton_charge {x b v w C k : ℝ}
    (hw : w ≤ v) (hv : 0 ≤ v) (hk : 0 < k) (hC : 1 ≤ C)
    (hvar : w ≤ v / k) (h : b ≠ 0 → 1 < C * k) :
    x ^ 2 * w ≤ C * ((x - b) ^ 2 * v + b ^ 2 / (C * k - 1) * v) := by
  by_cases hb : b = 0
  · simp only [hb, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, zero_mul, add_zero]
    exact (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans
      (le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) hv) hC)
  have hp : 0 < C := zero_lt_one.trans_le hC
  calc
    _ ≤ x ^ 2 * (v / k) := mul_le_mul_of_nonneg_left hvar (sq_nonneg _)
    _ = C * (x ^ 2 / (C * k) * v) := by field_simp
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (singleton_square _ _ _ (h hb)) hv) hp.le

/-- Transform a polynomial under a scalar rescaling and an additive constant. -/
def adjust (s t : ℝ) (a : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  s * a S + if S = ∅ then t else 0

theorem evaluate_adjust (s t : ℝ) (a : Finset ι → ℝ) (z : ι → ℝ) :
    evaluate (adjust s t a) z = s * evaluate a z + t := by
  simp [evaluate, adjust, add_mul, sum_add_distrib, ite_mul, mul_sum, mul_assoc]

/-- The constant term can be rescaled or shifted. A correction for this
term suffices, in addition to the charges for the singletons. -/
theorem energy_adjust {a : Finset ι → ℝ} {b v w δ : ι → ℝ} {C s t D : ℝ}
    (hC : 1 ≤ C) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ v i)
    (hi : ∀ i, a {i} ^ 2 * w i ≤ C * ((a {i} - b i) ^ 2 * v i + δ i * v i))
    (h0 : (s * a ∅ + t) ^ 2 ≤ s ^ 2 * C * a ∅ ^ 2 + D) :
    energy (adjust s t a) w ≤
      s ^ 2 * C * (energy (subtractTarget a b) v + ∑ i, δ i * v i) + D := by
  let L (S : Finset ι) := ∑ i, if S = {i} then δ i * v i else 0
  have hl : (∑ S, L S) = ∑ i, δ i * v i := by
    unfold L
    rw [sum_comm]
    simp
  have hd : (∑ S : Finset ι, if S = ∅ then D else 0) = D := by simp
  have hv (i : ι) : 0 ≤ v i := (hw i).1.trans (hw i).2
  rw [← hl, energy, energy, ← sum_add_distrib, mul_sum, ← hd, ← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  by_cases hS : S = ∅
  · subst S
    simpa [adjust, subtractTarget, L, Finset.empty_ne_singleton] using h0
  simp only [adjust, ite_eq_right hS, add_zero, mul_pow]
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  by_cases hs : ∃ i, S = {i}
  · obtain ⟨i, rfl⟩ := hs
    simpa only [prod_singleton, subtractTarget_singleton,
      show L {i} = δ i * v i by simp [L]] using hi i
  · have hh (i : ι) : S ≠ {i} := fun h' => hs ⟨i, h'⟩
    have ht : subtractTarget a b S = a S := by simp [subtractTarget, hh]
    have he : L S = 0 := by simp [L, hh]
    rw [ht, he, add_zero]
    exact (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun i _ => (hw i).1) (fun i _ => (hw i).2)) (sq_nonneg _)).trans
      (le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) (prod_nonneg fun i _ => hv i)) hC)

/-- The variance correction using a real effective count. -/
def effectiveCharge (A : Finset ι) (k b : ι → ℝ) (C : ℝ) (i : ι) : ℝ :=
  (if i ∈ A then b i ^ 2 / (C * k i - 1) else 0) - (if i ∈ A then 0 else b i ^ 2)

/-- The variance bound uses a real effective count, permitting dependent
readings at a single site. -/
theorem energy_sites {A : Finset ι} {k : ι → ℝ} {C : ℝ} {b v w : ι → ℝ}
    {a : Finset ι → ℝ} (ha : ∀ S, ¬ S ⊆ A → a S = 0)
    (hk : ∀ i ∈ A, 0 < k i) (hC : 1 ≤ C)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ v i)
    (hvar : ∀ i ∈ A, w i ≤ v i / k i)
    (h : ∀ i ∈ A, b i ≠ 0 → 1 < C * k i)
    {s t D : ℝ} (h0 : (s * a ∅ + t) ^ 2 ≤ s ^ 2 * C * a ∅ ^ 2 + D) :
    energy (adjust s t a) w ≤
      s ^ 2 * C * (energy (subtractTarget a b) v + ∑ i, effectiveCharge A k b C i * v i) + D := by
  refine energy_adjust hC hw (fun i => ?_) h0
  by_cases hi : i ∈ A
  · have he : effectiveCharge A k b C i = b i ^ 2 / (C * k i - 1) := by simp [effectiveCharge, hi]
    rw [he]
    exact singleton_charge (hw i).2 ((hw i).1.trans (hw i).2) (hk i hi) hC (hvar i hi) (h i hi)
  · have he : a {i} = 0 := ha _ (by simpa using hi)
    rw [he]
    simp [effectiveCharge, hi]

/-- Only singleton terms need a variance correction for sample means. -/
theorem energy_le {A : Finset ι} {k : ι → ℕ} {C : ℝ} {b v w : ι → ℝ}
    {a : Finset ι → ℝ} (ha : ∀ S, ¬ S ⊆ A → a S = 0)
    (hk : ∀ i ∈ A, 0 < k i) (hC : 1 ≤ C)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ v i)
    (hvar : ∀ i ∈ A, w i ≤ v i / k i)
    (h : ∀ i ∈ A, b i ≠ 0 → 1 < C * k i)
    {s t D : ℝ} (h0 : (s * a ∅ + t) ^ 2 ≤ s ^ 2 * C * a ∅ ^ 2 + D) :
    energy (adjust s t a) w ≤
      s ^ 2 * C * (energy (subtractTarget a b) v + ∑ i, charge A k b C i * v i) + D := by
  exact energy_sites (k := fun i => (k i : ℝ)) ha (fun i hi => Nat.cast_pos.mpr (hk i hi))
    hC hw hvar h h0

/-- Sum the signed charges before using the frequency condition. -/
theorem mean_charge_nonpos {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    {A : Ω → Finset ι} {k : Ω → ι → ℕ} {b : Ω → ι → ℝ} {C : ℝ}
    (h : RepeatProfile p A b k C) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    (expectation p fun ω => ∑ i, charge (A ω) (k ω) (b ω) C i * v i) ≤ 0 := by
  rw [expectation_sum univ p (fun i ω => charge (A ω) (k ω) (b ω) C i * v i)]
  refine sum_nonpos fun i _ => ?_
  simp only [expectation_mul_const, charge, expectation_sub]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h i).2) (hv i)

end RepeatAnalysis

end

end RepeatedMeasurements.Statistics.Estimation
