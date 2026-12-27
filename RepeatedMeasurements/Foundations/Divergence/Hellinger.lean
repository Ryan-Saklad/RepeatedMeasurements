module

public import RepeatedMeasurements.Foundations.Probability.Coupling
public import RepeatedMeasurements.Foundations.Probability.MassOverlapStatement
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-! # Hellinger affinity of finite weight vectors

`affinity p q = ∑ x, √(p x * q x)` is the Hellinger affinity (Bhattacharyya
coefficient) of two finite weight vectors. For probability vectors it lies in
`[0, 1]`, the squared Hellinger distance is `1 - affinity p q`, it tensorizes over
independent products, and it controls total variation from both sides:
`1 - affinity p q ≤ TV(p, q)` and `TV(p, q)² + affinity p q² ≤ 1` (Le Cam, through
the common mass `massOverlap`), hence `TV(p, q)² ≤ 2 (1 - affinity p q)`.

Total variation is `RepeatedMeasurements.Foundations.Probability.totalVariation`. -/
noncomputable section
namespace RepeatedMeasurements.Foundations.Divergence
open Real Set
open RepeatedMeasurements.Foundations.Probability (totalVariation IsProbVec massOverlap)
variable {X : Type*} [Fintype X]

/-- Hellinger affinity: `∑ x, √(p x * q x)`. -/
def affinity (p q : X → ℝ) := ∑ x, sqrt (p x*q x)

theorem affinity_bounds (p q : X → ℝ) (hp : IsProbVec p) (hq : IsProbVec q) :
    affinity p q ∈ Icc 0 1 := by
  obtain ⟨hp, pm⟩ := hp
  obtain ⟨hq, qm⟩ := hq
  refine ⟨Finset.sum_nonneg fun _ _ ↦ sqrt_nonneg _,?_⟩
  simpa [affinity,Real.sqrt_mul (hp _),pm,qm] using Real.sum_sqrt_mul_sqrt_le Finset.univ hp hq

/-- The common mass is the average total minus the total variation. No
hypothesis on the vectors. -/
theorem massOverlap_eq_half_sum_sub_totalVariation (p q : X → ℝ) :
    massOverlap p q = ((∑ x, p x) + ∑ x, q x) / 2 - totalVariation p q := by
  have h (x : X) : min (p x) (q x) = ((p x + q x) - |p x - q x|) / 2 := by
    rcases le_total (p x) (q x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  simp only [massOverlap, h, totalVariation, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring

/-- The pointwise maxima sum to the average total plus the total variation. -/
theorem sum_max_eq_half_sum_add_totalVariation (p q : X → ℝ) :
    ∑ x, max (p x) (q x) = ((∑ x, p x) + ∑ x, q x) / 2 + totalVariation p q := by
  have h (x : X) : max (p x) (q x) = ((p x + q x) + |p x - q x|) / 2 := by
    rcases le_total (p x) (q x) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  simp only [h, totalVariation, ← Finset.sum_div, Finset.sum_add_distrib]
  ring

/-- For nonnegative vectors the affinity is at least the common mass. -/
theorem massOverlap_le_affinity {p q : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    massOverlap p q ≤ affinity p q :=
  Finset.sum_le_sum fun x _ => Real.le_sqrt_of_sq_le (by
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (hp x) (hq x)) (hp x))

/-- For nonnegative vectors, the average total minus the total variation is at
most the affinity. -/
theorem half_sum_sub_totalVariation_le_affinity {p q : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ x, 0 ≤ q x) :
    ((∑ x, p x) + ∑ x, q x) / 2 - totalVariation p q ≤ affinity p q :=
  (massOverlap_eq_half_sum_sub_totalVariation p q).symm.le.trans (massOverlap_le_affinity hp hq)

/-- For probability vectors, the Hellinger deficit is at most the total variation. -/
theorem one_sub_affinity_le_totalVariation {p q : X → ℝ} (hp : IsProbVec p) (hq : IsProbVec q) :
    1 - affinity p q ≤ totalVariation p q := by
  have h := half_sum_sub_totalVariation_le_affinity hp.nonneg hq.nonneg
  rw [hp.sum_eq_one, hq.sum_eq_one] at h
  linarith

/-- Le Cam: for nonnegative vectors the squared affinity is at most the common
mass times the sum of the pointwise maxima. -/
theorem affinity_sq_le_massOverlap_mul_sum_max {p q : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ x, 0 ≤ q x) :
    affinity p q ^ 2 ≤ massOverlap p q * ∑ x, max (p x) (q x) :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => le_min (hp x) (hq x))
    (fun x _ => (hp x).trans (le_max_left _ _)) fun x _ => by
      rw [sq_sqrt (mul_nonneg (hp x) (hq x)), min_mul_max]

/-- For nonnegative vectors with average total `m`,
`totalVariation p q ^ 2 + affinity p q ^ 2 ≤ m ^ 2`. -/
theorem totalVariation_sq_add_affinity_sq_le {p q : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ x, 0 ≤ q x) :
    totalVariation p q ^ 2 + affinity p q ^ 2 ≤ (((∑ x, p x) + ∑ x, q x) / 2) ^ 2 := by
  have h := affinity_sq_le_massOverlap_mul_sum_max hp hq
  rw [massOverlap_eq_half_sum_sub_totalVariation, sum_max_eq_half_sum_add_totalVariation] at h
  nlinarith

/-- For probability vectors, `totalVariation p q ^ 2 + affinity p q ^ 2 ≤ 1`. -/
theorem totalVariation_sq_add_affinity_sq_le_one {p q : X → ℝ} (hp : IsProbVec p)
    (hq : IsProbVec q) : totalVariation p q ^ 2 + affinity p q ^ 2 ≤ 1 := by
  have h := totalVariation_sq_add_affinity_sq_le hp.nonneg hq.nonneg
  rw [hp.sum_eq_one, hq.sum_eq_one] at h
  linarith

/-- Squared total variation is at most twice the Hellinger deficit, a corollary of
`totalVariation_sq_add_affinity_sq_le_one` since `1 - a² ≤ 2 (1 - a)` on `[0, 1]`. -/
theorem tv_sq_le_hellinger (p q : X → ℝ) (hp : IsProbVec p) (hq : IsProbVec q) :
    (totalVariation p q)^2 ≤ 2*(1-affinity p q) := by
  have h := totalVariation_sq_add_affinity_sq_le_one hp hq
  obtain ⟨a0, a1⟩ := affinity_bounds p q hp hq
  nlinarith

/-- Independent ordered children tensorize the Hellinger affinity exactly. -/
theorem affinity_product (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (d : ℕ) :
    affinity (fun x : Fin d → X ↦ ∏ i, p (x i)) (fun x ↦ ∏ i, q (x i)) = (affinity p q)^d := by
  unfold affinity
  simp only [← Finset.prod_mul_distrib]
  simp_rw [sqrt_prod _ (fun i _ ↦ mul_nonneg (hp _) (hq _))]
  rw [← Fintype.prod_sum (fun (_ : Fin d) x ↦ sqrt (p x*q x))]
  simp

end RepeatedMeasurements.Foundations.Divergence
