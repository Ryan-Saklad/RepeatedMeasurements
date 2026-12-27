module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsHeterogeneousStatement
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

@[expose] public section

/-! # Second moments of expansions in orthogonal centered products -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

namespace RepeatAnalysis

open RepeatedMeasurements.Foundations.Choice (boolSign)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/- The product calculation is the classical orthogonality underlying
the Hoeffding decomposition and the biased Fourier expansion
(O'Donnell, Analysis of Boolean Functions, Chapter 8). Keeping the
factors unnormalized accommodates deterministic coordinates. -/

/-- Evaluate a polynomial in which every coordinate has degree at most one. -/
def evaluate (a : Finset ι → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ s, a s * ∏ i ∈ s, z i

/-- The squared norm of the polynomial in independent centered inputs
of coordinatewise variance v. -/
def energy (a : Finset ι → ℝ) (v : ι → ℝ) : ℝ :=
  ∑ s, a s ^ 2 * ∏ i ∈ s, v i

variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : (i : ι) → Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Z : (i : ι) → X i → ℝ}

/-- The product of two centered monomials has mean zero off the
diagonal and a product of variances on the diagonal. -/
theorem orthogonal_product (hZ : ∀ i, MemLp (Z i) 2 (μ i))
    (hc : ∀ i, (∫ x, Z i x ∂μ i) = 0) (s t : Finset ι) :
    let f := fun x : (i : ι) → X i => (∏ i ∈ s, Z i (x i)) * ∏ i ∈ t, Z i (x i)
    Integrable f (Measure.pi μ) ∧
      (∫ x, f x ∂Measure.pi μ) = if s = t then (∏ i ∈ s, ∫ z, Z i z ^ 2 ∂μ i) else 0 := by
  intro f
  let g (i : ι) (z : X i) :=
    (if i ∈ s then Z i z else 1) * (if i ∈ t then Z i z else 1)
  have hg (i : ι) : Integrable (g i) (μ i) := by
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
      simp only [g, hs, ht, ite_true, ite_false, one_mul, mul_one, ← sq]
    · exact (hZ i).integrable_sq
    · exact (hZ i).integrable one_le_two
    · exact (hZ i).integrable one_le_two
    · exact integrable_const _

  have hf : f = fun x => ∏ i, g i (x i) := by
    funext x
    unfold f g
    rw [prod_mul_distrib, Fintype.prod_ite_mem s (fun i => Z i (x i)),
      Fintype.prod_ite_mem t (fun i => Z i (x i))]
  rw [hf]
  refine ⟨Integrable.fintype_prod_dep hg, ?_⟩
  rw [integral_fintype_prod_eq_prod g]
  by_cases h : s = t
  · subst t
    rw [ite_eq_left rfl, ← Fintype.prod_ite_mem s (fun i => ∫ z, Z i z ^ 2 ∂μ i)]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s <;> simp [g, hi, sq]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
      by_contra! hh
      exact h (Finset.ext hh)
    apply prod_eq_zero (mem_univ i)
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all only
      [g, ite_true, ite_false, one_mul, mul_one, iff_self, not_true_eq_false]

/-- Parseval for a multilinear polynomial of centered, independent
real variables with possibly different second moments. -/
theorem integrated_energy (hZ : ∀ i, MemLp (Z i) 2 (μ i))
    (hc : ∀ i, (∫ x, Z i x ∂μ i) = 0) (a : Finset ι → ℝ) :
    Integrable (fun x => evaluate a (fun i => Z i (x i)) ^ 2) (Measure.pi μ) ∧
      (∫ x, evaluate a (fun i => Z i (x i)) ^ 2 ∂Measure.pi μ) =
        energy a (fun i => ∫ z, Z i z ^ 2 ∂μ i) := by
  let f (s t : Finset ι) (x : (i : ι) → X i) :=
    (a s * a t) * ((∏ i ∈ s, Z i (x i)) * ∏ i ∈ t, Z i (x i))
  have hi (s t : Finset ι) : Integrable (f s t) (Measure.pi μ) :=
    (orthogonal_product hZ hc s t).1.const_mul _
  have he : (fun x : (i : ι) → X i => evaluate a (fun i => Z i (x i)) ^ 2) =
      fun x => ∑ s, ∑ t, f s t x := by
    funext x
    simp only [evaluate, f, sq, sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he]
  have hm (s : Finset ι) (_ : s ∈ univ) : Integrable (fun x => ∑ t, f s t x) (Measure.pi μ) :=
    integrable_finsetSum _ fun t _ => hi s t
  refine ⟨integrable_finsetSum _ hm, ?_⟩
  rw [integral_finsetSum _ hm]
  refine sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum _ (fun t _ => hi s t)]
  simp_rw [f, integral_const_mul, (orthogonal_product hZ hc _ _).2]
  simp [mul_ite, sq]

end RepeatAnalysis

end

end RepeatedMeasurements.Statistics.Estimation
