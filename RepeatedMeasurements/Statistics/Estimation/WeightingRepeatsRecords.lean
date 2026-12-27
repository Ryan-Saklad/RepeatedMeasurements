module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsStatement
public import RepeatedMeasurements.Statistics.Estimation.WeightingOutcomes
import RepeatedMeasurements.Foundations.Probability.ProductBlocks
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

@[expose] public section

/-! # Full records and the variance of the averaged estimate -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

namespace RepeatPlan

variable {ι : Type*} [Fintype ι] {P : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (P i)]

/-- Start with independent full records, rearrange as site by replicate
and retain only the selected sites. This gives precisely the product
measure in outcomeError. -/
theorem map_selected_records (A : Finset ι) (P : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] (k : ℕ) :
    (Measure.pi fun _ : Fin k => Measure.pi P).map
      (fun y (l : ↥A × Fin k) => y l.2 l.1) =
        Measure.pi fun l : ↥A × Fin k => P l.1 := by
  let e (l : ↥A × Fin k) : Fin k × ι := (l.2, l.1)
  have he : Function.Injective e := by
    intro x y h
    exact Prod.ext (Subtype.ext (congrArg Prod.snd h)) (congrArg Prod.fst h)
  let pick (z : Fin k × ι → ℝ) (l : ↥A × Fin k) := z (e l)
  let stack (y : Fin k → ι → ℝ) (j : Fin k × ι) := y j.1 j.2
  have hp : Measurable pick := .of_eval fun l => measurable_pi_apply (e l)
  have hs : Measurable stack := .of_eval fun j =>
    (measurable_pi_apply j.2).comp (measurable_pi_apply j.1)
  change (Measure.pi fun _ : Fin k => Measure.pi P).map (pick ∘ stack) = _
  rw [← Measure.map_map hp hs]
  have hstack : (Measure.pi fun _ : Fin k => Measure.pi P).map stack =
      Measure.pi (fun j : Fin k × ι => P j.2) := map_uncurry_pi (fun j : Fin k × ι => P j.2)
  rw [hstack]
  exact map_comp_pi_of_injective (P := fun j : Fin k × ι => P j.2) he

private theorem variance_average {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {F : X → ℝ} (hF : MemLp F 2 μ)
    {k : ℕ} (hk : 0 < k) (c : ℝ) :
    (∫ y, ((∑ s : Fin k, (1 / (k : ℝ)) * F (y s)) - c) ^ 2
      ∂(Measure.pi fun _ : Fin k => μ)) =
        ((∫ y, F y ∂μ) - c) ^ 2 + 1 / (k : ℝ) * Var[F; μ] := by
  have hkr : (k : ℝ) ≠ 0 := by positivity
  rw [integral_sq_sum_apply_sub (P := fun _ : Fin k => μ)
    (F := fun _ y => 1 / (k : ℝ) * F y) (fun _ => hF.const_mul _) c]
  simp only [integral_const_mul, variance_const_mul, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- Exact bias and variance for the repeated estimate at a fixed draw.
The bias is taken against the means and the variance is divided by k. -/
theorem repeated_error {A : Finset ι} {Q : (↥A → ℝ) → ℝ}
    (hm : Measurable Q)
    (hQ : MemLp (fun y : ι → ℝ => Q fun j => y j) 2 (Measure.pi P))
    {k : ℕ} (hk : 0 < k) (c : ℝ) :
    (∫ y, ((∑ s : Fin k, (1 / (k : ℝ)) * Q (fun j => y (j, s))) - c) ^ 2
      ∂(Measure.pi fun l : ↥A × Fin k => P l.1)) =
      ((∫ y, Q (fun j => y j) ∂Measure.pi P) - c) ^ 2 +
      1 / (k : ℝ) * Var[fun y => Q (fun j => y j); Measure.pi P] := by
  let G (y : ↥A × Fin k → ℝ) := ((∑ s : Fin k, (1 / (k : ℝ)) * Q (fun j => y (j, s))) - c) ^ 2
  have hg : Measurable G := by
    unfold G
    fun_prop
  have hs : Measurable (fun (y : Fin k → ι → ℝ) (l : ↥A × Fin k) => y l.2 l.1) :=
    .of_eval fun l => (measurable_pi_apply _).comp (measurable_pi_apply _)
  rw [← map_selected_records A P k, integral_map hs.aemeasurable hg.aestronglyMeasurable]
  exact variance_average hQ hk c

end RepeatPlan

end

end RepeatedMeasurements.Statistics.Estimation
