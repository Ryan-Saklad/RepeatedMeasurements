module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsMarginals
import Mathlib.Tactic

@[expose] public section

/-! # Exact and repeated risks expressed in the same coefficients -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

namespace RepeatAnalysis

open RepeatedMeasurements.Foundations.Choice (boolSign)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {A : Finset ι} {q : (↥A → ℝ) → ℝ} {a : Finset ι → ℝ} {b m v : ι → ℝ}

/-- In the exact sign problem the centered target affects only singleton
coefficients. The constant term already subtracts the target of the means. -/
theorem exact_energy {R : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (R i)]
    (hr : ∀ i, R i {1, -1} = 1) (hm : ∀ i, (∫ t, t ∂R i) = m i)
    (hv : ∀ i, (∫ t, (t - m i) ^ 2 ∂R i) = v i)
    (he : ∀ z : ι → ℝ, signInterpolate q (fun j => m j + z j) -
      (∑ i, b i * m i) = evaluate a z) :
    let L (y : ι → ℝ) := (q (fun j => y j) - ∑ i, b i * y i) ^ 2
    Integrable L (Measure.pi R) ∧
    (∫ y, L y ∂Measure.pi R) = energy (subtractTarget a b) v := by
  intro L
  let Z (i : ι) (t : ℝ) := t - m i
  have hs (i : ι) := RepeatPlan.abs_one_of_signs (hr i)
  have ht (i : ι) : MemLp (fun t => t) 2 (R i) :=
    .of_bound (by fun_prop) 1 ((hs i).mono fun _ h => h.le)
  have hz (i : ι) : MemLp (Z i) 2 (R i) := (ht i).sub (memLp_const _)
  have hc (i : ι) : (∫ t, Z i t ∂R i) = 0 := by
    unfold Z
    rw [integral_sub ((ht i).integrable one_le_two) (integrable_const _), hm]
    simp
  have hall : ∀ᵐ y ∂Measure.pi R, ∀ i, |y i| = 1 :=
    ae_all_iff.2 fun i => (measurePreserving_eval R i).quasiMeasurePreserving.ae (hs i)

  have heq : L =ᵐ[Measure.pi R] fun y => evaluate (subtractTarget a b) (fun i => Z i (y i)) ^ 2 := by
    filter_upwards [hall] with y hy
    have hshift : (fun j : ↥A => m j + Z j (y j)) = fun j : ↥A => y j := by
      ext j
      simp [Z]
    dsimp only [L]
    rw [evaluate_subtractTarget, ← he, hshift, interpolate_sign q (fun j => y j) (fun j => hy j)]
    simp only [Z, mul_sub, sum_sub_distrib]
    ring
  have ha := integrated_energy hz hc (subtractTarget a b)
  have hv' : (fun i => ∫ t, Z i t ^ 2 ∂R i) = v := funext hv
  exact ⟨ha.1.congr heq.symm, (integral_congr_ae heq).trans
    (ha.2.trans (congrArg (energy (subtractTarget a b)) hv'))⟩

/-- The same polynomial coefficients at the empirical means. Each variance
is divided by its own sample count. Counts are positive only where used. -/
theorem sampled_energy {P : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (P i)]
    (hP : ∀ i, MemLp (fun t => t) 2 (P i)) {k : ι → ℕ} (hk : ∀ i ∈ A, 0 < k i)
    (hm : ∀ i, m i = ∫ t, t ∂P i)
    (he : ∀ z : ι → ℝ, signInterpolate q (fun j => m j + z j) -
      (∑ i, b i * m i) = evaluate a z) :
    let L (y : RepeatSlot A k → ℝ) :=
      (signInterpolate q (fun j => expectation (uniformVec (Fin (k j)))
        (fun r => y ⟨j, r⟩)) - ∑ i, b i * m i) ^ 2
    let ν := Measure.pi fun l : RepeatSlot A k => P l.1
    Integrable L ν ∧
    (∫ y, L y ∂ν) = energy a (fun i => Var[fun t => t; P i] / k i) := by
  intro L ν
  let R (i : ι) := Measure.pi fun _ : Fin (k i) => P i
  let Z (i : ι) (y : Fin (k i) → ℝ) := deviation (m i) y
  let pick (y : (i : ι) → Fin (k i) → ℝ) (l : RepeatSlot A k) := y l.1 l.2
  have hp : Measurable pick := .of_eval fun l =>
    (measurable_pi_apply l.2).comp (measurable_pi_apply (l.1 : ι))
  have hl : Measurable L :=
    (((continuous_repeated (k := k) q).measurable.sub_const _).pow_const 2)
  have hν : (Measure.pi R).map pick = ν := map_repeat_slots A k P
  have hz (i : ι) : MemLp (Z i) 2 (R i) ∧ (∫ y, Z i y ∂R i) = 0 ∧
      (∫ y, Z i y ^ 2 ∂R i) = Var[fun t => t; P i] / k i := by
    unfold Z R
    rw [hm]
    exact moments_deviation (hP i) (k i)
  have hL : L ∘ pick = fun y => evaluate a (fun i => Z i (y i)) ^ 2 := by
    funext y
    have hshift : (fun j : ↥A => m j + Z j (y j)) =
        fun j : ↥A => expectation (uniformVec (Fin (k j))) (y j) :=
      funext fun j => mean_add_deviation _ (hk j j.property) (y j)
    rw [← he, hshift]
    rfl
  have ha := integrated_energy (fun i => (hz i).1) (fun i => (hz i).2.1) a
  have hv : (fun i => ∫ y, Z i y ^ 2 ∂R i) = fun i => Var[fun t => t; P i] / k i :=
    funext fun i => (hz i).2.2
  rw [← hν, integrable_map_measure hl.aestronglyMeasurable hp.aemeasurable,
    integral_map hp.aemeasurable hl.aestronglyMeasurable]
  change Integrable (L ∘ pick) (Measure.pi R) ∧ (∫ y, (L ∘ pick) y ∂Measure.pi R) = _
  rw [hL, ← hv]
  exact ha

end RepeatAnalysis

end

end RepeatedMeasurements.Statistics.Estimation
