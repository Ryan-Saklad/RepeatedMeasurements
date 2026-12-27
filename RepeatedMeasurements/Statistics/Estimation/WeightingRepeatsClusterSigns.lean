module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsClusterIffStatement
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsDependent
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsCluster
import Mathlib.Tactic
public import RepeatedMeasurements.Foundations.Probability.ProductMeasureCore

@[expose] public section

/-! # Exchangeable sign laws as full site sequences -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

open RepeatedMeasurements.Foundations.Choice

variable {K : ℕ} {r x : ℝ} {W : (Fin K → Bool) → ℝ}

/-- The finite exchangeable examples are admissible under the general
covariance constraint. The entire word is an atom in the site space. -/
theorem IsClusterSignLaw.admissible (h : IsClusterSignLaw K r x W) (ι : Type*) :
    ClusterReadings (fun _ : ι => toMeasure W h.prob)
      (fun _ j z => boolSign (z j)) (fun _ => x) r := by
  let μ := toMeasure W h.prob
  have hm (j : Fin K) : (∫ z, (boolSign (z j) : ℝ) ∂μ) = x :=
    (expectation_eq_integral h.prob _).symm.trans (h.mean j)
  refine ⟨fun _ => inferInstance, fun _ => h.unit, ?_, fun _ j => hm j, ?_, ?_⟩
  · intro i j
    apply MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    filter_upwards with z
    cases z j <;> simp
  · intro i j
    simp [boolSign_sq]
  · intro i j l hjl
    change cov[fun z => (boolSign (z j) : ℝ), fun z => boolSign (z l); μ] ≤ _
    unfold ProbabilityTheory.covariance
    rw [hm, hm]
    exact ((expectation_eq_integral h.prob _).symm.trans (h.pair j l hjl)).le

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A statistic of the observed words has the same expectation under
the full table and under the product over the selected sites only. -/
theorem restrict_product_expectation {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {w : Z → ℝ} (hw : IsProbVec w)
    (A : Finset ι) (f : (↥A → Z) → ℝ) :
    (∫ z : ι → Z, f (fun j => z j) ∂Measure.pi (fun _ => toMeasure w hw)) =
      expectation (tensor fun _ : ↥A => w) f := by
  let μ := toMeasure w hw
  let pick (z : ι → Z) (j : A) := z j
  have hp : Measurable pick := .of_eval fun _ => measurable_pi_apply _
  have he : (Measure.pi (fun _ : ι => μ)).map pick = Measure.pi (fun _ : ↥A => μ) := by
    have ind : iIndepFun (fun (i : ι) (y : ι → Z) => y i)
        (Measure.pi fun _ : ι => μ) :=
      iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
    have sub : iIndepFun (fun (j : ↥A) (y : ι → Z) => y j)
        (Measure.pi fun _ : ι => μ) := ind.precomp Subtype.val_injective
    exact (sub.map_fun_eq_pi_map (fun j => (measurable_pi_apply _).aemeasurable)).trans
      (congrArg Measure.pi (funext fun j => (measurePreserving_eval (fun _ => μ) (j : ι)).map_eq))
  rw [expectation_eq_integral (isProbVec_tensor (fun _ => hw)),
    toMeasure_tensor (fun _ : ↥A => hw), ← he,
    integral_map hp.aemeasurable Measurable.of_discrete.aestronglyMeasurable]

theorem IsClusterSignLaw.restrict_expectation (h : IsClusterSignLaw K r x W)
    (A : Finset ι) (f : (↥A → Fin K → Bool) → ℝ) :
    (∫ z : ι → Fin K → Bool, f (fun j => z j) ∂Measure.pi (fun _ => toMeasure W h.prob)) =
      expectation (tensor fun _ : ↥A => W) f :=
  restrict_product_expectation h.prob A f

end

end RepeatedMeasurements.Statistics.Estimation
