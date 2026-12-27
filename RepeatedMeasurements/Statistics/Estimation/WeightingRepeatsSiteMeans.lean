module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsCharges
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsExact
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

@[expose] public section

/-! # Independent blocks and the precision of a site mean -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

namespace RepeatAnalysis

open RepeatedMeasurements.Foundations.Choice (boolSign)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Center each reading before averaging. If a site is not sampled and
has count zero the empty sum contributes zero. -/
def deviation (m : ℝ) {k : ℕ} (y : Fin k → ℝ) : ℝ :=
  expectation (uniformVec (Fin k)) fun j => y j - m

theorem mean_add_deviation (m : ℝ) {k : ℕ} (hk : 0 < k) (y : Fin k → ℝ) :
    m + deviation m y = expectation (uniformVec (Fin k)) y := by
  let _ : NeZero k := ⟨hk.ne'⟩
  rw [deviation, expectation_sub, expectation_const_of_sum isProbVec_uniformVec.sum_eq_one]
  ring

theorem moments_deviation {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : MemLp (fun t => t) 2 P) (k : ℕ) :
    let m := ∫ t, t ∂P
    let μ := Measure.pi fun _ : Fin k => P
    MemLp (deviation m) 2 μ ∧
    (∫ y, deviation m y ∂μ) = 0 ∧
    (∫ y, deviation m y ^ 2 ∂μ) = Var[fun t => t; P] / k := by
  intro m μ
  let F (i : Fin k) (t : ℝ) := uniformVec (Fin k) i * (t - m)
  have hi (i : Fin k) : MemLp (F i) 2 P :=
    (hP.sub (memLp_const m)).const_mul _
  have hz (i : Fin k) : (∫ t, F i t ∂P) = 0 := by
    unfold F
    rw [integral_const_mul, integral_sub (hP.integrable one_le_two) (integrable_const _)]
    simp [m]
  have hall (i : Fin k) : MemLp (fun y : Fin k → ℝ => F i (y i)) 2 μ :=
    (hi i).comp_measurePreserving (measurePreserving_eval _ i)
  refine ⟨memLp_finsetSum univ fun i _ => hall i, ?_, ?_⟩
  · change (∫ y, ∑ i, F i (y i) ∂μ) = 0
    rw [integral_finsetSum _ fun i _ => (hall i).integrable one_le_two]
    exact sum_eq_zero fun i _ => (integral_comp_eval (μ := fun _ : Fin k => P)
      (i := i) (f := F i) (hi i).aestronglyMeasurable).trans (hz i)

  · have hs := integral_sq_sum_apply_sub (P := fun _ : Fin k => P) (F := F) hi 0
    simp only [hz, sum_const_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at hs
    refine hs.trans ?_
    have hv (i : Fin k) : Var[F i; P] =
        (1 / (k : ℝ)) ^ 2 * Var[fun t => t; P] := by
      unfold F
      rw [variance_const_mul, uniformVec_apply, Fintype.card_fin]
      exact congrArg ((1 / (k : ℝ)) ^ 2 * ·) (variance_sub_const hP.aestronglyMeasurable m)
    simp only [hv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hk : k = 0
    · simp [hk]
    · field_simp

omit [DecidableEq ι] in
/-- Restrict a hypothetical full table of independent readings to the
sites actually sampled. The table may have different row lengths. -/
theorem map_repeat_slots (A : Finset ι) (k : ι → ℕ)
    (P : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] :
    (Measure.pi fun i => Measure.pi (fun _ : Fin (k i) => P i)).map
      (fun x (l : RepeatSlot A k) => x l.1 l.2) =
        Measure.pi fun l : RepeatSlot A k => P l.1 := by
  let E := (MeasurableEquiv.piCurry (fun i (_ : Fin (k i)) => ℝ)).symm
  let e (l : RepeatSlot A k) : (i : ι) × Fin (k i) := ⟨l.1, l.2⟩
  have he : Function.Injective e := by
    rintro ⟨⟨i, hi⟩, r⟩ ⟨⟨j, hj⟩, s⟩ h
    change (⟨i, r⟩ : (u : ι) × Fin (k u)) = ⟨j, s⟩ at h
    cases h
    rfl
  let pick (y : ((i : ι) × Fin (k i)) → ℝ) (l : RepeatSlot A k) := y (e l)
  have hp : Measurable pick := .of_eval fun _ => measurable_pi_apply _
  have hs : (Measure.pi fun i => Measure.pi (fun _ : Fin (k i) => P i)).map E =
      Measure.pi (fun l : (i : ι) × Fin (k i) => P l.1) := by
    simpa only [Measure.infinitePi_eq_pi] using
      Measure.infinitePi_map_piCurry_symm (fun (i : ι) (_ : Fin (k i)) => P i)
  change (Measure.pi fun i => Measure.pi (fun _ : Fin (k i) => P i)).map (pick ∘ E) = _
  rw [← Measure.map_map hp E.measurable, hs]
  exact map_comp_pi_of_injective (P := fun l : (i : ι) × Fin (k i) => P l.1) he

end RepeatAnalysis

end

end RepeatedMeasurements.Statistics.Estimation
