module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedConditional
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerMatrix
import Mathlib.Tactic

@[expose] public section

/-! # Ordered sign experiments under the strict prediction bound -/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation

open Matrix Finset
open RepeatedMeasurements.Foundations.Choice RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

namespace OrderedExperiment.Sign

variable {K : ℕ} {R : Matrix (Fin K) (Fin K) ℝ}

/-- Simultaneous sign reversal. -/
def reverse (w : Fin K → Bool) : Fin K → Bool := fun i => !(w i)

theorem involutive : Function.Involutive (reverse (K := K)) := by
  intro w
  funext i
  simp [reverse]

theorem reverse_reading (i : Fin K) (w : Fin K → Bool) :
    reading i (reverse w) = - reading i w := boolSign_not _

theorem reverse_predictor (R : Matrix (Fin K) (Fin K) ℝ) (i : Fin K) (w : Fin K → Bool) :
    predictor R i (reverse w) = - predictor R i w := by
  simp [predictor, form, reverse_reading, sum_neg_distrib]

theorem invariant (R : Matrix (Fin K) (Fin K) ℝ) (w : Fin K → Bool) :
    stage R (le_refl K) (reverse w) = stage R (le_refl K) w := by
  simp [stage, reverse_reading, reverse_predictor]

/-- The symmetric measure on constant strings. -/
def constant (K : ℕ) : (Fin K → Bool) → ℝ :=
  pushMass (fun b : Bool => fun _ => b) (fun _ => 1 / 2)

theorem constant_integrate (f : (Fin K → Bool) → ℝ) :
    expectation (constant K) f =
      1 / 2 * f (fun _ => true) + 1 / 2 * f (fun _ => false) := by
  rw [constant, expectation, pushMass_integral, Fintype.sum_bool]

theorem signLaw (hR : R.PosDef) (hd : ∀ i, R i i = 1)
    (hp : ∀ j, (∑ i, |orderedPredictor R j i|) < 1) :
    LinearLaw R (stage R (le_refl K)) (constant K) reading := by
  refine ⟨positive hp, norm R, ?_, covariance hR hd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i => oddMoment _ _ reverse involutive (invariant R) (reverse_reading i)
  · intro i j l
    apply oddMoment _ _ reverse involutive (invariant R)
    intro w
    simp [reverse_reading]
  · rw [constant, pushMass_sum, Fintype.sum_bool]
    norm_num
  · intro i
    rw [constant_integrate]
    norm_num [reading]
  · intro i j
    rw [constant_integrate]
    norm_num [reading]
  · exact fun i => earlier (Nat.lt_succ_self i.val)
  · intro i f hf horth
    rw [conditional R i hf, predictor, form_right]
    exact sum_eq_zero fun j _ => by rw [horth _ j.isLt, mul_zero]

end OrderedExperiment.Sign

/-- All prefix precisions can be approached with one law of sign readings. -/
theorem weightingRepeatsOrderedSigns : WeightingRepeatsOrderedSigns := by
  intro K R hR hd hp
  apply (OrderedExperiment.Sign.signLaw hR hd hp).witness hR hd
  intro i w
  unfold OrderedExperiment.Sign.reading
  cases w i <;> simp

/-- The strictly feasible conditional linear family yields finite sign
counterexamples for every factor violating the effective-count test. -/
theorem weightingRepeatsOrderedSignLower : WeightingRepeatsOrderedSignLower := by
  intro K R hR hd hp
  exact weightingRepeatLowerMatrix_of_witness (by simp) (by simp)
    (fun _ hk hK => one_le_orderedPrecision hR hd hk hK)
    (weightingRepeatsOrderedSigns R hR hd hp)

end RepeatedMeasurements.Statistics.Estimation
