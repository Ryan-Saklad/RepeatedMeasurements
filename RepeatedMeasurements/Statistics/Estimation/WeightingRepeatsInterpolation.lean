module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsProducts
import RepeatedMeasurements.Foundations.Probability.DrawnBy
import Mathlib.Tactic

@[expose] public section

/-! # Interpolation of an arbitrary sign rule and preservation of linear rules -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

namespace RepeatAnalysis

open RepeatedMeasurements.Foundations.Choice (boolSign)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem normalized (x : ι → ℝ) :
    IsRowNormalized (fun i => bernoulliVec ((1 + x i) / 2)) := by
  intro i
  simp only [Fintype.sum_bool, bernoulliVec_apply_false, bernoulliVec_apply_true]
  ring

theorem interpolate_shift (q : (ι → ℝ) → ℝ) (c : ℝ) (x : ι → ℝ) :
    signInterpolate (fun y => q y - c) x = signInterpolate q x - c := by
  unfold signInterpolate
  rw [expectation_sub, expectation_const_of_sum (tensor_normalized _ (normalized x))]

theorem continuous_interpolate (q : (ι → ℝ) → ℝ) : Continuous (signInterpolate q) := by
  unfold signInterpolate expectation tensor
  have hb (i : ι) (a : Bool) :
      Continuous (fun x : ι → ℝ => bernoulliVec ((1 + x i) / 2) a) := by
    cases a <;> simp only [bernoulliVec_apply_false, bernoulliVec_apply_true] <;> fun_prop
  fun_prop

/-- On a sign population only the observed bit string has nonzero weight. -/
theorem interpolate_sign (q : (ι → ℝ) → ℝ) (y : ι → ℝ) (hy : ∀ i, |y i| = 1) :
    signInterpolate q y = q y := by
  let π (i : ι) := bernoulliVec ((1 + y i) / 2)
  have hπ : IsRowNormalized π := normalized y
  refine Eq.trans ?_ (expectation_const_of_sum (tensor_normalized π hπ) (q y))
  refine sum_congr rfl fun σ _ => ?_
  by_cases he : (fun i => (boolSign (σ i) : ℝ)) = y
  · exact congrArg (tensor π σ * ·) (congrArg q he)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he
  have hw : tensor π σ = 0 := by
    apply prod_eq_zero (mem_univ i)
    dsimp at hi
    rcases eq_or_eq_neg_of_abs_eq (hy i) with h | h <;> cases hs : σ i <;>
      norm_num [h, hs] at hi <;> norm_num [π, h, hs, bernoulliVec]
  change tensor π σ * _ = tensor π σ * _
  rw [hw, zero_mul, zero_mul]

/-- Linear functions interpolate to themselves everywhere, including at
unbounded empirical means. This identity only uses normalization. -/
theorem interpolate_linear (w x : ι → ℝ) :
    signInterpolate (fun y => ∑ i, w i * y i) x = ∑ i, w i * x i := by
  let π (i : ι) := bernoulliVec ((1 + x i) / 2)
  unfold signInterpolate
  rw [expectation_sum univ (tensor π) (fun i σ => w i * boolSign (σ i))]
  refine sum_congr rfl fun i _ => ?_
  rw [expectation_const_mul, expectation_eval_tensor (normalized x) i (boolSign (R := ℝ))]
  simp only [expectation, Fintype.sum_bool, bernoulliVec_apply_false,
    bernoulliVec_apply_true, RepeatedMeasurements.Foundations.Choice.boolSign_true,
    RepeatedMeasurements.Foundations.Choice.boolSign_false]
  ring

variable {A : Finset ι}

omit [Fintype ι] in
theorem continuous_repeated {k : ι → ℕ} (q : (↥A → ℝ) → ℝ) :
    Continuous (fun y : RepeatSlot A k → ℝ => signInterpolate q fun j =>
      expectation (uniformVec (Fin (k j))) fun s => y ⟨j, s⟩) := by
  refine (continuous_interpolate q).comp ?_
  exact continuous_pi fun _ => by unfold expectation; fun_prop

end RepeatAnalysis

end

end RepeatedMeasurements.Statistics.Estimation
