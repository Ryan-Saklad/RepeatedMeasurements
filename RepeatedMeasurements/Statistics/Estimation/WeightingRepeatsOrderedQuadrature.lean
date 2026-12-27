module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedFactor
public import RepeatedMeasurements.Foundations.Choice.BitSign
public import RepeatedMeasurements.Foundations.Probability.DrawnBy
import Mathlib.Tactic

@[expose] public section

/-! # Signed quadrature for the ternary experiment

The nodes are zero, minus two and two. The rule integrates every
quadratic with prescribed first two raw moments. For the correction
we use the Lagrange weights for point evaluation and their tensor
products. Negative weights are permitted in this auxiliary rule.
-/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation.OrderedExperiment.Ternary

open Matrix Finset
open RepeatedMeasurements.Foundations.Choice RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

variable {K : ℕ}

/-- Real innovation on a ternary alphabet. -/
def value : Option Bool → ℝ
  | none => 0
  | some b => 2 * boolSign b

/-- Evaluation of a quadratic using its first two moments. -/
def rule (u v : ℝ) : Option Bool → ℝ
  | none => 1 - v / 4
  | some b => v / 8 + u * boolSign b / 4

theorem normalized (u v : ℝ) : ∑ a, rule u v a = 1 := by
  simp [rule, Fintype.sum_option]
  ring

theorem first (u v : ℝ) : expectation (rule u v) value = u := by
  simp [rule, value, expectation, Fintype.sum_option]
  ring

theorem second (u v : ℝ) : expectation (rule u v) (fun a => value a * value a) = v := by
  simp [rule, value, expectation, Fintype.sum_option]
  ring

/-- Product quadrature. -/
def product (u v : Fin K → ℝ) :=
  tensor (fun i => rule (u i) (v i))

theorem norm (u v : Fin K → ℝ) : ∑ w, product u v w = 1 :=
  tensor_normalized _ (fun _ => normalized _ _)

theorem integrate (u v : Fin K → ℝ) (i : Fin K) :
    expectation (product u v) (fun w => value (w i)) = u i := by
  unfold product
  rw [expectation_eval_tensor (fun j => normalized (u j) (v j)) i value, first]

theorem integrate_pair (u v : Fin K → ℝ) (i j : Fin K) :
    expectation (product u v) (fun w => value (w i) * value (w j)) =
      if i = j then v i else u i * u j := by
  let p := fun j => rule (u j) (v j)
  have h (l : Fin K) : ∑ a, p l a = 1 := normalized _ _
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, product,
      expectation_eval_tensor (fun j => normalized (u j) (v j)) i (fun a => value a * value a),
      second]
  rw [ite_eq_right hij]
  have hm : meanOver p i (fun w => value (w i) * value (w j)) =
      fun w => u i * value (w j) := by
    funext w
    simp only [meanOver, Function.update_self, Function.update_of_ne (Ne.symm hij)]
    rw [expectation_mul_const, show expectation (p i) value = u i from first _ _]
  change expectation (tensor p) _ = _
  rw [← expectation_meanOver (π := p) (i := i) (h i), hm, expectation_const_mul]
  exact congrArg (u i * ·) (integrate u v j)

/-- Tensor-product evaluation at a vector h, exact through degree two
in each coordinate. -/
def point (h : Fin K → ℝ) := product h (fun i => h i ^ 2)

/-- Average the evaluations at h and its negative. -/
def correction (h : Fin K → ℝ) (w : Fin K → Option Bool) : ℝ :=
  (point h w + point (-h) w) / 2

theorem correction_norm (h : Fin K → ℝ) : ∑ w, correction h w = 1 := by
  simp only [correction, ← sum_div, sum_add_distrib, point, norm]
  norm_num

theorem correction_integral (h : Fin K → ℝ) (f : (Fin K → Option Bool) → ℝ) :
    expectation (correction h) f = (expectation (point h) f + expectation (point (-h)) f) / 2 := by
  simp only [correction, expectation, div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib]

theorem correction_mean (h : Fin K → ℝ) (i : Fin K) :
    expectation (correction h) (fun w => value (w i)) = 0 := by
  simp only [correction_integral, point, integrate, Pi.neg_apply, add_neg_cancel, zero_div]

theorem correction_pair (h : Fin K → ℝ) (i j : Fin K) :
    expectation (correction h) (fun w => value (w i) * value (w j)) = vecMulVec h h i j := by
  rw [correction_integral]
  by_cases hij : i = j
  · subst j
    simp only [point, integrate_pair, ite_true, Pi.neg_apply, vecMulVec_apply]
    ring
  · simp only [point, integrate_pair, hij, ite_false, Pi.neg_apply, vecMulVec_apply]
    ring

theorem loaded_correction (B : Matrix (Fin K) (Fin K) ℝ) (h : Fin K → ℝ)
    (hh : B *ᵥ h = fun _ => 1) (i j : Fin K) :
    expectation (correction h) (fun w => loaded B value i w * loaded B value j w) = 1 := by
  rw [loaded_second B (correction_pair h), vecMulVec_mul, mul_vecMulVec,
    vecMul_transpose, hh, vecMulVec_apply, one_mul]

/-- Independent ternary innovations of mean zero and variance one. -/
def base (K : ℕ) := product (0 : Fin K → ℝ) (fun _ => 1)

theorem positive (w : Fin K → Option Bool) : 0 < base K w := by
  unfold base product tensor
  apply prod_pos
  intro i _
  change 0 < rule 0 1 (w i)
  cases w i <;> norm_num [rule]

theorem centered (i : Fin K) : expectation (base K) (fun w => value (w i)) = 0 :=
  integrate _ _ i

theorem independent (i j : Fin K) :
    expectation (base K) (fun w => value (w i) * value (w j)) =
      (1 : Matrix (Fin K) (Fin K) ℝ) i j := by
  simp [base, integrate_pair, Matrix.one_apply]

/-- Reflection exchanges the two nonzero nodes. -/
def flipNode := Option.map Bool.not

theorem involutive : Function.Involutive flipNode := by
  intro a
  cases a <;> simp [flipNode]

theorem odd (a : Option Bool) : value (flipNode a) = - value a := by
  cases a <;> simp [value, flipNode, boolSign_not]

theorem invariant (a : Option Bool) : rule 0 1 (flipNode a) = rule 0 1 a := by
  cases a <;> simp [rule, flipNode]

theorem single (i : Fin K) (w : Fin K → Option Bool) :
    base K (reflect flipNode i w) = base K w := by
  unfold base product tensor
  apply prod_congr rfl
  intro j _
  by_cases hj : j = i <;> simp [reflect, hj, invariant]

theorem symmetric (w : Fin K → Option Bool) :
    base K (flipNode ∘ w) = base K w := by
  simp [base, product, tensor, invariant]

end RepeatedMeasurements.Statistics.Estimation.OrderedExperiment.Ternary
