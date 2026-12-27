module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsUrn
import Mathlib.Tactic

@[expose] public section

/-! # A quadratic tilt of the Pólya law compatible with every prefix -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

namespace RepeatUrn

open RepeatedMeasurements.Foundations.Choice

variable {r : ℝ} {k : ℕ}

/-- The derivative at zero of the relative mass. -/
def first (r : ℝ) (k : ℕ) (s : ℝ) : ℝ := s / effect r k

/-- A second-order correction keeping correlations constant as the
mean changes. It is centered under every step of the base law. -/
def second (r : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  (1 + 2 * r) * (s ^ 2 - k * effect r k) / (2 * effect r k * effect r (k + 1))

def relative (r x : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  1 + x * first r k s + x ^ 2 * second r k s

/-- A single exchangeable family. Finite maximum length allows the
neighborhood of zero to depend on that length. -/
def mass (r : ℝ) (k : ℕ) (x : ℝ) (y : Fin k → Bool) : ℝ :=
  base r k y * relative r x k (signs y)

@[simp] theorem relative_zero (r : ℝ) (k : ℕ) (s : ℝ) : relative r 0 k s = 1 := by
  simp [relative]

@[simp] theorem mass_zero (r : ℝ) (k : ℕ) (y : Fin k → Bool) : mass r k 0 y = base r k y := by
  simp [mass]

theorem mass_permute (hr : 0 ≤ r) (x : ℝ) (e : Equiv.Perm (Fin k)) (y : Fin k → Bool) :
    mass r k x (y ∘ e) = mass r k x y := by
  have hs : signs (y ∘ e) = signs y := Equiv.sum_comp e fun i => (boolSign (y i) : ℝ)
  unfold mass base
  rw [hs, word_eq hr (e.ofFn_comp_perm y)]

theorem step_total (r : ℝ) (k : ℕ) (s : ℝ) : step r k s true + step r k s false = 1 := by
  simp only [step, boolSign_true, boolSign_false]
  ring

theorem first_step (hr : 0 ≤ r) (hk : 0 < k) (s : ℝ) :
    step r k s true * first r (k + 1) (s + 1) +
      step r k s false * first r (k + 1) (s + -1) = first r k s := by
  have h := effect_pos hr hk
  have h' : 0 < effect r k + r := by positivity
  simp only [step, first, boolSign_true, boolSign_false, effect_succ]
  field_simp
  ring

theorem second_step (hr : 0 ≤ r) (hk : 0 < k) (s : ℝ) :
    step r k s true * second r (k + 1) (s + 1) +
      step r k s false * second r (k + 1) (s + -1) = second r k s := by
  have h := effect_pos hr hk
  have h' : 0 < effect r k + r := by positivity
  have h'' : 0 < effect r k + r + r := by positivity
  simp only [step, second, boolSign_true, boolSign_false, effect_succ, Nat.cast_add, Nat.cast_one]
  field_simp
  unfold effect
  ring

/-- Restricting the tilt after one more observation gives the current
tilt. Both coefficients satisfy the same consistency equation. -/
theorem relative_step (hr : 0 ≤ r) (x : ℝ) (y : Fin k → Bool) :
    step r k (signs y) true * relative r x (k + 1) (signs y + 1) +
      step r k (signs y) false * relative r x (k + 1) (signs y + -1) =
        relative r x k (signs y) := by
  rcases k with _ | k
  · simp [signs, step, relative, first, second]
    ring
  · unfold relative
    linear_combination step_total r (k + 1) (signs y) +
      x * first_step hr (Nat.succ_pos k) (signs y) +
      x ^ 2 * second_step hr (Nat.succ_pos k) (signs y)

theorem signs_snoc (y : Fin k → Bool) (u : Bool) :
    signs (Fin.snoc y u) = signs y + boolSign u := by
  rw [signs, Fin.sum_univ_castSucc]
  simp [signs]

theorem mass_step (hr : 0 ≤ r) (x : ℝ) (y : Fin k → Bool) :
    mass r (k + 1) x (Fin.snoc y true) + mass r (k + 1) x (Fin.snoc y false) =
      mass r k x y := by
  simp only [mass, base_snoc hr, signs_snoc, boolSign_true, boolSign_false,
    mul_assoc, ← mul_add]
  rw [relative_step hr]

theorem restrict_one (hr : 0 ≤ r) (x : ℝ) (f : (Fin k → Bool) → ℝ) :
    expectation (mass r (k + 1) x) (fun y => f (y ∘ Fin.castSucc)) =
      expectation (mass r k x) f := by
  rw [expectation, ← (Fin.snocEquiv (fun _ : Fin (k + 1) => Bool)).sum_comp,
    Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro y _
  have hy (u : Bool) : (Fin.snoc y u : Fin (k + 1) → Bool) ∘ Fin.castSucc = y :=
    funext fun j => by simp
  simp only [Fin.snocEquiv_apply, hy, Fintype.sum_bool, ← add_mul, mass_step hr]

end RepeatUrn
end

end RepeatedMeasurements.Statistics.Estimation
