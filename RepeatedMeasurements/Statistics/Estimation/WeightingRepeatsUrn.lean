module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsEffectiveCore
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

@[expose] public section

/-! # Exchangeable two-colour Pólya words, including the two degenerate regimes -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

namespace RepeatUrn

open RepeatedMeasurements.Foundations.Choice

variable {r : ℝ} {k : ℕ}

/-- The standard design effect. -/
def effect (r : ℝ) (k : ℕ) : ℝ := 1 + ((k : ℝ) - 1) * r

@[simp] theorem effect_one (r : ℝ) : effect r 1 = 1 := by simp [effect]

theorem effect_succ (r : ℝ) (k : ℕ) : effect r (k + 1) = effect r k + r := by
  simp only [effect, Nat.cast_add, Nat.cast_one]
  ring

theorem effect_pos (hr : 0 ≤ r) (hk : 0 < k) : 0 < effect r k := design_effect_pos hr hk

/-- Predict the next sign given the sum so far. Its mean is the usual
Pólya predictive mean. On the empty history the next sign is fair. -/
def step (r : ℝ) (k : ℕ) (s : ℝ) (u : Bool) : ℝ :=
  (1 + boolSign u * (r * s / effect r k)) / 2

theorem step_nonneg (hr : 0 ≤ r) (hr' : r ≤ 1)
    {s : ℝ} (hs : |s| ≤ k) (u : Bool) : 0 ≤ step r k s u := by
  by_cases hk : k = 0
  · subst k
    have : s = 0 := abs_nonpos_iff.mp (by simpa using hs)
    simp [step, this]
  have hh : |r * s / effect r k| ≤ 1 := by
    have he := effect_pos hr (Nat.pos_of_ne_zero hk)
    rw [abs_div, abs_mul, abs_of_pos he, abs_of_nonneg hr, div_le_iff₀ he]
    unfold effect
    nlinarith
  obtain ⟨hl, hu⟩ := abs_le.mp hh
  cases u <;> simp only [step, boolSign_true, boolSign_false] <;> linarith

/-- Two successive predictions commute. This adjacent-swap identity
gives exchangeability without an integral representation. -/
theorem step_swap (hr : 0 ≤ r) {s : ℝ} (hs : |s| ≤ k) (u v : Bool) :
    step r k s u * step r (k + 1) (boolSign u + s) v =
      step r k s v * step r (k + 1) (boolSign v + s) u := by
  by_cases hk : k = 0
  · subst k
    have : s = 0 := abs_nonpos_iff.mp (by simpa using hs)
    simp [step, this]
    ring
  have h := effect_pos hr (Nat.pos_of_ne_zero hk)
  have h' : 0 < effect r k + r := by positivity
  simp only [step, effect_succ]
  cases u <;> cases v <;> simp only [boolSign_true, boolSign_false] <;> field_simp <;> ring

def total (l : List Bool) : ℝ := (l.map (boolSign (R := ℝ))).sum

@[simp] theorem total_cons (u : Bool) (l : List Bool) :
    total (u :: l) = boolSign u + total l := by simp [total]

theorem abs_total (l : List Bool) : |total l| ≤ l.length := by
  induction l with
  | nil => simp [total]
  | cons u l ih =>
    rw [total_cons]
    have h : |(boolSign u : ℝ)| = 1 := by cases u <;> simp
    apply (abs_add_le _ _).trans
    simp only [h, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

def word (r : ℝ) : List Bool → ℝ
  | [] => 1
  | u :: l => word r l * step r l.length (total l) u

theorem word_nonneg (hr : 0 ≤ r) (hr' : r ≤ 1) (l : List Bool) : 0 ≤ word r l := by
  induction l with
  | nil => simp [word]
  | cons u l ih => exact mul_nonneg ih (step_nonneg hr hr' (abs_total l) u)

theorem word_eq (hr : 0 ≤ r) {l m : List Bool} (h : l.Perm m) : word r l = word r m := by
  induction h with
  | nil => rfl
  | @cons u l m h ih =>
    have he : total l = total m := (h.map (boolSign (R := ℝ))).sum_eq
    rw [word, word, ih, h.length_eq, he]
  | swap u v l =>
    simp only [word, List.length_cons, total_cons, mul_assoc]
    rw [step_swap hr (abs_total l) v u]
  | trans _ _ ih ih' => exact ih.trans ih'

/-- Probability of one ordered prefix in the base experiment. -/
def base (r : ℝ) (k : ℕ) (y : Fin k → Bool) : ℝ := word r (List.ofFn y)

def signs (y : Fin k → Bool) : ℝ := ∑ i, boolSign (y i)

theorem base_snoc (hr : 0 ≤ r) (y : Fin k → Bool) (u : Bool) :
    base r (k + 1) (Fin.snoc y u) = base r k y * step r k (signs y) u := by
  unfold base
  rw [List.ofFn_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]
  rw [word_eq hr List.perm_append_comm]
  simp [word, total, signs, List.map_ofFn, List.sum_ofFn, Function.comp_def]

end RepeatUrn
end

end RepeatedMeasurements.Statistics.Estimation
