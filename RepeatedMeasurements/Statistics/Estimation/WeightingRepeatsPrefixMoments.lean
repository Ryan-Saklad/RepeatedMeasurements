module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsTilt
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

@[expose] public section

/-! # Prefix laws and exact pair covariances for the tilted signs -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

namespace RepeatUrn

open RepeatedMeasurements.Foundations.Choice

variable {r : ℝ} {k : ℕ}

/-- Marginal consistency independent of any positivity assumption on
the tilt. We can apply it to every real value of the formal parameter. -/
theorem restrict (hr : 0 ≤ r) (x : ℝ) {K : ℕ} (h : k ≤ K)
    (f : (Fin k → Bool) → ℝ) :
    expectation (mass r K x) (fun y => f (y ∘ Fin.castLE h)) = expectation (mass r k x) f := by
  induction h with
  | refl => rfl
  | @step K h ih =>
    exact (restrict_one hr x (fun y => f (y ∘ Fin.castLE h))).trans ih

@[simp] theorem mass_empty (r x : ℝ) (y : Fin 0 → Bool) : mass r 0 x y = 1 := by
  simp [mass, base, word, relative, first, second, signs]

theorem normalized (hr : 0 ≤ r) (x : ℝ) (k : ℕ) : ∑ y, mass r k x y = 1 := by
  simpa [expectation] using restrict hr x (Nat.zero_le k) (fun _ => 1)

/-- Any permutation of the observed indices leaves the expectation unchanged. -/
theorem reindex (hr : 0 ≤ r) (x : ℝ) (e : Equiv.Perm (Fin k))
    (f : (Fin k → Bool) → ℝ) :
    expectation (mass r k x) (fun y => f (y ∘ e)) = expectation (mass r k x) f := by
  let g := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  rw [expectation, expectation, ← Equiv.sum_comp g (fun y => mass r k x y * f y)]
  exact sum_congr rfl fun y _ => congrArg (· * f (y ∘ e)) (mass_permute hr x e y).symm

theorem e_one (r x : ℝ) :
    expectation (mass r 1 x) (fun y => boolSign (y 0)) = x := by
  rw [expectation, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  change mass r 1 x (fun _ => true) * 1 + mass r 1 x (fun _ => false) * -1 = x
  simp [mass, base, total, word, step, signs, relative, first, second]
  ring

theorem mean (hr : 0 ≤ r) (x : ℝ) (i : Fin k) :
    expectation (mass r k x) (fun y => boolSign (y i)) = x := by
  have hk : 1 ≤ k := Nat.succ_le_of_lt (Nat.zero_le i.val |>.trans_lt i.isLt)
  let j := Fin.castLE hk (0 : Fin 1)
  have h := restrict hr x hk (fun y => boolSign (y 0))
  have hp := reindex hr x (Equiv.swap j i) (fun y => boolSign (y j))
  simpa only [Function.comp_apply, Equiv.swap_apply_left] using (hp.trans h).trans (e_one r x)

theorem mass_two (hr : 0 ≤ r) (x : ℝ) (u v : Bool) :
    mass r 2 x ![u, v] =
      (1 + x * (boolSign u + boolSign v) +
        (r + (1 - r) * x ^ 2) * boolSign u * boolSign v) / 4 := by
  have hd : 0 < 1 + r := by positivity
  have he : 0 < 1 + 2 * r := by positivity
  have d2 : effect r 2 = 1 + r := by norm_num [effect]
  have d3 : effect r 3 = 1 + 2 * r := by norm_num [effect]
  simp [mass, base, total, word, step, signs, Fin.sum_univ_two, relative, first, second, d2, d3]
  cases u <;> cases v <;> simp only [boolSign_true, boolSign_false] <;> field_simp <;> ring

theorem e_two (hr : 0 ≤ r) (x : ℝ) :
    expectation (mass r 2 x) (fun y => (boolSign (y 0) - x) * (boolSign (y 1) - x)) =
      r * (1 - x ^ 2) := by
  rw [expectation, ← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp [mass_two hr]
  ring

theorem pair (hr : 0 ≤ r) (x : ℝ) (i j : Fin k) (hij : i ≠ j) :
    expectation (mass r k x) (fun y => (boolSign (y i) - x) * (boolSign (y j) - x)) =
      r * (1 - x ^ 2) := by
  have hk : 2 ≤ k := by omega
  let a := Fin.castLE hk (0 : Fin 2)
  let b := Fin.castLE hk (1 : Fin 2)
  have hab : a ≠ b := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    contradiction
  let e := Equiv.swap a i
  have hea : e a = i := Equiv.swap_apply_left _ _
  have heb : i ≠ e b := by rw [← hea]; exact e.injective.ne hab
  let g := e.trans (Equiv.swap (e b) j)
  have hga : g a = i := by simp only [g, Equiv.trans_apply, hea, Equiv.swap_apply_of_ne_of_ne heb hij]
  have hgb : g b = j := Equiv.swap_apply_left _ _
  have hp := reindex hr x g (fun y => (boolSign (y a) - x) * (boolSign (y b) - x))
  have hh := restrict hr x hk (fun y => (boolSign (y 0) - x) * (boolSign (y 1) - x))
  simpa only [Function.comp_apply, hga, hgb] using (hp.trans hh).trans (e_two hr x)

/-- The second moment of the sum at the central parameter. -/
theorem sum_second (hr : 0 ≤ r) (k : ℕ) :
    expectation (base r k) (fun y => (signs y) ^ 2) = k * effect r k := by
  have he (i j : Fin k) :
      expectation (base r k) (fun y => boolSign (y i) * boolSign (y j)) =
        r + if i = j then 1 - r else 0 := by
    by_cases hij : i = j
    · subst j
      have hs : ∑ y, base r k y = 1 := by simpa using normalized hr 0 k
      simp [expectation, hs]
    · simpa [hij, expectation] using pair hr 0 i j hij
  have hs (y : Fin k → Bool) :
      (signs y) ^ 2 = ∑ i, ∑ j, boolSign (y i) * boolSign (y j) := by
    rw [signs, sq, sum_mul]
    simp only [mul_sum]
  simp only [hs]
  rw [expectation_sum univ (base r k)
    (fun i y => ∑ j, (boolSign (y i) : ℝ) * boolSign (y j))]
  have hrow (i : Fin k) :
      expectation (base r k) (fun y => ∑ j, boolSign (y i) * boolSign (y j)) = effect r k := by
    rw [expectation_sum univ (base r k) (fun j y => (boolSign (y i) : ℝ) * boolSign (y j))]
    simp [he, sum_add_distrib, effect]
    ring
  simp [hrow]

end RepeatUrn
end

end RepeatedMeasurements.Statistics.Estimation
