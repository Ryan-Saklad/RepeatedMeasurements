module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedProjection
import Mathlib.Tactic

@[expose] public section

/-! # Reflection identities for ordered innovations -/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation.OrderedExperiment

open Finset
open RepeatedMeasurements.Foundations.Decision

variable {K : ℕ} {α : Type} [Fintype α]
variable {P : (Fin K → α) → ℝ}

/-- A simultaneous reflection kills odd moments of the observed series. -/
theorem oddMoment (P f : (Fin K → α) → ℝ)
    (r : (Fin K → α) → (Fin K → α)) (hr : Function.Involutive r)
    (hp : ∀ w, P (r w) = P w) (hf : ∀ w, f (r w) = - f w) :
    expectation P f = 0 := by
  let e : (Fin K → α) ≃ (Fin K → α) := ⟨r, r, hr, hr⟩
  have he := e.sum_comp (fun w => P w * f w)
  change ∑ w, P (r w) * f (r w) = ∑ w, P w * f w at he
  simp only [hp, hf, mul_neg, sum_neg_distrib] at he
  unfold expectation
  linarith

/-- Reflect one innovation, leaving all other coordinates alone. -/
def reflect (r : α → α) (i : Fin K) (w : Fin K → α) : Fin K → α :=
  fun j => if j = i then r (w j) else w j

omit [Fintype α] in
theorem reflect_involutive (r : α → α) (hr : Function.Involutive r) (i : Fin K) :
    Function.Involutive (reflect r i) := by
  intro w
  funext j
  by_cases h : j = i <;> simp [reflect, h, hr _]

omit [Fintype α] in
theorem Before.reflect_eq {f : (Fin K → α) → ℝ} {i : Fin K}
    (hf : Before i.val f) (r : α → α) (w : Fin K → α) :
    f (reflect r i w) = f w :=
  hf _ _ fun j hj => ite_eq_right (ne_of_lt (show j < i from hj))

/-- A single innovation with a reflection symmetry is orthogonal
to every function of its predecessors. -/
theorem innovation_zero (i : Fin K) (r : α → α) (hr : Function.Involutive r)
    (hp : ∀ w, P (reflect r i w) = P w) (x : α → ℝ) (hx : ∀ a, x (r a) = - x a)
    {f : (Fin K → α) → ℝ} (hf : Before i.val f) :
    expectation P (fun w => x (w i) * f w) = 0 := by
  apply oddMoment _ _ _ (reflect_involutive r hr i) hp
  intro w
  rw [hf.reflect_eq, show reflect r i w i = r (w i) by simp [reflect], hx, neg_mul]

omit [Fintype α] in
theorem Before.product {k : ℕ} {f g : (Fin K → α) → ℝ} (hf : Before k f) (hg : Before k g) :
    Before k (fun w => f w * g w) :=
  fun z w hzw => congrArg₂ (· * ·) (hf z w hzw) (hg z w hzw)

omit [Fintype α] in
theorem Before.mono {k l : ℕ} {f : (Fin K → α) → ℝ} (hf : Before k f) (hkl : k ≤ l) :
    Before l f :=
  fun z w hzw => hf z w fun j hj => hzw j (lt_of_lt_of_le hj hkl)

end RepeatedMeasurements.Statistics.Estimation.OrderedExperiment
