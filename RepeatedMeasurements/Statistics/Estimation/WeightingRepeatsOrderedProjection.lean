module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedTilt
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrdered
import Mathlib.Tactic

@[expose] public section

/-! # Predictable residuals give all the projected scores

If a function of earlier innovations is orthogonal to earlier readings,
it must also be orthogonal to the next reading. This is enough for the
GLS scores of all prefixes to be the projections of the full score.
The ordered construction uses the same innovations for all counts.
-/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation.OrderedExperiment

open Matrix Finset
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

variable {K k : ℕ} {α : Type} [Fintype α]
variable {R : Matrix (Fin K) (Fin K) ℝ}
variable {P Q : (Fin K → α) → ℝ} {Y : Fin K → (Fin K → α) → ℝ}

/-- Measurability with respect to the first k innovations. -/
def Before (k : ℕ) (f : (Fin K → α) → ℝ) : Prop :=
  ∀ z w, (∀ i : Fin K, i.val < k → z i = w i) → f z = f w

/-- The common requirement for the two innovation models. -/
structure LinearLaw (R : Matrix (Fin K) (Fin K) ℝ)
    (P Q : (Fin K → α) → ℝ) (Y : Fin K → (Fin K → α) → ℝ) : Prop where
  pos : ∀ w, 0 < P w
  norm : ∑ w, P w = 1
  mean : ∀ i, expectation P (Y i) = 0
  second : ∀ i j, expectation P (fun w => Y i w * Y j w) = R i j
  third : ∀ i j l, expectation P (fun w => Y i w * (Y j w * Y l w)) = 0
  quad : ∑ w, Q w = 1
  quadMean : ∀ i, expectation Q (Y i) = 0
  quadSecond : ∀ i j, expectation Q (fun w => Y i w * Y j w) = 1
  causal : ∀ i, Before (i.val + 1) (Y i)
  step : ∀ (i : Fin K) (f : (Fin K → α) → ℝ), Before i.val f →
    (∀ j : Fin K, j < i → expectation P (fun w => Y j w * f w) = 0) →
    expectation P (fun w => Y i w * f w) = 0

/-- A linear form on the observed prefix. -/
def form (Y : Fin K → (Fin K → α) → ℝ) (hk : k ≤ K) (c : Fin k → ℝ)
    (w : Fin K → α) : ℝ := ∑ j, c j * Y (Fin.castLE hk j) w

theorem form_right (P : (Fin K → α) → ℝ) (Y : Fin K → (Fin K → α) → ℝ)
    (hk : k ≤ K) (c : Fin k → ℝ) (g : (Fin K → α) → ℝ) :
    expectation P (fun w => form Y hk c w * g w) =
      ∑ j, c j * expectation P (fun w => Y (Fin.castLE hk j) w * g w) := by
  simp only [form, expectation, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]
  simp only [mul_left_comm (c _)]

theorem form_left (P : (Fin K → α) → ℝ) (Y : Fin K → (Fin K → α) → ℝ)
    (hk : k ≤ K) (c : Fin k → ℝ) (g : (Fin K → α) → ℝ) :
    expectation P (fun w => g w * form Y hk c w) =
      ∑ j, c j * expectation P (fun w => g w * Y (Fin.castLE hk j) w) := by
  simpa only [mul_comm (g _)] using form_right P Y hk c g

namespace LinearLaw

variable (h : LinearLaw R P Q Y) (hR : R.PosDef)

include h

theorem form_second (hk : k ≤ K) (c : Fin k → ℝ) (i : Fin k) :
    expectation P (fun w => Y (Fin.castLE hk i) w * form Y hk c w) =
    (leadingSquare R hk *ᵥ c) i := by
  rw [form_left]
  simp only [h.second, mulVec, dotProduct, leadingSquare, submatrix_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

include hR

theorem score_moment (hk : k ≤ K) (i : Fin k) :
    expectation P (fun w => Y (Fin.castLE hk i) w * form Y hk (orderedWeights R hk) w) =
    1 := by
  rw [h.form_second, orderedWeights_solve hR]

theorem energy (hk : k ≤ K) :
    expectation P (fun w => form Y hk (orderedWeights R hk) w ^ 2) = orderedPrecision R k := by
  simp only [sq, form_right, h.score_moment hR, mul_one, orderedPrecision_eq R hk]

/-- Take the least squares residual of a prefix statistic. Orthogonality
propagates forward by the prediction condition, including through
coordinates that were hidden from the statistic. -/
theorem residual (hk : k ≤ K) (f : (Fin K → α) → ℝ) (hf : Before k f) :
    ∃ c : Fin k → ℝ, ∀ i : Fin K,
      expectation P (fun w => Y i w * (f w - form Y hk c w)) = 0 := by
  let b := fun j => expectation P (fun w => Y (Fin.castLE hk j) w * f w)
  let c := (leadingSquare R hk)⁻¹ *ᵥ b
  have hc : leadingSquare R hk *ᵥ c = b := by
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp (leadingSquare_posDef hR hk).isUnit
    unfold c
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, one_mulVec]
  refine ⟨c, ?_⟩
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : i.val < k
    · let j : Fin k := ⟨i.val, hi⟩
      have hij : Fin.castLE hk j = i := rfl
      have e := h.form_second hk c j
      rw [hc, hij] at e
      simp only [mul_sub, expectation_sub, e, b, hij, sub_self]
    apply h.step i _ _ ih
    intro z w hzw
    have hl (l : Fin K) (hl : l.val < k) : z l = w l :=
      hzw l (lt_of_lt_of_le hl (le_of_not_gt hi))
    change f z - form Y hk c z = f w - form Y hk c w
    rw [hf z w hl]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [h.causal (Fin.castLE hk j) z w (fun l hl' => hl l (lt_of_lt_of_le hl' j.isLt))]

theorem conditionalScore (hk : k ≤ K) (f : (Fin k → α) → ℝ) :
    expectation P (fun w => form Y (le_refl K) (orderedWeights R (le_refl K)) w *
      f (w ∘ Fin.castLE hk)) =
      expectation P (fun w => form Y hk (orderedWeights R hk) w * f (w ∘ Fin.castLE hk)) := by
  let g := fun w : Fin K → α => f (w ∘ Fin.castLE hk)
  have hg : Before k g := by
    intro z w hzw
    apply congrArg f
    funext i
    exact hzw (Fin.castLE hk i) i.isLt
  obtain ⟨c, hc⟩ := h.residual hR hk g hg
  have eval {l : ℕ} (hl : l ≤ K) (hkl : k ≤ l) :
      expectation P (fun w => form Y hl (orderedWeights R hl) w * g w) = ∑ j, c j := by
    have hzero : expectation P (fun w => form Y hl (orderedWeights R hl) w *
        (g w - form Y hk c w)) = 0 := by
      rw [form_right]
      simp [hc]
    simp only [mul_sub, expectation_sub, sub_eq_zero] at hzero
    rw [hzero, form_left]
    apply sum_congr rfl
    intro j _
    have hj := h.score_moment hR hl (Fin.castLE hkl j)
    change expectation P (fun w => Y (Fin.castLE hk j) w *
        form Y hl (orderedWeights R hl) w) = 1 at hj
    rw [show expectation P (fun w => form Y hl (orderedWeights R hl) w *
        Y (Fin.castLE hk j) w) = 1 by simpa only [mul_comm] using hj, mul_one]
  exact (eval (le_refl K) hk).trans (eval hk (le_refl k)).symm

theorem toTilt : Tilt R (orderedPrecision R) P Q
    (form Y (le_refl K) (orderedWeights R (le_refl K))) Y := by
  refine ⟨h.pos, h.norm, ?_, h.mean, h.second, ?_, ?_, h.quad, h.quadMean,
    h.quadSecond, ?_, ?_⟩
  · have e := form_right P Y (le_refl K) (orderedWeights R (le_refl K)) (fun _ => 1)
    simpa [h.mean] using e
  · intro i
    simpa only [mul_comm, show Fin.castLE (le_refl K) i = i from rfl] using
      h.score_moment hR (le_refl K) i
  · intro i j
    rw [form_right]
    simp [h.third]
  · intro k hk z w hzw i
    apply h.causal _ z w
    intro j hj
    exact congrFun hzw (⟨j.val, lt_of_lt_of_le hj i.isLt⟩ : Fin k)
  · intro k hk
    exact ⟨_, h.energy hR hk, h.conditionalScore hR hk⟩

theorem witness [Nonempty α] [DecidableEq α] {D : Set ℝ} (hdiag : ∀ i, R i i = 1)
    (hD : ∀ i w, Y i w ∈ D) : OrderedWitness R (orderedPrecision R) α D :=
  (h.toTilt hR).witness hD fun _k hk hK =>
    lt_of_lt_of_le zero_lt_one (one_le_orderedPrecision hR hdiag hk hK)

end LinearLaw
end RepeatedMeasurements.Statistics.Estimation.OrderedExperiment
