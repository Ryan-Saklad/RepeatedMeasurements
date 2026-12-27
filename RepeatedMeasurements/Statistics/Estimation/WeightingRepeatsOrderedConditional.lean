module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedReflection
public import RepeatedMeasurements.Foundations.Choice.BitSign
import Mathlib.Tactic

@[expose] public section

/-! # Conditional linear sign law

Use Qaqish (Biometrika 90, 2003, 455–463) at zero mean. We give a
direct finite verification by successively reweighting fair signs.
The prediction hypothesis ensures strict positivity at every history.
-/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation.OrderedExperiment.Sign

open Finset Matrix
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Choice

variable {K k : ℕ} {R : Matrix (Fin K) (Fin K) ℝ}

/-- The observed sign is the sign of the corresponding bit. -/
def reading (i : Fin K) (w : Fin K → Bool) : ℝ := boolSign (w i)

/-- Qaqish's conditional expectation on centered signs. -/
def predictor (R : Matrix (Fin K) (Fin K) ℝ) (i : Fin K) :=
  form reading i.isLt.le (orderedPredictor R i)

/-- Apply the first k conditional weights to a full sequence of fair bits. -/
def stage (R : Matrix (Fin K) (Fin K) ℝ) (hk : k ≤ K) (w : Fin K → Bool) : ℝ :=
  (Fintype.card (Fin K → Bool) : ℝ)⁻¹ *
    ∏ j : Fin k, (1 + reading (Fin.castLE hk j) w * predictor R (Fin.castLE hk j) w)

theorem earlier {i : Fin K} (hi : i.val < k) : Before k (reading i) :=
  fun _ _ hzw => congrArg boolSign (hzw i hi)

theorem predict_before (R : Matrix (Fin K) (Fin K) ℝ) (i : Fin K) :
    Before i.val (predictor R i) := by
  intro z w hzw
  unfold predictor form
  exact sum_congr rfl fun j _ =>
    congrArg (_ * ·) (earlier (i := Fin.castLE i.isLt.le j) j.isLt z w hzw)

theorem stage_before (R : Matrix (Fin K) (Fin K) ℝ) (hk : k ≤ K) :
    Before k (stage R hk) := by
  intro z w hzw
  unfold stage
  congr 1
  apply prod_congr rfl
  intro j _
  have hj : (Fin.castLE hk j).val < k := j.isLt
  rw [earlier hj z w hzw, ((predict_before R _).mono hj.le) z w hzw]

theorem update (R : Matrix (Fin K) (Fin K) ℝ) (i : Fin K) (w : Fin K → Bool) :
    stage R (show i.val + 1 ≤ K from i.isLt) w =
      stage R i.isLt.le w * (1 + reading i w * predictor R i w) := by
  rw [stage, Fin.prod_univ_castSucc, ← mul_assoc]
  rfl

theorem step (R : Matrix (Fin K) (Fin K) ℝ) (i : Fin K) (f : (Fin K → Bool) → ℝ) :
    expectation (stage R (show i.val + 1 ≤ K from i.isLt)) f =
      expectation (stage R i.isLt.le) f +
      expectation (stage R i.isLt.le) (fun w => reading i w * (predictor R i w * f w)) := by
  unfold expectation
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  rw [update R i]
  ring

theorem cancel (R : Matrix (Fin K) (Fin K) ℝ) (i : Fin K)
    {f : (Fin K → Bool) → ℝ} (hf : Before i.val f) :
    expectation (stage R i.isLt.le) (fun w => reading i w * f w) = 0 :=
  innovation_zero i Bool.not Bool.not_not
    (fun w => (stage_before R i.isLt.le).reflect_eq Bool.not w)
    boolSign boolSign_not hf

theorem unchanged (R : Matrix (Fin K) (Fin K) ℝ) (i : Fin K)
    {f : (Fin K → Bool) → ℝ} (hf : Before i.val f) :
    expectation (stage R (show i.val + 1 ≤ K from i.isLt)) f =
      expectation (stage R i.isLt.le) f := by
  rw [step R i, cancel R i ((predict_before R i).product hf), add_zero]

/-- Later conditional tilts preserve expectations of earlier statistics. -/
theorem restrict (R : Matrix (Fin K) (Fin K) ℝ) {l : ℕ} (hl : l ≤ K)
    (hk : k ≤ l) {f : (Fin K → Bool) → ℝ} (hf : Before k f) :
    expectation (stage R hl) f = expectation (stage R (hk.trans hl)) f := by
  induction l, hk using Nat.le_induction with
  | base => rfl
  | succ l hkl ih =>
    exact (unchanged R ⟨l, hl⟩ (hf.mono hkl)).trans (ih (Nat.le_of_succ_le hl))

theorem conditional (R : Matrix (Fin K) (Fin K) ℝ) (i : Fin K)
    {f : (Fin K → Bool) → ℝ} (hf : Before i.val f) :
    expectation (stage R (le_refl K)) (fun w => reading i w * f w) =
      expectation (stage R (le_refl K)) (fun w => predictor R i w * f w) := by
  have hi : i.val + 1 ≤ K := i.isLt
  rw [restrict R (le_refl K) hi ((earlier (i := i) (lt_add_one i.val)).product
      (hf.mono (Nat.le_succ i.val))), step R i, cancel R i hf, zero_add,
    restrict R (le_refl K) i.isLt.le ((predict_before R i).product hf)]
  apply congrArg (expectation _)
  funext w
  calc
    _ = (reading i w * reading i w) * (predictor R i w * f w) := by ring
    _ = _ := by simp [reading]

theorem norm (R : Matrix (Fin K) (Fin K) ℝ) : ∑ w, stage R (le_refl K) w = 1 := by
  have h0 : Before 0 (fun _ : Fin K → Bool => (1 : ℝ)) := fun _ _ _ => rfl
  have ht := restrict R (le_refl K) (Nat.zero_le K) h0
  simp only [expectation, mul_one] at ht
  rw [ht]
  simp [stage]

theorem positive (h : ∀ i, (∑ j, |orderedPredictor R i j|) < 1) (w : Fin K → Bool) :
    0 < stage R (le_refl K) w := by
  have hb (i : Fin K) : |reading i w * predictor R i w| < 1 := by
    rw [abs_mul, reading, abs_boolSign, one_mul]
    unfold predictor form
    apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _) _
    simpa only [abs_mul, reading, abs_boolSign, mul_one] using h i
  unfold stage
  refine mul_pos (by positivity) (prod_pos ?_)
  intro j _
  linarith [(abs_lt.mp (hb (Fin.castLE (le_refl K) j))).1]

theorem solve (hR : R.PosDef) (i : Fin K) :
    leadingSquare R i.isLt.le *ᵥ orderedPredictor R i =
      fun j => R (Fin.castLE i.isLt.le j) i := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (leadingSquare_posDef hR i.isLt.le).isUnit
  rw [orderedPredictor, mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, one_mulVec]

theorem covariance (hR : R.PosDef) (hd : ∀ i, R i i = 1) (i j : Fin K) :
    expectation (stage R (le_refl K)) (fun w => reading i w * reading j w) = R i j := by
  have sym (a b : Fin K) : R a b = R b a := by
    simpa using congrFun (congrArg (fun A => A b) hR.isHermitian.eq) a
  have aux (a : Fin K) : ∀ b : Fin K, b ≤ a →
      expectation (stage R (le_refl K)) (fun w => reading a w * reading b w) = R b a := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      intro b hba
      rcases hba.eq_or_lt with rfl | hb
      · simp [reading, hd, expectation_const, norm]

      · let b' : Fin a.val := ⟨b.val, hb⟩
        have hs : (leadingSquare R a.isLt.le *ᵥ orderedPredictor R a) b' = R b a :=
          congrFun (solve hR a) b'
        rw [conditional R a (earlier hb), predictor, form_right, ← hs]
        unfold mulVec dotProduct
        apply sum_congr rfl
        intro l _
        let t := Fin.castLE a.isLt.le l
        have ht : t < a := l.isLt
        have ht' : expectation (stage R (le_refl K)) (fun w => reading t w * reading b w)
            = R b t := by
          rcases le_total b t with hbt | htb
          · exact ih t ht b hbt
          · rw [sym b t]
            simpa only [mul_comm] using ih b hb t htb
        exact (congrArg (orderedPredictor R a l * ·) ht').trans (mul_comm _ _)
  rcases le_total i j with hij | hji
  · simpa only [mul_comm] using aux j i hij
  · exact (aux i j hji).trans (sym j i)

end RepeatedMeasurements.Statistics.Estimation.OrderedExperiment.Sign
