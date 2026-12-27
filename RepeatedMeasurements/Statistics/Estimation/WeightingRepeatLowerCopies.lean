module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerFisher
public import RepeatedMeasurements.Foundations.Probability.DrawnBy
public import RepeatedMeasurements.Foundations.Probability.RandomCodes
import Mathlib.Tactic

@[expose] public section

/-! # Independent copies of a finite local experiment

The score of the product is a sum. Its second moment is the number of
copies times the second moment for one copy, by independence and centering.
A common coordinate map can be applied before or after taking the product.
-/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation

open Finset
open RepeatedMeasurements.Foundations.Probability RepeatedMeasurements.Foundations.Decision

namespace RepeatLower


variable {I Y : Type*} [Fintype I] [DecidableEq I] [Fintype Y]

omit [Fintype Y] in
/-- The product law has the sum of the individual scores, including where a factor is zero. -/
theorem copies_derivative {P : ℝ → Y → ℝ} {S : Y → ℝ} {x : ℝ}
    (slope : ∀ y, HasDerivAt (fun t => P t y) (P x y * S y) x) (z : I → Y) :
    HasDerivAt (fun t => tensor (fun _ : I => P t) z)
      (tensor (fun _ : I => P x) z * ∑ i, S (z i)) x := by
  have each (i : I) (_ : i ∈ univ) :
      HasDerivAt (fun t => P t (z i)) (P x (z i) * S (z i)) x := slope _
  convert HasDerivAt.fun_finsetProd each using 1
  · rfl
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have eq : tensor (fun _ : I => P x) z =
      (∏ j ∈ univ.erase i, P x (z j)) * P x (z i) :=
    (prod_erase_mul _ _ (mem_univ i)).symm
  rw [eq, smul_eq_mul]
  ring

/-- The sum of independent copies of a centered score is centered. -/
theorem copies_centered {P S : Y → ℝ} (hp : IsProbVec P) (zero : expectation P S = 0) :
    expectation (tensor (fun _ : I => P)) (fun z => ∑ i, S (z i)) = 0 := by
  classical
  rw [expectation_sum univ _ (fun i (z : I → Y) => S (z i))]
  exact sum_eq_zero fun i _ => (expectation_eval_tensor (π := fun _ : I => P)
    (fun _ => hp.sum_eq_one) i S).trans zero

/-- The Fisher information of independent copies adds. -/
theorem copies_information {P S : Y → ℝ} (hp : IsProbVec P) (zero : expectation P S = 0) :
    expectation (tensor (fun _ : I => P)) (fun z => (∑ i, S (z i)) ^ 2) =
      Fintype.card I * expectation P (fun y => S y ^ 2) := by
  classical
  rw [expectation_sq_sum_tensor (π := fun _ : I => P) (g := fun _ => S)
    (fun _ => hp.sum_eq_one) (fun _ => zero), sum_const, card_univ, nsmul_eq_mul]

/-- A marginal law specified by its expectations determines the marginal product experiment. -/
theorem copies_map {Z : Type*} [Fintype Z] {P : Y → ℝ} {R : Z → ℝ} (f : Y → Z)
    (marginal : ∀ g, expectation P (fun y => g (f y)) = expectation R g)
    (Q : (I → Z) → ℝ) :
    expectation (tensor (fun _ : I => P)) (fun z => Q (fun i => f (z i))) =
      expectation (tensor (fun _ : I => R)) Q := by
  classical
  have h : pushMass f P = R := by
    funext z
    simpa [expectation, pushMass, mul_ite] using marginal (fun w => if w = z then 1 else 0)
  have H : pushMass (fun (y : I → Y) i => f (y i)) (tensor fun _ : I => P) =
      tensor (fun _ : I => R) := by
    rw [pushMass_map_tensor (fun _ : I => f) (fun _ : I => P), h]
  rw [← H]
  exact (pushMass_integral _ _ _).symm

end RepeatLower

end RepeatedMeasurements.Statistics.Estimation
