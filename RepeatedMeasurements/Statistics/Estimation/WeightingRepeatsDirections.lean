module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsVectorStatement
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsShrinkage
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsScoreStatement
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

@[expose] public section

/-! # A scalar representation of quadratic loss with repeated readings -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

open Matrix

namespace RepeatDirections

variable {Ω ι κ : Type*} [Fintype Ω] [Fintype ι] [Fintype κ] [DecidableEq ι]
    {p : Ω → ℝ} {A : Ω → Finset ι} {k : Ω → ι → ℕ} {C : ℝ}
    {B : Ω → Matrix κ ι ℝ} {L U : Ω → Matrix κ κ ℝ}

open scoped MatrixOrder

omit [Fintype Ω] in
/-- Factor all the loss matrices, including singular losses. -/
theorem factors (hL : ∀ ω, (L ω).PosSemidef) :
    ∃ U : Ω → Matrix κ κ ℝ, ∀ ω, L ω = (U ω)ᵀ * U ω := by
  classical
  choose U hU using fun ω => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hL ω).nonneg
  exact ⟨U, fun ω => by simpa only [star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] using hU ω⟩

omit [Fintype Ω] in
theorem quadratic (hU : ∀ ω, L ω = (U ω)ᵀ * U ω) (ω : Ω) (x : κ → ℝ) :
    x ⬝ᵥ L ω *ᵥ x = ∑ j, ((U ω *ᵥ x) j) ^ 2 := by
  rw [hU, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
  simp only [dotProduct, sq]

omit [Fintype Ω] [Fintype ι] [DecidableEq ι] in
theorem column (B : Ω → Matrix κ ι ℝ) (hU : ∀ ω, L ω = (U ω)ᵀ * U ω)
    (ω : Ω) (i : ι) :
    repeatColumnMass (B ω) (L ω) i = ∑ j, ((U ω * B ω) j i) ^ 2 := by
  rw [repeatColumnMass, quadratic hU]
  rfl

omit [Fintype ι] in
/-- Each output row receives the original weight of the draw. The
resulting weights need only be nonnegative, so no dimension factor enters. -/
theorem profile (hU : ∀ ω, L ω = (U ω)ᵀ * U ω) (h : VectorRepeatProfile p A B L k C) :
    RepeatProfile (fun z : Ω × κ => p z.1) (fun z => A z.1)
      (fun z => (U z.1 * B z.1) z.2) (fun z => k z.1) C := by
  intro i
  constructor
  · rintro ⟨ω, j⟩ hw hi hn
    apply (h i).1 ω hw hi
    dsimp
    rw [column B hU]
    exact ne_of_gt ((sq_pos_of_ne_zero hn).trans_le
      (single_le_sum (f := fun t => ((U ω * B ω) t i) ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ j)))
  · have he := (h i).2
    simp only [expectation, Fintype.sum_prod_type, ← mul_sum]
    simp only [expectation, column B hU] at he
    simpa only [← sum_div, sum_ite_irrel, sum_const_zero] using he

/-- A method seen through one row of the loss factor. -/
def project {S : Ω → Type*} (U : Ω → Matrix κ κ ℝ) (Q : VectorMethod S κ) :
    Method (fun z : Ω × κ => S z.1) :=
  fun z y => (U z.1 *ᵥ Q z.1 y) z.2

omit [DecidableEq ι] in
theorem sampling (p : Ω → ℝ) (B : Ω → Matrix κ ι ℝ)
    (hU : ∀ ω, L ω = (U ω)ᵀ * U ω) (Q : VectorMethod (fun ω => ↥(A ω)) κ)
    (x : ι → ℝ) :
    samplingError (fun z : Ω × κ => p z.1) (fun z => A z.1)
      (fun z => (U z.1 * B z.1) z.2) (project U Q) x = vectorSamplingError p A B L Q x := by
  simp only [vectorSamplingError, quadratic hU, samplingError, project, expectation,
    Fintype.sum_prod_type, mul_sum]
  simp only [mulVec_sub, mulVec_mulVec, Pi.sub_apply]
  rfl

omit [DecidableEq ι] in
theorem target (p : Ω → ℝ) (B : Ω → Matrix κ ι ℝ)
    (hU : ∀ ω, L ω = (U ω)ᵀ * U ω) (x : ι → ℝ) :
    expectation (fun z : Ω × κ => p z.1)
      (fun z => (∑ i, (U z.1 * B z.1) z.2 i * x i) ^ 2) =
    expectation p (fun ω => (B ω *ᵥ x) ⬝ᵥ L ω *ᵥ (B ω *ᵥ x)) := by
  simp only [quadratic hU, expectation, Fintype.sum_prod_type, mul_sum]
  simp only [mulVec_mulVec]
  rfl

omit [Fintype Ω] [Fintype ι] in
/-- Projecting and interpolating commute, even outside the cube. -/
theorem score_interpolation (g : PrefixScore) (U : Ω → Matrix κ κ ℝ) (k : Ω → ι → ℕ)
    (Q : VectorMethod (fun ω => ↥(A ω)) κ) (s : ℝ) :
    (fun z y => s * scoreInterpolate (A := fun z : Ω × κ => A z.1) g
      (fun z => k z.1) (project U Q) z y) =
      project U (fun ω y => s • vectorScoreInterpolate g k Q ω y) := by
  funext z y
  rcases z with ⟨ω, j⟩
  change s * _ = (U ω *ᵥ (s • vectorScoreInterpolate g k Q ω y)) j
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp only [project, vectorScoreInterpolate, scoreInterpolate, signInterpolate,
    mulVec, dotProduct, expectation, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun σ _ => mul_left_comm _ _ _

omit [Fintype Ω] [Fintype ι] in
theorem interpolation (U : Ω → Matrix κ κ ℝ) (k : Ω → ι → ℕ)
    (Q : VectorMethod (fun ω => ↥(A ω)) κ) (s : ℝ) :
    (fun z y => s * repeatInterpolate (A := fun z : Ω × κ => A z.1)
      (fun z => k z.1) (project U Q) z y) =
      project U (fun ω y => s • vectorRepeatInterpolate k Q ω y) :=
  score_interpolation (fun n => expectation (uniformVec (Fin n))) U k Q s

end RepeatDirections
end

end RepeatedMeasurements.Statistics.Estimation
