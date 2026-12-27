module

public import RepeatedMeasurements.Foundations.Decision.Expectation
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

@[expose] public section

/-! # Conditional Fisher information and a simultaneous local risk bound

A finite observation space may change with an ancillary draw. The inverse of an
information bound is averaged *after* inversion. This differential comparison uses
the score inequality of Cramér and Rao with a nonconstant bias, as in Hodges and
Lehmann (1951), §2. The mean value theorem locates one adverse parameter for the
entire mixture.
-/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation

open Finset
open RepeatedMeasurements.Foundations.Probability RepeatedMeasurements.Foundations.Decision

namespace RepeatLower


variable {Ω : Type*} [Fintype Ω] {p D : Ω → ℝ}

/-- Endpoint control for a weighted bias, using a square bound on each conditional bias. -/
private theorem edge_control {b R : Ω → ℝ} {c : ℝ} (hp : IsProbVec p)
    (hc : 0 < c) (hD : ∀ ω, 0 < D ω) (small : ∀ ω, D ω ≤ c ^ 2)
    (hR : ∀ ω, b ω ^ 2 ≤ R ω) (risk : expectation p R ≤ expectation p D) :
    |expectation p (fun ω => D ω * b ω)| ≤ c * expectation p D := by
  have point (ω) :
      2 * c * (D ω * b ω) ≤ c ^ 2 * (D ω + R ω) ∧
      -(c ^ 2 * (D ω + R ω)) ≤ 2 * c * (D ω * b ω) := by
    have sq := mul_le_mul (small ω) (hR ω) (sq_nonneg _) (sq_nonneg _)
    constructor
    · linarith only [sq, mul_nonneg (hD ω).le (sq_nonneg (c - b ω))]
    · linarith only [sq, mul_nonneg (hD ω).le (sq_nonneg (c + b ω))]
  have h₁ := expectation_mono hp.nonneg fun ω => (point ω).1
  have h₂ := expectation_mono hp.nonneg fun ω => (point ω).2
  simp only [← neg_one_mul (c ^ 2 * _), expectation_const_mul, expectation_add] at h₁ h₂
  have upper := mul_le_mul_of_nonneg_left risk (sq_nonneg c)
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hc <;> linarith only [h₁, h₂, upper]

variable {F : Type*} [Fintype F]

/-- Dropping a square gives the tangent form of the biased score inequality. -/
private theorem tangent_risk {x d : ℝ} {P S : F → ℝ} (hp : IsProbVec P) (hd : 0 < d)
    (zero : expectation P S = 0) (info : expectation P (fun y => S y ^ 2) ≤ 1 / d)
    (Q : F → ℝ) :
    d + 2 * (d * (expectation P (fun y => S y * Q y) - 1)) ≤
      expectation P (fun y => (Q y - x) ^ 2) := by
  have h := expectation_mono hp.nonneg fun y =>
    show 2 * d * (S y * Q y - x * S y) - d ^ 2 * (S y ^ 2) ≤ (Q y - x) ^ 2 by
      linarith only [sq_nonneg (Q y - x - d * S y)]
  simp only [expectation_sub, expectation_const_mul, zero] at h
  have i := (le_div_iff₀ hd).mp info
  linarith only [h, mul_le_mul_of_nonneg_right i hd.le]

/-- If a conditional Fisher information bound is at most the reciprocal of D, the
local minimax risk is at least γ times the mean of D. No unbiasedness is needed.
The interval must be wide relative to the largest conditional standard error. -/
theorem finite_fisher_lower {Y : Ω → Type*} [∀ ω, Fintype (Y ω)] (hp : IsProbVec p)
    (P S : (ω : Ω) → ℝ → Y ω → ℝ) {δ γ : ℝ} (hδ : 0 < δ) (hγ : γ < 1)
    (hD : ∀ ω, 0 < D ω) (small : ∀ ω, D ω ≤ (δ * (1 - γ) / 2) ^ 2)
    (law : ∀ ω x, |x| ≤ δ → IsProbVec (P ω x))
    (slope : ∀ ω x, |x| ≤ δ → ∀ y,
      HasDerivAt (fun t => P ω t y) (P ω x y * S ω x y) x)
    (zero : ∀ ω x, |x| ≤ δ → expectation (P ω x) (S ω x) = 0)
    (info : ∀ ω x, |x| ≤ δ →
      expectation (P ω x) (fun y => S ω x y ^ 2) ≤ 1 / D ω)
    (Q : (ω : Ω) → Y ω → ℝ) :
    ∃ x : ℝ, |x| ≤ δ ∧ γ * expectation p D ≤
      expectation p fun ω => expectation (P ω x) fun y => (Q ω y - x) ^ 2 := by
  let b (x) (ω) := expectation (P ω x) (Q ω) - x
  let R (x) (ω) := expectation (P ω x) fun y => (Q ω y - x) ^ 2
  let G (x) := expectation p fun ω => D ω * b x ω
  let g (x) := expectation p fun ω =>
    D ω * (expectation (P ω x) (fun y => S ω x y * Q ω y) - 1)
  have der (x) (hx : |x| ≤ δ) : HasDerivAt G (g x) x := by
    have atom (ω) (y) (_ : y ∈ univ) :
        HasDerivAt (fun t => P ω t y * Q ω y) (P ω x y * (S ω x y * Q ω y)) x := by
      rw [← mul_assoc]
      exact (slope ω x hx y).mul_const _
    have one (ω) (_ : ω ∈ univ) :
        HasDerivAt (fun t => p ω * (D ω * b t ω))
          (p ω * (D ω * (expectation (P ω x) (fun y => S ω x y * Q ω y) - 1))) x :=
      (((HasDerivAt.fun_sum (atom ω)).sub (hasDerivAt_id' x)).const_mul _).const_mul _
    exact HasDerivAt.fun_sum one
  by_contra! bad
  have edge (x) (hx : |x| ≤ δ) : |G x| ≤ δ * (1 - γ) / 2 * expectation p D := by
    have hc : 0 < δ * (1 - γ) / 2 := by have := sub_pos.mpr hγ; positivity
    refine edge_control (R := R x) hp hc hD small (fun ω => ?_)
      ((bad x hx).le.trans (mul_le_of_le_one_left
        (expectation_nonneg hp.nonneg fun ω => (hD ω).le) hγ.le))
    unfold R b
    rw [expectation_sq_sub (law ω x hx).sum_eq_one]
    exact le_add_of_nonneg_left (variance_nonneg (law ω x hx).nonneg _)
  have le : -δ < δ := by linarith
  obtain ⟨x, hx, eq⟩ := exists_hasDerivAt_eq_slope G g le
    (fun t ht => (der t (abs_le.mpr ht)).continuousAt.continuousWithinAt)
    (fun t ht => der t (abs_le.mpr ⟨ht.1.le, ht.2.le⟩))
  have inRange : |x| ≤ δ := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
  have test := expectation_mono hp.nonneg fun ω =>
    tangent_risk (x := x) (law ω x inRange) (hD ω) (zero ω x inRange)
      (info ω x inRange) (Q ω)
  rw [expectation_add, expectation_const_mul] at test
  have err : expectation p D + 2 * g x < γ * expectation p D := test.trans_lt (bad x inRange)
  have hi := (abs_le.mp (edge (-δ) (by simp [abs_of_pos hδ]))).2
  have lo := (abs_le.mp (edge δ (by simp [abs_of_pos hδ]))).1
  have he := (eq_div_iff (sub_pos.mpr le).ne').mp eq
  linarith only [mul_lt_mul_of_pos_left err hδ, hi, lo, he]

end RepeatLower

end RepeatedMeasurements.Statistics.Estimation
