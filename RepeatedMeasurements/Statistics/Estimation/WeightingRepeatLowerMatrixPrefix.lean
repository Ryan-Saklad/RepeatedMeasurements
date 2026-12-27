module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerCopies
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerMatrixStatement
import Mathlib.Tactic

@[expose] public section

/-! # A finite information bound on every observed prefix

This argument extends the sign-prefix calculation of WeightingRepeatLowerPrefix
to arbitrary finite innovations. Simulate any statistic of ordered real readings
using only the innovations observed so far. Prefix compatibility ensures that
one complete law suffices across all draws.
-/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation

open Finset
open RepeatedMeasurements.Foundations.Probability RepeatedMeasurements.Foundations.Decision

namespace RepeatLower

/-- The lower risk holds with a single full-length sequence law even for a random
number of sampled sites and a random prefix length. -/
theorem ordered_floor {Ω : Type*} [Fintype Ω] {I : Ω → Type*}
    [∀ ω, Fintype (I ω)] [∀ ω, DecidableEq (I ω)] {p D : Ω → ℝ}
    {k : Ω → ℕ} {K : ℕ} {R : Matrix (Fin K) (Fin K) ℝ} {ν : ℕ → ℝ}
    {α : Type} [Fintype α] [Nonempty α] {U : Set ℝ} {η δ γ : ℝ}
    {P S : (n : ℕ) → ℝ → (Fin n → α) → ℝ} {Y : Fin K → (Fin K → α) → ℝ}
    (family : OrderedPrefixFamily R ν η δ α P S Y) (values : ∀ i z, Y i z ∈ U)
    (hp : IsProbVec p) (hk : ∀ ω, k ω ≤ K)
    (hδ : 0 < δ) (hγ : γ < 1) (hD : ∀ ω, 0 < D ω)
    (small : ∀ ω, D ω ≤ (δ * (1 - γ) / 2) ^ 2)
    (rate : ∀ ω, Fintype.card (I ω) * (ν (k ω) / η) ≤ 1 / D ω)
    (Q : (ω : Ω) → (I ω → Fin (k ω) → ℝ) → ℝ) :
    ∃ (x : ℝ) (W : (Fin K → α) → ℝ) (Z : Fin K → (Fin K → α) → ℝ),
      OrderedReadingLaw R U x W Z ∧
      γ * expectation p D ≤ expectation p fun ω =>
        expectation (tensor fun _ : I ω => W) fun z =>
          (Q ω (fun i j => Z (Fin.castLE (hk ω) j) (z i)) - x) ^ 2 := by
  let pad (ω) (z : Fin (k ω) → α) :=
    Function.extend (Fin.castLE (hk ω)) z (fun _ => Classical.arbitrary α)
  let read (ω) (z : Fin (k ω) → α) (j : Fin (k ω)) := Y (Fin.castLE (hk ω) j) (pad ω z)
  have read_eq (ω) (z : Fin K → α) (j : Fin (k ω)) :
      read ω (z ∘ Fin.castLE (hk ω)) j = Y (Fin.castLE (hk ω) j) z := by
    apply family.causal (hk ω) _ j
    funext i
    exact (Fin.castLE_injective (hk ω)).extend_apply (z ∘ Fin.castLE (hk ω))
      (fun _ => Classical.arbitrary α) i
  let F (ω) (z : I ω → Fin (k ω) → α) := Q ω fun i => read ω (z i)
  let M (ω) (x : ℝ) := tensor (fun _ : I ω => P (k ω) x)
  let T (ω) (x : ℝ) (z : I ω → Fin (k ω) → α) := ∑ i, S (k ω) x (z i)
  have info (ω) (x : ℝ) (hx : |x| ≤ δ) :
      expectation (M ω x) (fun z => T ω x z ^ 2) ≤ 1 / D ω := by
    unfold M T
    rw [copies_information (family.prob (hk ω) hx) (family.centered (hk ω) hx)]
    exact (mul_le_mul_of_nonneg_left (family.information (hk ω) hx)
      (Nat.cast_nonneg _)).trans (rate ω)
  obtain ⟨x, hx, lower⟩ := finite_fisher_lower hp M T hδ hγ hD small
    (fun ω _ hx => isProbVec_tensor (fun _ => family.prob (hk ω) hx))
    (fun ω _ hx => copies_derivative (family.derivative (hk ω) hx))
    (fun ω _ hx => copies_centered (family.prob (hk ω) hx) (family.centered (hk ω) hx))
    info F
  refine ⟨x, P K x, Y, ⟨family.prob le_rfl hx, hx.trans family.unit, values,
    family.mean hx, family.covariance hx⟩, lower.trans_eq ?_⟩
  refine congrArg (expectation p) (funext fun ω => ?_)
  refine (copies_map (fun z => z ∘ Fin.castLE (hk ω)) (family.restrict (hk ω) hx)
    (fun z => (F ω z - x) ^ 2)).symm.trans ?_
  refine congrArg (expectation _) (funext fun z => ?_)
  have eq : (fun i => read ω (z i ∘ Fin.castLE (hk ω))) =
      (fun i j => Y (Fin.castLE (hk ω) j) (z i)) :=
    funext fun i => funext (read_eq ω (z i))
  unfold F
  rw [eq]

end RepeatLower

end RepeatedMeasurements.Statistics.Estimation
