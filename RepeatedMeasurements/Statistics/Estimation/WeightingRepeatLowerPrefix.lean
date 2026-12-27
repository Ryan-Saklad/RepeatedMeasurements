module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerCopies
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerClusterStatement
import Mathlib.Tactic

@[expose] public section

/-! # One hard exchangeable law for the entire design

The local information comparison is applied after multiplying the laws
of the independent sites. We then realize every observed prefix by restriction
of one common law on sequences of the maximal length.
-/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation

open Finset
open RepeatedMeasurements.Foundations.Probability RepeatedMeasurements.Foundations.Decision

namespace RepeatLower


/-- The lower risk holds with a single full-length sequence law even for a random
number of sampled sites and a random prefix length. -/
theorem prefix_floor {Ω : Type*} [Fintype Ω] {I : Ω → Type*}
    [∀ ω, Fintype (I ω)] [∀ ω, DecidableEq (I ω)] {p D : Ω → ℝ}
    {k : Ω → ℕ} {K : ℕ} {r η δ γ : ℝ} {P S : (n : ℕ) → ℝ → (Fin n → Bool) → ℝ}
    (family : IsPrefixFamily r η δ K P S) (hp : IsProbVec p) (hk : ∀ ω, k ω ≤ K)
    (hδ : 0 < δ) (hγ : γ < 1) (hD : ∀ ω, 0 < D ω)
    (small : ∀ ω, D ω ≤ (δ * (1 - γ) / 2) ^ 2)
    (rate : ∀ ω, Fintype.card (I ω) * (effectiveCount r (k ω) / η) ≤ 1 / D ω)
    (Q : (ω : Ω) → (I ω → Fin (k ω) → Bool) → ℝ) :
    ∃ (x : ℝ) (W : (Fin K → Bool) → ℝ), IsClusterSignLaw K r x W ∧
      γ * expectation p D ≤ expectation p fun ω =>
        expectation (tensor fun _ : I ω => W) fun z =>
          (Q ω (fun i => z i ∘ Fin.castLE (hk ω)) - x) ^ 2 := by
  let M (ω) (x : ℝ) := tensor (fun _ : I ω => P (k ω) x)
  let T (ω) (x : ℝ) (z : I ω → Fin (k ω) → Bool) := ∑ i, S (k ω) x (z i)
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
    info Q
  refine ⟨x, P K x, ⟨family.prob le_rfl hx, hx.trans family.unit, family.mean le_rfl hx,
    family.pair le_rfl hx, family.exchangeable le_rfl hx⟩, lower.trans_eq ?_⟩
  refine congrArg (expectation p) (funext fun ω => ?_)
  exact (copies_map (fun z => z ∘ Fin.castLE (hk ω)) (family.restrict (hk ω) hx)
    (fun z => (Q ω z - x) ^ 2)).symm

end RepeatLower

end RepeatedMeasurements.Statistics.Estimation
