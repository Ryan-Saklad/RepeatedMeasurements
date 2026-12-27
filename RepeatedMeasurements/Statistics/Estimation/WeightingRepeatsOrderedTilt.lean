module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedFamiliesStatement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

@[expose] public section

/-! # A quadratic perturbation shared by all prefixes

A full-support experiment P at zero, score F, and signed quadrature Q
give probabilities (1 − x² + x F) P + x² Q in a neighborhood of zero.
The quadrature need only get the zeroth, first and second moments right.
The continuity step follows WeightingRepeatsInformation for the urn.
-/

noncomputable section

namespace RepeatedMeasurements.Statistics.Estimation.OrderedExperiment

open Matrix Finset Filter
open scoped Topology
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

variable {K : ℕ} {α : Type} [Fintype α]
variable {R : Matrix (Fin K) (Fin K) ℝ} {ν : ℕ → ℝ}
variable {P Q F : (Fin K → α) → ℝ} {Y : Fin K → (Fin K → α) → ℝ}

/-- Moments of the reference measures and conditional projections of
the score. Only the base law P needs positive masses. -/
structure Tilt (R : Matrix (Fin K) (Fin K) ℝ) (ν : ℕ → ℝ)
    (P Q F : (Fin K → α) → ℝ) (Y : Fin K → (Fin K → α) → ℝ) : Prop where
  pos : ∀ w, 0 < P w
  norm : ∑ w, P w = 1
  centered : expectation P F = 0
  mean : ∀ i, expectation P (Y i) = 0
  second : ∀ i j, expectation P (fun w => Y i w * Y j w) = R i j
  firstScore : ∀ i, expectation P (fun w => F w * Y i w) = 1
  secondScore : ∀ i j, expectation P (fun w => F w * (Y i w * Y j w)) = 0
  quad : ∑ w, Q w = 1
  quadMean : ∀ i, expectation Q (Y i) = 0
  quadSecond : ∀ i j, expectation Q (fun w => Y i w * Y j w) = 1
  causal : ∀ {k : ℕ} (hk : k ≤ K) {z w : Fin K → α},
    z ∘ Fin.castLE hk = w ∘ Fin.castLE hk → ∀ i : Fin k,
      Y (Fin.castLE hk i) z = Y (Fin.castLE hk i) w
  project : ∀ {k : ℕ} (hk : k ≤ K), ∃ G : (Fin K → α) → ℝ,
    expectation P (fun w => G w ^ 2) = ν k ∧
    ∀ f : (Fin k → α) → ℝ, expectation P (fun w => F w * f (w ∘ Fin.castLE hk)) =
      expectation P (fun w => G w * f (w ∘ Fin.castLE hk))

namespace Tilt

variable [Nonempty α] [DecidableEq α]

/-- Truncation. Values for lengths above K are never used. -/
def truncate (k : ℕ) (w : Fin K → α) : Fin k → α :=
  fun i => if hi : i.val < K then w ⟨i.val, hi⟩ else Classical.arbitrary α

omit [Fintype α] [DecidableEq α] in
theorem truncate_eq {k : ℕ} (hk : k ≤ K) (w : Fin K → α) :
    truncate k w = w ∘ Fin.castLE hk := by
  funext i
  rw [truncate, dite_eq_left (lt_of_lt_of_le i.isLt hk)]
  rfl

omit [Fintype α] [DecidableEq α] in
theorem surjective {k : ℕ} (hk : k ≤ K) :
    Function.Surjective (truncate (K := K) (α := α) k) := by
  intro y
  refine ⟨fun i => if hi : i.val < k then y ⟨i.val, hi⟩ else Classical.arbitrary α, ?_⟩
  rw [truncate_eq hk]
  funext i
  simp

variable (P Q F)

def first (k : ℕ) := pushMass (truncate k) (fun w => P w * F w)

def secondTerm (k : ℕ) := pushMass (truncate k) Q - pushMass (truncate k) P

def mass (k : ℕ) (x : ℝ) (y : Fin k → α) : ℝ :=
  pushMass (truncate k) P y + x * first P F k y + x ^ 2 * secondTerm P Q k y

def slope (k : ℕ) (x : ℝ) (y : Fin k → α) : ℝ :=
  first P F k y + 2 * x * secondTerm P Q k y

def score (k : ℕ) (x : ℝ) (y : Fin k → α) : ℝ :=
  slope P Q F k x y / mass P Q F k x y

def info (k : ℕ) (x : ℝ) : ℝ :=
  expectation (mass P Q F k x) fun y => score P Q F k x y ^ 2

theorem integrate (k : ℕ) (x : ℝ) (f : (Fin k → α) → ℝ) :
    expectation (mass P Q F k x) f =
      (1 - x ^ 2) * expectation P (fun w => f (truncate k w)) +
      x * expectation P (fun w => F w * f (truncate k w)) +
      x ^ 2 * expectation Q (fun w => f (truncate k w)) := by
  simp only [mass, first, secondTerm, expectation, Pi.sub_apply, add_mul, sub_mul,
    sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum, pushMass_integral]
  ring

theorem at_full (x : ℝ) (f : (Fin K → α) → ℝ) :
    expectation (mass P Q F K x) f =
      (1 - x ^ 2) * expectation P f + x * expectation P (fun w => F w * f w) +
      x ^ 2 * expectation Q f := by
  rw [integrate]
  simp [truncate_eq (le_refl K)]

theorem restrict {k : ℕ} (hk : k ≤ K) (x : ℝ) (f : (Fin k → α) → ℝ) :
    expectation (mass P Q F K x) (fun w => f (w ∘ Fin.castLE hk)) =
      expectation (mass P Q F k x) f := by
  rw [at_full, integrate]
  simp only [truncate_eq hk]

theorem slope_eq {k : ℕ} {x : ℝ} {y : Fin k → α} (h : 0 < mass P Q F k x y) :
    mass P Q F k x y * score P Q F k x y = slope P Q F k x y := by
  rw [score, mul_div_cancel₀ _ h.ne']

theorem derivative {k : ℕ} {x : ℝ} {y : Fin k → α} (h : 0 < mass P Q F k x y) :
    HasDerivAt (fun t => mass P Q F k t y) (mass P Q F k x y * score P Q F k x y) x := by
  rw [slope_eq P Q F h]
  have hder := (((hasDerivAt_id' x).mul_const (first P F k y)).const_add
    (pushMass (truncate k) P y)).fun_add (((hasDerivAt_id' x).pow 2).mul_const (secondTerm P Q k y))
  simpa [slope, mass] using hder

variable {P Q F} (h : Tilt R ν P Q F Y)

include h

theorem normalized (k : ℕ) (x : ℝ) : ∑ y, mass P Q F k x y = 1 := by
  simp only [mass, first, secondTerm, Pi.sub_apply, sum_add_distrib, ← mul_sum,
    sum_sub_distrib, pushMass_sum, h.norm, h.quad, show ∑ w, P w * F w = 0 from h.centered]
  ring

theorem sum_slope (k : ℕ) (x : ℝ) : ∑ y, slope P Q F k x y = 0 := by
  simp only [slope, first, secondTerm, Pi.sub_apply, sum_add_distrib, ← mul_sum,
    sum_sub_distrib, pushMass_sum, h.norm, h.quad, show ∑ w, P w * F w = 0 from h.centered]
  ring

theorem realizedMean (x : ℝ) (i : Fin K) :
    expectation (mass P Q F K x) (Y i) = x := by
  rw [at_full, h.mean, h.firstScore, h.quadMean]
  ring

theorem realizedCovariance (x : ℝ) (i j : Fin K) :
    expectation (mass P Q F K x) (fun w => (Y i w - x) * (Y j w - x)) =
    (1 - x ^ 2) * R i j := by
  simp only [sub_mul, mul_sub, expectation_sub, expectation_const_mul, expectation_mul_const,
    h.realizedMean, expectation_const, h.normalized]
  rw [at_full, h.second, h.secondScore, h.quadSecond]
  ring

theorem basePositive {k : ℕ} (hk : k ≤ K) (y : Fin k → α) : 0 < mass P Q F k 0 y := by
  simp only [mass, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero, pushMass]
  obtain ⟨w, hw⟩ := surjective hk y
  refine sum_pos' (fun i _ => ?_) ⟨w, mem_univ _, by simp [hw, h.pos]⟩
  split
  · exact (h.pos _).le
  · exact le_rfl

/-- An L² contraction at zero. Pull the marginal score back to the full
space and compare it with any function giving the same prefix integrals. -/
theorem projected {k : ℕ} (hk : k ≤ K) : info P Q F k 0 ≤ ν k := by
  obtain ⟨G, hG, hf⟩ := h.project hk
  let s := score P Q F k 0
  let u := fun w : Fin K → α => s (truncate k w)
  have hu : info P Q F k 0 = expectation P (fun w => u w ^ 2) := by
    rw [info, integrate]
    simp [u, s]
  have hv : info P Q F k 0 = expectation P (fun w => G w * u w) := by
    have hp : info P Q F k 0 = expectation (first P F k) s := by
      unfold info expectation
      apply sum_congr rfl
      intro y _
      change mass P Q F k 0 y * score P Q F k 0 y ^ 2 = _
      rw [sq, ← mul_assoc, slope_eq _ _ _ (h.basePositive hk y)]
      simp [slope, s]
    rw [hp, first, expectation, pushMass_integral]
    have hp' := hf s
    simp only [← truncate_eq hk] at hp'
    rw [← show expectation P (fun w => F w * u w) = expectation P (fun w => G w * u w)
      from hp']
    simp [expectation, u, mul_assoc]
  have hi : 0 ≤ expectation P (fun w => (u w - G w) ^ 2) :=
    sum_nonneg fun w _ => mul_nonneg (h.pos w).le (sq_nonneg _)
  have e : expectation P (fun w => (u w - G w) ^ 2) =
      expectation P (fun w => u w ^ 2) -
      2 * expectation P (fun w => G w * u w) + expectation P (fun w => G w ^ 2) := by
    rw [← expectation_const_mul, ← expectation_sub, ← expectation_add]
    congr 1
    funext w
    ring
  linarith

theorem continuousInfo {k : ℕ} (hk : k ≤ K) : ContinuousAt (info P Q F k) 0 := by
  have hm (y : Fin k → α) : ContinuousAt (fun x => mass P Q F k x y) 0 := by
    unfold mass
    fun_prop
  have hs (y : Fin k → α) : ContinuousAt (fun x => score P Q F k x y) 0 := by
    unfold score
    apply ContinuousAt.div _ (hm y) (h.basePositive hk y).ne'
    unfold slope
    fun_prop
  exact tendsto_finsetSum _ fun y _ => (hm y).mul ((hs y).pow 2)

theorem eventualInfo {η : ℝ} (hη : 0 < η) (hη' : η < 1)
    (hp : ∀ k, 0 < k → k ≤ K → 0 < ν k) {k : ℕ} (hk : k ≤ K) :
    ∀ᶠ x in 𝓝 (0 : ℝ), info P Q F k x ≤ ν k / η := by
  rcases k.eq_zero_or_pos with rfl | hk'
  · have hs (x : ℝ) (y : Fin 0 → α) : slope P Q F 0 x y = 0 := by
      simpa [Fintype.sum_unique, Subsingleton.elim (default : Fin 0 → α) y]
        using h.sum_slope 0 x
    have hn := h.projected hk
    simp [info, expectation, score, hs] at hn
    exact .of_forall fun x => by
      simpa [info, expectation, score, hs] using div_nonneg hn hη.le
  have ht : info P Q F k 0 < ν k / η := by
    apply lt_of_le_of_lt (h.projected hk)
    rw [lt_div_iff₀ hη]
    exact mul_lt_of_lt_one_right (hp k hk' hk) hη'
  exact ((h.continuousInfo hk).eventually (gt_mem_nhds ht)).mono fun _ hlt => le_of_lt hlt

/-- A finite family of prefix criteria can be met in one neighborhood. -/
theorem experiment (hp : ∀ k, 0 < k → k ≤ K → 0 < ν k)
    {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    ∃ δ : ℝ, 0 < δ ∧
      OrderedPrefixFamily R ν η δ α (mass P Q F) (score P Q F) Y ∧
      ∀ {k : ℕ} {x : ℝ}, k ≤ K → |x| ≤ δ → ∀ y, 0 < mass P Q F k x y := by
  have hpos (k : ℕ) (hk : k ≤ K) (y : Fin k → α) :
      ∀ᶠ x in 𝓝 (0 : ℝ), 0 < mass P Q F k x y := by
    have hc : ContinuousAt (fun x => mass P Q F k x y) 0 := by
      unfold mass
      fun_prop
    exact continuousAt_const.eventually_lt hc (h.basePositive hk y)
  have hall : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ i : Fin (K + 1),
      (∀ y : Fin i.val → α, 0 < mass P Q F i.val x y) ∧
      info P Q F i.val x ≤ ν i.val / η :=
    eventually_all.mpr fun i =>
      (eventually_all.mpr (hpos i.val (Nat.le_of_lt_succ i.isLt))).and
        (h.eventualInfo hη hη' hp (Nat.le_of_lt_succ i.isLt))
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hall
  have hs {k : ℕ} {x : ℝ} (hk : k ≤ K) (hx : |x| ≤ min 1 (ε / 2)) :=
    @he x (by rw [Real.dist_eq, sub_zero]; linarith [hx.trans (min_le_right _ _)])
      ⟨k, Nat.lt_succ_of_le hk⟩

  refine ⟨min 1 (ε / 2), by positivity, ?_, fun hk hx => (hs hk hx).1⟩
  refine ⟨min_le_left _ _, ?_, fun _ => h.realizedMean _, fun _ => h.realizedCovariance _,
    h.causal, fun hk _ => restrict P Q F hk _, ?_, ?_, fun hk hx => (hs hk hx).2⟩
  · intro k x hk hx
    exact ⟨fun y => ((hs hk hx).1 y).le, h.normalized k x⟩
  · intro k x hk hx y
    exact derivative _ _ _ ((hs hk hx).1 y)
  · intro k x hk hx
    rw [← h.sum_slope k x]
    exact sum_congr rfl fun y _ => slope_eq _ _ _ ((hs hk hx).1 y)

theorem witness {D : Set ℝ} (hD : ∀ i w, Y i w ∈ D)
    (hp : ∀ k, 0 < k → k ≤ K → 0 < ν k) : OrderedWitness R ν α D := by
  intro η hη hη'
  obtain ⟨δ, hd, he, _⟩ := h.experiment hp hη hη'
  exact ⟨δ, hd, _, _, _, he, hD⟩

end Tilt
end RepeatedMeasurements.Statistics.Estimation.OrderedExperiment
