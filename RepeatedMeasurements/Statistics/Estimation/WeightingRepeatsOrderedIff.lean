module

public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedIffStatement
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsOrderedCap
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatsClusterIff
public import RepeatedMeasurements.Statistics.Estimation.WeightingRepeatLowerMatrix
import Mathlib.Tactic

@[expose] public section

/-! # Exact universal threshold for ordered covariance experiments -/

namespace RepeatedMeasurements.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset Filter
open RepeatedMeasurements.Foundations.Decision RepeatedMeasurements.Foundations.Probability

noncomputable section

open Matrix

namespace OrderedReadingLaw

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {K : ℕ} {G : Matrix (Fin K) (Fin K) ℝ} {D : Set ℝ} {x : ℝ}
    {P : (Fin K → α) → ℝ} {Y : Fin K → (Fin K → α) → ℝ}

theorem mean_integral (h : OrderedReadingLaw G D x P Y) (i : Fin K) :
    (∫ z, Y i z ∂toMeasure P h.prob) = x :=
  (expectation_eq_integral h.prob _).symm.trans (h.mean i)

theorem realized (h : OrderedReadingLaw G D x P Y) :
    readingCovariance (toMeasure P h.prob) Y = (1 - x ^ 2) • G := by
  ext i j
  change cov[Y i, Y j; toMeasure P h.prob] = (1 - x ^ 2) * G i j
  unfold ProbabilityTheory.covariance
  rw [h.mean_integral, h.mean_integral]
  exact (expectation_eq_integral h.prob _).symm.trans (h.covariance i j)

theorem admissible (h : OrderedReadingLaw G D x P Y) (ι : Type*) :
    OrderedReadings (fun _ : ι => toMeasure P h.prob) (fun _ => Y) (fun _ => x) G := by
  refine ⟨fun _ => inferInstance, fun _ => h.unit, ?_, fun _ => h.mean_integral, ?_⟩
  · intro i j
    refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ z, ‖Y j z‖) ?_
    exact .of_forall fun z => single_le_sum (fun t _ => norm_nonneg (Y j t)) (mem_univ z)
  · intro i
    left
    rw [h.realized, sub_self]
    exact PosSemidef.zero

end OrderedReadingLaw

namespace OrderedUniversal

variable {τ Ω α : Type} [DecidableEq τ] [Fintype Ω] [Fintype α]
    {a : τ → ℝ} {k : τ → ℕ} {K N : ℕ} {hk : ∀ t, k t ≤ K}
    {G : Matrix (Fin K) (Fin K) ℝ} {D : Set ℝ} {C : ℝ}
    {permit : ℝ → Matrix (Fin K) (Fin K) ℝ → Prop}
    {p : Ω → ℝ} {A : Ω → Finset (Fin N)} {label : Ω → τ}

/-- Lower examples built from a single finite law test the original
integral guarantee, even if each covariance ceiling must be attained. -/
theorem no_gap (hu : OrderedUniversal a k hk G D permit C)
    (hc : ∀ x : ℝ, |x| ≤ 1 → permit x ((1 - x ^ 2) • G))
    (hn : 0 < N) (hp : IsProbVec p)
    (hf : ∀ i t, expectation p (fun ω => if label ω = t ∧ i ∈ A ω then 1 else 0) = a t) :
    ¬OrderedCounterexample p A (fun ω => k (label ω)) (fun ω => hk (label ω)) G α D C := by
  rintro ⟨E, L, gap, ⟨w, hw⟩, lower⟩
  obtain ⟨T, hT⟩ := hu N hn p A label hp hf (weighting w) E
    (fun y hy => hw y fun i => (hy i).le)
  let F (ω : Ω) (y : ↥(A ω) → Fin (k (label ω)) → ℝ) := T ω (fun j => y j.1 j.2)
  obtain ⟨x, P, Y, hP, hL⟩ := lower F
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have upper := (hT _ _ _ _ (hP.admissible (Fin N))
    (fun _ j => .of_forall fun z => hP.support j z)
    (fun _ => by rw [hP.realized]; exact hc x hP.unit)).2
  apply not_le.mpr gap
  refine hL.trans (Eq.trans_le ?_ upper)
  apply congrArg (expectation p)
  funext ω
  let _ : NeZero N := ⟨hn.ne'⟩
  have ht : (∑ i, uniformVec (Fin N) i * x) = x :=
    expectation_const_of_sum isProbVec_uniformVec.sum_eq_one _
  unfold clusterLoss
  rw [ht]
  exact (restrict_product_expectation hP.prob (A ω)
    (fun z => (F ω (fun i j => Y (Fin.castLE (hk (label ω)) j) (z i)) - x) ^ 2)).symm

end OrderedUniversal

/-- The matrix comparison is sharp if simultaneous finite lower experiments
are available. The lower construction is the only step depending on them. -/
theorem weightingRepeatsOrderedIff_of_lower {K : ℕ} {G : Matrix (Fin K) (Fin K) ℝ}
    {α : Type} [Fintype α] {D : Set ℝ}
    (hG : G.PosDef) (hd : ∀ i, G i i = 1)
    (lower : WeightingRepeatLowerMatrix G (orderedPrecision G) α D) :
    WeightingRepeatsOrderedIff G D := by
  intro τ _ _ _ a k C ha ha' hpos hk permit hpermit
  constructor
  · intro hu
    by_contra hf
    push Not at hf
    have hg : C < 1 ∨ (∃ t, 0 < a t ∧ C * orderedPrecision G (k t) ≤ 1) ∨
        1 - ∑ t, a t < ∑ t, a t / (C * orderedPrecision G (k t) - 1) := by
      by_cases hc : C < 1
      · exact Or.inl hc
      refine Or.inr ?_
      by_cases ht : ∃ t, 0 < a t ∧ C * orderedPrecision G (k t) ≤ 1
      · exact Or.inl ht
      push Not at ht
      exact Or.inr (hf (not_lt.mp hc) ht)
    obtain ⟨Ω, _, N, hn, p, A, label, hp, hfreq, gap⟩ := lower a k C ha ha' hpos hk hg
    exact hu.no_gap hpermit hn hp hfreq gap
  · rintro ⟨hC, hg, hc⟩ Ω _ N hn p A label hp hf Q R he
    have h := ClusterUniversal.precision_profile hp hf hg hc (uniformVec (Fin N))
    refine ⟨scoreInterpolate (orderedScore G) (fun ω _ => k (label ω)) Q, ?_⟩
    intro X _ P Y m hP _ _
    exact weightingRepeatsOrdered p A _ (fun ω _ => k (label ω)) K
      (fun ω _ => hk (label ω)) G C hp h (fun ω _ _ => hpos (label ω)) hG hd hC Q R he P Y m hP

theorem weightingRepeatsOrderedIff_of_witness {K : ℕ} {G : Matrix (Fin K) (Fin K) ℝ}
    {α : Type} [Fintype α] [Nonempty α] {D : Set ℝ}
    (hG : G.PosDef) (hd : ∀ i, G i i = 1) (one : (1 : ℝ) ∈ D) (neg : (-1 : ℝ) ∈ D)
    (witness : OrderedWitness G (orderedPrecision G) α D) :
    WeightingRepeatsOrderedIff G D :=
  weightingRepeatsOrderedIff_of_lower hG hd
    (weightingRepeatLowerMatrix_of_witness one neg
      (fun _ => one_le_orderedPrecision hG hd) witness)

end

end RepeatedMeasurements.Statistics.Estimation
