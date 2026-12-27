module

public import RepeatedMeasurements.Foundations.Divergence.Hellinger
public import RepeatedMeasurements.Foundations.Probability.Product
public import Mathlib.Data.Int.CardIntervalMod

@[expose] public section

/-! # Values shown by random codes

A variable with many values can carry the same information as a variable with few values. Every one
of the few values gets some of the many values as its *codes*. Draw one of the few values and then
show one of its codes, all with the same probability. Anyone who sees the code can decode it, and
the choice of the code says nothing more.

* `Coding A V`: every value in `A` is a code of one value in `V`, and every value in `V` has a
  standard code. A coding exists as soon as `A` has at least as many values as `V`
  (`Coding.nonempty_of_card_le`). There are codings in which all values have almost the same number
  of codes (`Coding.exists_even`), and codings in which given codes stand for given values
  (`Coding.exists_decode_eq`).
* `Coding.spread p`: the law of the code when the value has the law `p`. Decoding gives back `p`
  (`Coding.pushMass_decode_spread`), and two laws are as hard to tell apart as before
  (`Coding.affinity_spread`).
* `Coding.pi`: codings of all variables give a coding of whole assignments. The number of codes of
  an assignment is the product of the numbers of codes of its values (`Coding.card_codes_pi`).
-/

namespace RepeatedMeasurements.Foundations.Probability

open RepeatedMeasurements.Foundations.Divergence (affinity)

universe u w w'

/-- A *coding* of the values in `V` by the values in `A`. Every value in `A` is a code of one value
in `V`. A value in `V` can have many codes, and one of them is its *standard code*. -/
structure Coding (A : Type w) (V : Type w') where
  /-- The value for which a code stands. -/
  decode : A → V
  /-- The standard code of a value. -/
  encode : V → A
  decode_encode : ∀ v, decode (encode v) = v

namespace Coding

section Single

variable {A : Type w} {V : Type w'} [Fintype A] [DecidableEq V] (C : Coding A V)

/-- All codes of the value `v`. -/
def codes (v : V) : Finset A := Finset.univ.filter fun a => C.decode a = v

theorem mem_codes {a : A} {v : V} : a ∈ C.codes v ↔ C.decode a = v := by simp [codes]

theorem card_codes_pos (v : V) : 0 < (C.codes v).card :=
  Finset.card_pos.2 ⟨C.encode v, C.mem_codes.2 (C.decode_encode v)⟩

/-- Draw a value with the probabilities `p` and then one of its codes, all with the same
probability. This is the probability of the code `a`. -/
noncomputable def spread (p : V → ℝ) (a : A) : ℝ := p (C.decode a) / (C.codes (C.decode a)).card

/-- Decoding a random code gives back the probabilities `p`. -/
theorem pushMass_decode_spread (p : V → ℝ) : pushMass C.decode (C.spread p) = p := by
  funext v
  have pos : ((C.codes v).card : ℝ) ≠ 0 := by exact_mod_cast (C.card_codes_pos v).ne'
  calc pushMass C.decode (C.spread p) v = ∑ _a ∈ C.codes v, p v / (C.codes v).card := by
        rw [pushMass, ← Finset.sum_filter]
        exact Finset.sum_congr rfl fun a ha => by rw [spread, (Finset.mem_filter.1 ha).2]
    _ = p v := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ pos]

variable [Fintype V]

theorem isProbVec_spread {p : V → ℝ} (h : IsProbVec p) : IsProbVec (C.spread p) :=
  ⟨fun _ => div_nonneg (h.nonneg _) (Nat.cast_nonneg _), by
    rw [← pushMass_sum C.decode, C.pushMass_decode_spread, h.sum_eq_one]⟩

/-- Showing random codes instead of values does not change the affinity of two laws. -/
theorem affinity_spread (p q : V → ℝ) : affinity (C.spread p) (C.spread q) = affinity p q := by
  have same (a : A) : √(C.spread p a * C.spread q a) = C.spread (fun v => √(p v * q v)) a := by
    rw [spread, spread, spread, div_mul_div_comm, Real.sqrt_div' _ (mul_self_nonneg _),
      Real.sqrt_mul_self (Nat.cast_nonneg _)]
  simp only [affinity, same]
  rw [← pushMass_sum C.decode, C.pushMass_decode_spread]

/-- **Even codings exist.** Let `A` have at least as many values as `V`. Then there is a coding in
which the number of codes of every value differs from `|A| / |V|` by less than one. A given `x` can
be made the standard code of a given `y`. -/
theorem exists_even (enough : Fintype.card V ≤ Fintype.card A) (x : A) (y : V) :
    ∃ C : Coding A V, C.encode y = x ∧
      ∀ v, |((C.codes v).card : ℝ) - Fintype.card A / Fintype.card V| < 1 := by
  have pos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨y⟩
  let number := Fintype.equivFin A
  let rest (a : A) : Fin (Fintype.card V) := ⟨number a % Fintype.card V, Nat.mod_lt _ pos⟩
  obtain ⟨name, hx⟩ : ∃ name : Fin (Fintype.card V) ≃ V, name (rest x) = y :=
    ⟨(Fintype.equivFin V).symm.trans (Equiv.swap ((Fintype.equivFin V).symm (rest x)) y), by simp⟩
  have small (v : V) : (name.symm v : ℕ) % Fintype.card V = name.symm v :=
    Nat.mod_eq_of_lt (name.symm v).2
  have onto : Function.Surjective fun a => name (rest a) := fun v =>
    ⟨number.symm ⟨name.symm v, (name.symm v).2.trans_le enough⟩, by simp [rest, small]⟩
  refine ⟨⟨fun a => name (rest a), Function.update (Function.surjInv onto) y x, fun v => ?_⟩,
    Function.update_self _ _ _, fun v => ?_⟩
  · rcases eq_or_ne v y with rfl | ne
    · rw [Function.update_self, hx]
    · rw [Function.update_of_ne ne, Function.surjInv_eq onto v]
  · have count : (Finset.univ.filter fun a => name (rest a) = v).card =
        (Fintype.card A).count (· ≡ name.symm v [MOD Fintype.card V]) := by
      rw [Nat.count_eq_card_filter_range, Finset.card_filter, Finset.card_filter,
        ← Fin.sum_univ_eq_sum_range fun k => if k ≡ name.symm v [MOD Fintype.card V] then 1 else 0,
        ← Equiv.sum_comp number]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [← Equiv.eq_symm_apply, Fin.ext_iff, rest, Nat.ModEq, small]
    have ceil := Nat.count_modEq_card_eq_ceil (Fintype.card A) pos (name.symm v)
    rw [← count, small, eq_comm, Int.ceil_eq_iff, sub_div, Int.cast_natCast] at ceil
    have part : ((name.symm v : ℕ) : ℚ) / Fintype.card V ∈ Set.Ico 0 1 :=
      ⟨by positivity, (div_lt_one (by exact_mod_cast pos)).2 (by exact_mod_cast (name.symm v).2)⟩
    have near : |((Finset.univ.filter fun a => name (rest a) = v).card : ℚ) -
        Fintype.card A / Fintype.card V| < 1 :=
      abs_lt.2 ⟨by linarith [ceil.2, part.2], by linarith [ceil.1, part.1]⟩
    simpa [codes] using (Rat.cast_lt (K := ℝ)).2 near

end Single

section Exist

variable {A : Type w} {B : Type w'} [Fintype A] [Fintype B]

/-- A variable with at least as many values can code the values of another one. -/
theorem nonempty_of_card_le [Nonempty B] (enough : Fintype.card B ≤ Fintype.card A) :
    Nonempty (Coding A B) :=
  have ⟨e⟩ := Function.Embedding.nonempty_of_card_le enough
  ⟨Function.invFun e, e, Function.leftInverse_invFun e.injective⟩

/-- **Given codes for given values.** Let `A` have more values than `B`, at least one more for each
`t`. Then there is a coding in which `a t` stands for `b t`, for all `t`. If `a s` and `a t` are the
same value, `b s` and `b t` have to be the same, too. -/
theorem exists_decode_eq [Nonempty B] {T : Type*} [Fintype T]
    (enough : Fintype.card B + Fintype.card T ≤ Fintype.card A) {a : T → A} {b : T → B}
    (h : b.FactorsThrough a) : ∃ C : Coding A B, ∀ t, C.decode (a t) = b t := by
  classical
  have room : Fintype.card B ≤ Fintype.card ((Finset.univ.image a)ᶜ : Finset A) := by
    rw [Fintype.card_coe, Finset.card_compl]
    have : (Finset.univ.image a).card ≤ Fintype.card T := Finset.card_image_le
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le room
  have other (v : B) : (e v : A) ∉ Finset.univ.image a := Finset.mem_compl.1 (e v).2
  let given := Function.extend a b fun _ => Classical.arbitrary B
  refine ⟨⟨fun c => if c ∈ Finset.univ.image a then given c else
    Function.invFun (fun v => (e v : A)) c, fun v => e v, fun v => ?_⟩, fun t => ?_⟩
  · simp only [other v, ite_false]
    exact Function.leftInverse_invFun (Subtype.val_injective.comp e.injective) v
  · simp only [Finset.mem_image_of_mem a (Finset.mem_univ t), ite_true]
    exact h.extend_apply _ t

end Exist

variable {ι : Type u} {A : ι → Type w} {V : ι → Type w'} (C : ∀ i, Coding (A i) (V i))

/-- Codings of all variables give a coding of whole assignments. -/
def pi : Coding (∀ i, A i) (∀ i, V i) where
  decode v i := (C i).decode (v i)
  encode v i := (C i).encode (v i)
  decode_encode v := funext fun i => (C i).decode_encode (v i)

/-- The number of codes of an assignment is the product of the numbers of codes of its values. -/
theorem card_codes_pi [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (V i)]
    (v : ∀ i, V i) : ((pi C).codes v).card = ∏ i, ((C i).codes (v i)).card := by
  rw [← Fintype.card_piFinset]
  congr 1
  ext a
  simp [mem_codes, pi, funext_iff]

end Coding

end RepeatedMeasurements.Foundations.Probability
