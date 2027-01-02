/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch4.Butterfly

/-!
# Chapter 4: the van den Berg-Kesten-Reimer inequality on the cube

Disjoint occurrence of two events on `{0,1}^n` has at most the probability of the two events in
independent copies: `2^n |A □ B| ≤ |A| |B|`.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace ProximityRoutesKPZ
namespace Ch4

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinates `K` of `x` alone force the event `A`. -/
def Forces (A : Finset (ι → Bool)) (x : ι → Bool) (K : Finset ι) : Prop :=
  ∀ y : ι → Bool, (∀ i ∈ K, y i = x i) → y ∈ A

/-- There are at most as many as the points of `A` whose antipode is in `B`. -/
lemma box_le_antipodal (A B D : Finset (ι → Bool))
    (hD : ∀ x ∈ D, ∃ K J : Finset ι, Disjoint K J ∧ Forces A x K ∧ Forces B x J) :
    D.card ≤ (A.filter fun x => (fun i => !(x i)) ∈ B).card := by
  classical
  choose! K J dis hA hB using hD
  set tip : (ι → Bool) → ι → Bool := fun x i => if i ∈ K x then x i else !(x i) with htip
  -- the butterflies with tip `x` and body `tip x`
  have key := butterfly D tip (A.filter fun x => (fun i => !(x i)) ∈ B) (by
    rintro z ⟨x, hx, red⟩ ⟨y, hy, yel⟩
    refine mem_filter.2 ⟨hA x hx z fun i hi => ?_, hB y hy _ fun i hi => ?_⟩
    · have e : tip x i = x i := if_pos hi
      rw [red i e, e]
    · have n : i ∉ K y := fun h => disjoint_left.1 (dis y hy) h hi
      have e : tip y i = !(y i) := if_neg n
      have ne : tip y i ≠ y i := by
        rw [e]
        cases y i <;> decide
      rw [yel i ne, e, Bool.not_not])
  exact key

/-- Each point of a finset is counted once over the values on a set of coordinates. -/
lemma card_slices (p : ι → Prop) [DecidablePred p] (E : Finset (ι → Bool)) :
    E.card = ∑ s : {i // ¬ p i} → Bool, (univ.filter fun t : {i // p i} → Bool =>
      (Equiv.piEquivPiSubtypeProd p fun _ => Bool).symm (t, s) ∈ E).card := by
  set e := Equiv.piEquivPiSubtypeProd p fun _ : ι => Bool with he
  have a : E.card = ∑ x : ι → Bool, if x ∈ E then 1 else 0 := by
    rw [sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id]
  rw [a, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_boole, Nat.cast_id]

/-- **The van den Berg-Kesten-Reimer inequality** on the cube: if every point of `D` has two
disjoint sets of coordinates forcing `A` and `B`, then `2^n |D| ≤ |A| |B|`. -/
theorem reimer (A B D : Finset (ι → Bool))
    (hD : ∀ x ∈ D, ∃ K J : Finset ι, Disjoint K J ∧ Forces A x K ∧ Forces B x J) :
    Fintype.card (ι → Bool) * D.card ≤ A.card * B.card := by
  classical
  have slice : ∀ m : ι → Bool, D.card ≤ (A.filter fun x => (fun i => xor (x i) (m i)) ∈ B).card := by
    intro m
    set p : ι → Prop := fun i => m i = true with hp
    set e := Equiv.piEquivPiSubtypeProd p fun _ : ι => Bool with he
    rw [card_slices p D, card_slices p]
    refine sum_le_sum fun s _ => ?_
    have yes : ∀ (t : {i // p i} → Bool) (i : ι) (h : p i), e.symm (t, s) i = t ⟨i, h⟩ :=
      fun t i h => dif_pos h
    have no : ∀ (t : {i // p i} → Bool) (i : ι) (h : ¬ p i), e.symm (t, s) i = s ⟨i, h⟩ :=
      fun t i h => dif_neg h
    have force : ∀ (E : Finset (ι → Bool)) (t : {i // p i} → Bool) (K : Finset ι),
        Forces E (e.symm (t, s)) K →
        Forces (univ.filter fun t => e.symm (t, s) ∈ E) t (K.subtype p) := by
      intro E t K h t' ht'
      refine mem_filter.2 ⟨mem_univ _, h _ fun i hi => ?_⟩
      by_cases q : p i
      · rw [yes t' i q, yes t i q]
        exact ht' ⟨i, q⟩ (mem_subtype.2 hi)
      · rw [no t' i q, no t i q]
    refine (box_le_antipodal (univ.filter fun t => e.symm (t, s) ∈ A)
      (univ.filter fun t => e.symm (t, s) ∈ B) (univ.filter fun t => e.symm (t, s) ∈ D)
      fun t ht => ?_).trans (card_le_card fun t ht => ?_)
    · obtain ⟨K, J, dis, hA, hB⟩ := hD _ (mem_filter.1 ht).2
      refine ⟨K.subtype p, J.subtype p, ?_, force A t K hA, force B t J hB⟩
      exact disjoint_left.2 fun i h1 h2 =>
        disjoint_left.1 dis (mem_subtype.1 h1) (mem_subtype.1 h2)
    · obtain ⟨h1, h2⟩ := mem_filter.1 ht
      have a := (mem_filter.1 h1).2
      have b := (mem_filter.1 h2).2
      refine mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨a, ?_⟩⟩
      have eq : (fun i => xor (e.symm (t, s) i) (m i)) = e.symm ((fun i => !(t i)), s) := by
        funext i
        by_cases q : p i
        · rw [yes _ i q, yes _ i q, show m i = true from q, Bool.xor_true]
        · rw [no _ i q, no _ i q, Bool.eq_false_iff.2 q, Bool.xor_false]
      rw [eq]
      exact b
  have total : ∑ m : ι → Bool, (A.filter fun x => (fun i => xor (x i) (m i)) ∈ B).card
      = A.card * B.card := by
    simp only [card_filter]
    rw [sum_comm]
    have one : ∀ x : ι → Bool,
        (∑ m : ι → Bool, if (fun i => xor (x i) (m i)) ∈ B then 1 else 0) = B.card := by
      intro x
      let f : (ι → Bool) → (ι → Bool) := fun m i => xor (x i) (m i)
      have inv : Function.Involutive f := fun m => by
        funext i
        change xor (x i) (xor (x i) (m i)) = m i
        rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
      refine (Equiv.sum_comp (inv.toPerm f) fun y => if y ∈ B then 1 else 0).trans ?_
      rw [sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id]
    simp only [one]
    rw [sum_const, smul_eq_mul]
  rw [← total, ← card_univ, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun m _ => slice m

end Ch4
end ProximityRoutesKPZ
