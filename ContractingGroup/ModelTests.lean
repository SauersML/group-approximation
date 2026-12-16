/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import ContractingGroup.Solution
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Sum
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests of the definitions

Each definition of the shared block is tried on objects where the answer is known, at least one where it holds and one
where it fails, so that a definition that is accidentally always true or always false is caught. Nothing here is part of
the compared statement.

* Amenable: the group with one element is; the group of all permutations of a countable set is not.
* Self-similar and contracting: let the permutations of the alphabet act on every letter of a word. For the alphabet
  with one letter the group with one element is contracting. For the alphabet `ℕ` this group is self-similar and not
  contracting, because every element is its own section at every word. The group of all permutations of the words is not
  self-similar.
* Word length: it is `0` for `1`, and `1` for an element of `S` that is not `1`.
* Contracting with the word length: true for the empty set `S`, false for a permutation that changes the length of
  words.
-/

set_option autoImplicit false

open Equiv

namespace ContractingGroup

/-! ### Amenable groups -/

/-- The group with one element is amenable. -/
example : IsAmenable PUnit.{1} := by
  classical
  refine ⟨⟨fun A => if PUnit.unit ∈ A then 1 else 0, fun A => ?_, ?_, fun A B h => ?_, fun g A => ?_⟩⟩
  · show (0 : ℝ) ≤ if PUnit.unit ∈ A then 1 else 0
    split_ifs <;> norm_num
  · exact ite_eq_left (Set.mem_univ _)
  · show (if PUnit.unit ∈ A ∪ B then (1 : ℝ) else 0) =
      (if PUnit.unit ∈ A then 1 else 0) + if PUnit.unit ∈ B then 1 else 0
    by_cases hA : PUnit.unit ∈ A
    · have hB : PUnit.unit ∉ B := Set.disjoint_left.1 h hA
      rw [ite_eq_left (Set.mem_union_left B hA), ite_eq_left hA, ite_eq_right hB, add_zero]
    · by_cases hB : PUnit.unit ∈ B
      · rw [ite_eq_left (Set.mem_union_right A hB), ite_eq_right hA, ite_eq_left hB, zero_add]
      · have hAB : PUnit.unit ∉ A ∪ B := fun h1 => ((Set.mem_union _ _ _).1 h1).elim hA hB
        rw [ite_eq_right hAB, ite_eq_right hA, ite_eq_right hB, add_zero]
  · have h1 : (fun x => g * x) '' A = A := by
      refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ⟨x, hx, rfl⟩⟩
      obtain ⟨y, hy, _⟩ := hx
      exact hy
    show (if PUnit.unit ∈ (fun x => g * x) '' A then (1 : ℝ) else 0) = if PUnit.unit ∈ A then 1 else 0
    rw [h1]

/-- Three copies of `ℕ`. -/
abbrev Three : Type := ℕ ⊕ (ℕ ⊕ ℕ)

/-- The number of the copy. -/
def part : Three → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

/-- The three copies change places. -/
def turn : Perm Three := (Equiv.sumAssoc ℕ ℕ ℕ).symm.trans (Equiv.sumComm (ℕ ⊕ ℕ) ℕ)

/-- The copy `0` goes to the copies `0` and `1`, and the copies `1` and `2` go to the copy `2`. -/
def gather : Perm Three :=
  (Equiv.sumCongr Equiv.natSumNatEquivNat.symm Equiv.natSumNatEquivNat).trans (Equiv.sumAssoc ℕ ℕ ℕ)

/-- An invariant measure on the permutations gives one on the three copies. -/
theorem measure_eq (m : InvariantMean (Perm Three)) (p : Perm Three) (S T : Three → Prop)
    (h : ∀ x, S x ↔ T (p x)) : m.measure {g | S (g (Sum.inl 0))} = m.measure {g | T (g (Sum.inl 0))} := by
  rw [← m.invariant p {g | S (g (Sum.inl 0))}]
  refine congrArg m.measure (Set.ext fun g => ⟨fun hg => ?_, fun hg => ?_⟩)
  · obtain ⟨k, hk, hkg⟩ := hg
    have h1 : p * k = g := hkg
    have h2 : T (p (k (Sum.inl 0))) := (h _).1 hk
    show T (g (Sum.inl 0))
    rw [← h1]
    exact h2
  · refine ⟨p⁻¹ * g, ?_, mul_inv_cancel_left p g⟩
    show S (p⁻¹ (g (Sum.inl 0)))
    refine (h _).2 ?_
    have h1 : p (p⁻¹ (g (Sum.inl 0))) = g (Sum.inl 0) := p.apply_symm_apply _
    rw [h1]
    exact hg

/-- The group of all permutations of a countable set is not amenable: the three copies have the same measure, and the
first has the same measure as the first two together. -/
example : ¬ IsAmenable (Perm Three) := by
  rintro ⟨m⟩
  have h1 := measure_eq m turn (fun x => part x = 0) (fun x => part x = 1) fun x => by
    rcases x with n | n | n <;> simp [turn, part]
  have h2 := measure_eq m turn (fun x => part x = 1) (fun x => part x = 2) fun x => by
    rcases x with n | n | n <;> simp [turn, part]
  have h3 := measure_eq m gather (fun x => part x = 0) (fun x => part x = 0 ∨ part x = 1) fun x => by
    rcases x with n | y
    · refine ⟨fun _ => ?_, fun _ => rfl⟩
      show part (Equiv.sumAssoc ℕ ℕ ℕ (Sum.inl (Equiv.natSumNatEquivNat.symm n))) = 0 ∨
        part (Equiv.sumAssoc ℕ ℕ ℕ (Sum.inl (Equiv.natSumNatEquivNat.symm n))) = 1
      rcases Equiv.natSumNatEquivNat.symm n with k | k
      · exact Or.inl rfl
      · exact Or.inr rfl
    · show part (Sum.inr y) = 0 ↔ part (gather (Sum.inr y)) = 0 ∨ part (gather (Sum.inr y)) = 1
      have h4 : part (gather (Sum.inr y)) = 2 := rfl
      have h5 : part (Sum.inr y) ≠ 0 := by rcases y with k | k <;> simp [part]
      rw [h4]
      exact ⟨fun h => absurd h h5, fun h => by omega⟩
  have h4 := m.additive {g | part (g (Sum.inl 0)) = 0} {g | part (g (Sum.inl 0)) = 1}
    (Set.disjoint_left.2 fun g (h : part _ = 0) (h' : part _ = 1) => absurd (h.symm.trans h') zero_ne_one)
  have h5 := m.additive {g | part (g (Sum.inl 0)) = 0 ∨ part (g (Sum.inl 0)) = 1} {g | part (g (Sum.inl 0)) = 2}
    (Set.disjoint_left.2 fun g (h : part _ = 0 ∨ part _ = 1) (h' : part _ = 2) => by omega)
  have h6 : ({g | part (g (Sum.inl 0)) = 0} ∪ {g | part (g (Sum.inl 0)) = 1} : Set (Perm Three)) =
      {g | part (g (Sum.inl 0)) = 0 ∨ part (g (Sum.inl 0)) = 1} := rfl
  have h7 : ({g | part (g (Sum.inl 0)) = 0 ∨ part (g (Sum.inl 0)) = 1} ∪ {g | part (g (Sum.inl 0)) = 2} :
      Set (Perm Three)) = Set.univ := by
    refine Set.eq_univ_of_forall fun g => ?_
    show (part (g (Sum.inl 0)) = 0 ∨ part (g (Sum.inl 0)) = 1) ∨ part (g (Sum.inl 0)) = 2
    rcases g (Sum.inl 0) with n | n | n
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl
  rw [h6] at h4
  rw [h7, m.measure_univ] at h5
  linarith

/-! ### Sections -/

/-- The section of `1` at any word is `1`. -/
example (v : List ℕ) : IsSection 1 v 1 := fun _ => rfl

/-- The section of `1` at the empty word is not the permutation that exchanges the empty word and the word `0`. -/
example : ¬ IsSection (1 : Perm (List ℕ)) [] (swap [] [0]) := by
  intro h
  have h1 := h []
  rw [swap_apply_left] at h1
  exact absurd h1 (by simp)

/-! ### Self-similar and contracting groups -/

/-- A permutation of the alphabet acts on every letter of a word. -/
def letterwise (X : Type) : Perm X →* Perm (List X) where
  toFun p := ⟨List.map p, List.map p.symm, fun w => by simp, fun w => by simp⟩
  map_one' := Equiv.ext fun w => List.map_id w
  map_mul' p q := Equiv.ext fun w => by
    have h : (w.map q).map p = w.map (⇑p ∘ ⇑q) := List.map_map
    exact h.symm

theorem letterwise_apply {X : Type} (p : Perm X) (w : List X) : letterwise X p w = w.map p := rfl

theorem isSection_letterwise {X : Type} (p : Perm X) (v : List X) :
    IsSection (letterwise X p) v (letterwise X p) := fun w => by
  rw [letterwise_apply, letterwise_apply, letterwise_apply, List.map_append]

theorem isSelfSimilar_letterwise (X : Type) : IsSelfSimilar (letterwise X).range := by
  rintro _ ⟨p, rfl⟩
  exact ⟨fun v => by rw [letterwise_apply, List.length_map], fun v => ⟨_, ⟨p, rfl⟩, isSection_letterwise p v⟩⟩

/-- The group of all permutations of the words is not self-similar: some permutations change the length. -/
example : ¬ IsSelfSimilar (⊤ : Subgroup (Perm (List ℕ))) := by
  intro h
  have h1 := (h (swap [] [0]) (Subgroup.mem_top _)).1 []
  rw [swap_apply_left] at h1
  exact absurd h1 (by simp)

/-- The group with one element is contracting. -/
example : IsContracting (⊥ : Subgroup (Perm (List Unit))) := by
  refine ⟨fun g hg => ?_, {1}, Set.finite_singleton 1, fun g hg => ?_, fun g hg => ⟨0, fun v _ => ?_⟩⟩
  · rw [Subgroup.mem_bot.1 hg]
    exact ⟨fun _ => rfl, fun _ => ⟨1, Subgroup.mem_bot.2 rfl, fun _ => rfl⟩⟩
  · exact Subgroup.mem_bot.2 hg
  · rw [Subgroup.mem_bot.1 hg]
    exact ⟨1, Set.mem_singleton 1, fun _ => rfl⟩

/-- For the alphabet `ℕ` the group that acts letter by letter is self-similar and not contracting. -/
example : IsSelfSimilar (letterwise ℕ).range ∧ ¬ IsContracting (letterwise ℕ).range := by
  refine ⟨isSelfSimilar_letterwise ℕ, ?_⟩
  rintro ⟨_, N, hN, _, h⟩
  have h1 : ∀ p : Perm ℕ, letterwise ℕ p ∈ N := by
    intro p
    obtain ⟨n, hn⟩ := h (letterwise ℕ p) ⟨p, rfl⟩
    obtain ⟨k, hk, hk'⟩ := hn (List.replicate (n + 1) 0) (by simp)
    have h2 : k = letterwise ℕ p := Equiv.ext fun w =>
      List.append_cancel_left ((hk' w).symm.trans (isSection_letterwise p _ w))
    rw [← h2]
    exact hk
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => letterwise ℕ (swap 0 n)) ?_ (fun n => h1 _) hN
  intro a b hab
  have h2 : letterwise ℕ (swap 0 a) [0] = letterwise ℕ (swap 0 b) [0] := congrArg (fun g : Perm (List ℕ) => g [0]) hab
  have h3 : [swap 0 a 0] = [swap 0 b 0] := h2
  rw [swap_apply_left, swap_apply_left] at h3
  exact (List.cons.inj h3).1

/-! ### The word length -/

theorem wordLength_one {P : Type} [Group P] (S : Set P) : wordLength S 1 = 0 :=
  Nat.le_zero.1 (Nat.sInf_le ⟨[], rfl, fun _ hs => absurd hs List.not_mem_nil, List.prod_nil⟩)

example {P : Type} [Group P] (S : Set P) (g : P) (hg : g ∈ S) (h1 : g ≠ 1) : wordLength S g = 1 := by
  have h2 : ∀ s ∈ [g], s ∈ S ∨ s⁻¹ ∈ S := fun s hs => Or.inl (by rwa [List.mem_singleton.1 hs])
  have h3 : wordLength S g ≤ 1 := Nat.sInf_le ⟨[g], rfl, h2, List.prod_singleton⟩
  have h4 : wordLength S g ≠ 0 := by
    intro h5
    have h6 : {n : ℕ | ∃ l : List P, l.length = n ∧ (∀ s ∈ l, s ∈ S ∨ s⁻¹ ∈ S) ∧ l.prod = g}.Nonempty :=
      ⟨1, [g], rfl, h2, List.prod_singleton⟩
    obtain ⟨l, h7, _, h8⟩ := Nat.sInf_mem h6
    have h9 : l = [] := List.length_eq_zero_iff.1 (h7.trans h5)
    rw [h9, List.prod_nil] at h8
    exact h1 h8.symm
  omega

/-- The empty set generates the group with one element, which is contracting. -/
example : IsLengthContracting (∅ : Set (Perm (List ℕ))) := by
  refine ⟨1 / 2, 1, by norm_num, by norm_num, one_pos, fun g hg x => ?_⟩
  rw [Subgroup.closure_empty] at hg
  rw [Subgroup.mem_bot.1 hg]
  refine ⟨1, Subgroup.one_mem _, x, ?_, fun _ => rfl⟩
  rw [wordLength_one]
  norm_num

/-- A permutation that sends a word with one letter to the empty word is not in a contracting group. -/
example : ¬ IsLengthContracting ({swap [] [0]} : Set (Perm (List ℕ))) := by
  rintro ⟨r, C, _, _, _, h⟩
  obtain ⟨_, _, y, _, h1⟩ := h (swap [] [0]) (Subgroup.subset_closure (Set.mem_singleton _)) 0
  have h2 := h1 []
  rw [swap_apply_right] at h2
  exact absurd h2 (by simp)

end ContractingGroup
