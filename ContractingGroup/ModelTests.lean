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

* Amenable: the group with one element is; the group of the main theorem is not.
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

namespace ContractingGroup.ModelTests

/-! ### Amenable groups -/

/-- The group with one element is amenable. -/
example : IsAmenable PUnit.{1} := by
  classical
  refine ⟨⟨fun A => if PUnit.unit ∈ A then 1 else 0, fun A => ?_, ?_, fun A B h => ?_, fun g A => ?_⟩⟩
  · show (0 : ℝ) ≤ if PUnit.unit ∈ A then 1 else 0
    split_ifs <;> norm_num
  · exact ite_eq_left (Set.mem_univ _)
  · by_cases hA : PUnit.unit ∈ A
    · have hB : PUnit.unit ∉ B := Set.disjoint_left.1 h hA
      simp [Set.mem_union, hA, hB]
    · by_cases hB : PUnit.unit ∈ B <;> simp [Set.mem_union, hA, hB]
  · have h1 : (fun x => g * x) '' A = A := by
      refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ⟨x, hx, rfl⟩⟩
      obtain ⟨y, hy, _⟩ := hx
      exact hy
    show (if PUnit.unit ∈ (fun x => g * x) '' A then (1 : ℝ) else 0) = if PUnit.unit ∈ A then 1 else 0
    rw [h1]

/-- The group of the main theorem is not amenable. -/
example : ∃ (X : Type) (S : Set (Perm (List X))), ¬ IsAmenable (Subgroup.closure S) :=
  let ⟨X, _, S, _, _, _, h⟩ := exists_contracting_not_isAmenable
  ⟨X, S, h⟩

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

end ContractingGroup.ModelTests
