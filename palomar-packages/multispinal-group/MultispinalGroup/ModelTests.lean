/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import MultispinalGroup.Solution
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.GroupWithZero.Units.Fintype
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
* Multispinal: the smallest spinal group fulfils the conditions; data with automorphisms only, or with homomorphisms
  only, do not. Spinal: true for the first, false if two letters have an automorphism.
* The work of `A` and `B`: computed on one word each.
-/

set_option autoImplicit false

open Equiv

namespace MultispinalGroup.ModelTests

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
example : ∃ (A B : Type) (_ : Group A) (_ : Group B) (Φ : A → MulAut B ⊕ (B →* A)),
    ¬ IsAmenable (multispinalGroup Φ) := by
  obtain ⟨A, B, i, j, _, _, Φ, _, _, _, _, _, _, h⟩ := exists_multispinal_not_isAmenable
  exact ⟨A, B, i, j, Φ, h⟩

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

/-! ### Multispinal groups

The smallest example: `A` and `B` are the group with two elements `1` and `-1`. At the letter `1` the data have the
identity automorphism of `B`, and at the letter `-1` the identity homomorphism from `B` to `A`. -/

/-- Data of a spinal group. -/
def small (x : ℤˣ) : MulAut ℤˣ ⊕ (ℤˣ →* ℤˣ) := if x = 1 then Sum.inl 1 else Sum.inr (MonoidHom.id ℤˣ)

theorem neg_ne_one : (-1 : ℤˣ) ≠ 1 := fun h => absurd (congrArg Units.val h) (by norm_num)

theorem small_one : small 1 = Sum.inl 1 := ite_eq_left rfl

theorem small_neg : small (-1) = Sum.inr (MonoidHom.id ℤˣ) := ite_eq_right neg_ne_one

theorem two_le_units : 2 ≤ Nat.card ℤˣ := by
  have : Nontrivial ℤˣ := ⟨⟨-1, 1, neg_ne_one⟩⟩
  exact Finite.one_lt_card

theorem autLetters_small : autLetters small = {1} := by
  refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨α, hα⟩ := hx
    by_contra h
    have h1 : small x = Sum.inr (MonoidHom.id ℤˣ) := ite_eq_right h
    exact Sum.inl_ne_inr (hα.symm.trans h1)
  · rw [Set.mem_singleton_iff.1 hx]
    exact ⟨1, small_one⟩

/-- The conditions hold, and the group is spinal. -/
example : IsMultispinal small ∧ IsSpinal small := by
  refine ⟨⟨two_le_units, ⟨1, 1, small_one⟩, fun b c h => ?_⟩, ?_⟩
  · exact ⟨-1, MonoidHom.id ℤˣ, 1, small_neg, Subgroup.one_mem _, h⟩
  · show (autLetters small).ncard = 1
    rw [autLetters_small]
    exact Set.ncard_singleton 1

/-- Only one automorphism occurs. -/
example : ¬ (autValues small).Nontrivial := by
  rintro ⟨α, ⟨x, hx⟩, β, ⟨y, hy⟩, h⟩
  have h1 : ∀ {z : ℤˣ} {γ : MulAut ℤˣ}, small z = Sum.inl γ → γ = 1 := by
    intro z γ hz
    have h2 : z ∈ autLetters small := ⟨γ, hz⟩
    rw [autLetters_small] at h2
    rw [Set.mem_singleton_iff.1 h2] at hz
    exact (Sum.inl.inj (small_one.symm.trans hz)).symm
  exact h ((h1 hx).trans (h1 hy).symm)

/-- If every letter has an automorphism, condition (2) fails, because there is no homomorphism. -/
example : ¬ IsMultispinal (fun _ : ℤˣ => (Sum.inl 1 : MulAut ℤˣ ⊕ (ℤˣ →* ℤˣ))) := by
  intro h
  obtain ⟨_, _, _, h1, _⟩ := h.separates (-1) 1 neg_ne_one
  exact Sum.inl_ne_inr h1

/-- If every letter has a homomorphism, condition (1) fails. -/
example : ¬ IsMultispinal (fun _ : ℤˣ => (Sum.inr 1 : MulAut ℤˣ ⊕ (ℤˣ →* ℤˣ))) := by
  intro h
  obtain ⟨_, _, h1⟩ := h.nonempty
  exact Sum.inr_ne_inl h1

/-- If both letters have an automorphism, the data are not spinal. -/
example : ¬ IsSpinal (fun _ : ℤˣ => (Sum.inl 1 : MulAut ℤˣ ⊕ (ℤˣ →* ℤˣ))) := by
  intro h
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.1 h
  have h1 : ∀ y : ℤˣ, y = x := fun y => by
    have h2 : y ∈ autLetters (fun _ : ℤˣ => (Sum.inl 1 : MulAut ℤˣ ⊕ (ℤˣ →* ℤˣ))) := ⟨1, rfl⟩
    rw [hx] at h2
    exact Set.mem_singleton_iff.1 h2
  exact neg_ne_one ((h1 (-1)).trans (h1 1).symm)

/-- An element of `A` changes the first letter only. -/
example : workA (-1 : ℤˣ) [1, 1, -1] = [-1, 1, -1] := by
  show [(-1 : ℤˣ) * 1, 1, -1] = [-1, 1, -1]
  rw [mul_one]

/-- An element of `B` keeps the letters up to the first `-1`, and that one too. It changes the next letter. -/
example : workB small (-1) [1, -1, 1, 1] = [1, -1, -1, 1] := by
  have h1 : workB small (-1) [1, -1, 1, 1] = 1 :: workB small (-1) [-1, 1, 1] := by
    simp only [workB, small_one, MulAut.one_apply]
  have h2 : workB small (-1) [-1, 1, 1] = -1 :: workA (-1 : ℤˣ) [1, 1] := by
    simp only [workB, small_neg, MonoidHom.id_apply]
  rw [h1, h2]
  show [1, -1, (-1 : ℤˣ) * 1, 1] = [1, -1, -1, 1]
  rw [mul_one]

end MultispinalGroup.ModelTests
