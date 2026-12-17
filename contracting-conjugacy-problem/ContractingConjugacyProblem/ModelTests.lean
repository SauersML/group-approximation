/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import ContractingConjugacyProblem.Gates
import ContractingConjugacyProblem.Solution
import ContractingConjugacyProblem.Words
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Common

/-!
# Tests of the definitions

Each definition of the shared block is tried on objects where the answer is known, at least one where it holds and one
where it fails, so that a definition that is accidentally always true or always false is caught. Nothing here is part of
the compared statement.
-/

set_option autoImplicit false

open Equiv

namespace ContractingConjugacyProblem

/-- Change the first letter of a word over two letters. -/
def turnFirst : Perm (List Bool) := gate (swap true false) fun _ => false

/-- The adding machine: an automorphism of infinite order. -/
def adding : Perm (List Bool) := gate (swap true false) fun x => x

theorem turnFirst_moves : turnFirst [true] ≠ [true] := by decide

theorem turnFirst_ne_one : turnFirst ≠ 1 := fun h => turnFirst_moves (congrArg (fun g : Perm (List Bool) => g [true]) h)

/-! ### Sections -/

/-- Behind the first letter `turnFirst` does nothing. -/
example : IsSection turnFirst [true] 1 := gate_section_stop _ _ true Bool.false_ne_true

/-- Behind the letter `true` the adding machine carries: it does the same again. -/
example : IsSection adding [true] adding := gate_section_pass _ _ true rfl

/-- The section of the identity at the empty word is not `turnFirst`. -/
example : ¬IsSection (1 : Perm (List Bool)) [] turnFirst := fun h => turnFirst_moves (h [true]).symm

/-! ### Self-similar and contracting groups -/

theorem isSelfSimilar_bot : IsSelfSimilar (⊥ : Subgroup (Perm (List Bool))) := fun g hg => by
  obtain rfl : g = 1 := Subgroup.mem_bot.1 hg
  exact ⟨fun _ => rfl, fun _ => ⟨1, Subgroup.one_mem _, fun _ => rfl⟩⟩

/-- The group of all permutations of the words is not self-similar: some of them do not keep the length. -/
theorem not_isSelfSimilar_top : ¬IsSelfSimilar (⊤ : Subgroup (Perm (List Bool))) := fun h => by
  have h1 := (h (swap [] [true]) (Subgroup.mem_top _)).1 []
  rw [swap_apply_left] at h1
  exact absurd h1 (by decide)

/-- The trivial group is contracting. -/
example : IsContracting (⊥ : Subgroup (Perm (List Bool))) :=
  ⟨isSelfSimilar_bot, {1}, Set.finite_singleton 1, fun g hg => by
    rw [Set.mem_singleton_iff.1 hg]
    exact Subgroup.one_mem _, fun g hg => ⟨0, fun _ _ => ⟨1, Set.mem_singleton 1, by
      obtain rfl : g = 1 := Subgroup.mem_bot.1 hg
      exact fun _ => rfl⟩⟩⟩

example : ¬IsContracting (⊤ : Subgroup (Perm (List Bool))) := fun h => not_isSelfSimilar_top h.1

/-! ### Words -/

/-- A generator times its inverse. -/
example : wordValue (fun _ : Fin 1 => turnFirst) [(0, true), (0, false)] = 1 := by
  show ([turnFirst, turnFirst⁻¹] : List (Perm (List Bool))).prod = 1
  rw [List.prod_cons, List.prod_singleton, mul_inv_cancel]

example : wordValue (fun _ : Fin 1 => turnFirst) [(0, true)] ≠ 1 := by
  show ([turnFirst] : List (Perm (List Bool))).prod ≠ 1
  rw [List.prod_singleton]
  exact turnFirst_ne_one

/-- Every element is conjugate to itself. -/
example (w : List (Fin 1 × Bool)) : ConjugateWords (fun _ : Fin 1 => turnFirst) (w, w) :=
  ⟨1, Subgroup.one_mem _, by rw [one_mul, inv_one, mul_one]⟩

/-- An element other than `1` is not conjugate to `1`. -/
example : ¬ConjugateWords (fun _ : Fin 1 => turnFirst) ([(0, true)], []) := by
  rintro ⟨h, _, h1⟩
  have h2 : h * turnFirst * h⁻¹ = 1 := by
    have h3 : wordValue (fun _ : Fin 1 => turnFirst) [(0, true)] = turnFirst := (wordValue_single _ _).trans rfl
    have h4 : wordValue (fun _ : Fin 1 => turnFirst) [] = 1 := rfl
    rw [← h3, ← h4]
    exact h1
  refine turnFirst_ne_one ?_
  have h5 : h * turnFirst = h := by rw [mul_inv_eq_one] at h2; exact h2
  exact mul_left_cancel (h5.trans (mul_one h).symm)

end ContractingConjugacyProblem
