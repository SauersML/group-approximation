/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import DirectSquare.Solution
import Mathlib.Algebra.Group.PUnit
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith

/-!
# Tests of the statement

The statement uses only notions of Mathlib. The tests show what happens without the words
"nontrivial" and "finitely presented". Nothing here is part of the compared statement.
-/

set_option autoImplicit false

namespace DirectSquare

/-- A free group on finitely many letters is finitely presented. -/
example (n : ℕ) : Group.IsFinitelyPresented (FreeGroup (Fin n)) := inferInstance

/-- Without the word "nontrivial" the question would be empty: the trivial group is finitely
presented and isomorphic to its direct square. -/
example : Group.IsFinitelyPresented Unit ∧ Nonempty (Unit ≃* Unit × Unit) :=
  ⟨inferInstance, ⟨{
    toFun := fun _ ↦ (1, 1)
    invFun := fun _ ↦ 1
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl }⟩⟩

/-- A finite group with more than one element is not isomorphic to its direct square. -/
theorem not_iso_square_of_finite (G : Type) [Group G] [Finite G] [Nontrivial G] :
    ¬ Nonempty (G ≃* G × G) := by
  rintro ⟨e⟩
  have h : Nat.card G = Nat.card G * Nat.card G :=
    (Nat.card_congr e.toEquiv).trans (Nat.card_prod G G)
  have h1 : 1 < Nat.card G := Finite.one_lt_card
  nlinarith

/-- Without the words "finitely presented" the question would be easy: the group of all sequences
of signs is isomorphic to its direct square. Take the even places and the odd places. -/
example : Nontrivial (ℕ → ℤˣ) ∧ Nonempty ((ℕ → ℤˣ) ≃* (ℕ → ℤˣ) × (ℕ → ℤˣ)) := by
  refine ⟨inferInstance, ⟨{
    toFun := fun f ↦ (fun n ↦ f (2 * n), fun n ↦ f (2 * n + 1))
    invFun := fun p n ↦ if n % 2 = 0 then p.1 (n / 2) else p.2 (n / 2)
    left_inv := fun f ↦ funext fun n ↦ ?_
    right_inv := fun p ↦ Prod.ext (funext fun n ↦ ?_) (funext fun n ↦ ?_)
    map_mul' := fun _ _ ↦ rfl }⟩⟩
  · change (if n % 2 = 0 then f (2 * (n / 2)) else f (2 * (n / 2) + 1)) = f n
    split
    · exact congrArg f (by omega)
    · exact congrArg f (by omega)
  · change (if 2 * n % 2 = 0 then p.1 (2 * n / 2) else p.2 (2 * n / 2)) = p.1 n
    split
    · exact congrArg p.1 (by omega)
    · rename_i h
      exact absurd (Nat.mul_mod_right 2 n) h
  · change (if (2 * n + 1) % 2 = 0 then p.1 ((2 * n + 1) / 2) else p.2 ((2 * n + 1) / 2)) = p.2 n
    split
    · rename_i h
      exact absurd h (by omega)
    · exact congrArg p.2 (by omega)

end DirectSquare
