/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Tactic

/-!
# Words and their values

A word is a list of letters with signs, as in `FreeGroup.mk`.  `bar` is the inverse letter, and `val x w` is the
value of the word `w` in a group, if the letter `v` stands for `x v`.
-/

@[expose] public section

set_option autoImplicit false

namespace FreeActionsGeometricDimension.FixedPrice

section Letters

variable {A : Type*}

/-- The inverse letter. -/
def bar (x : A × Bool) : A × Bool := (x.1, !x.2)

theorem bar_bar (x : A × Bool) : bar (bar x) = x := by
  simp [bar]

theorem bar_ne (x : A × Bool) : bar x ≠ x := by
  intro h
  have h1 : (!x.2) = x.2 := congrArg Prod.snd h
  cases h2 : x.2 <;> rw [h2] at h1 <;> exact absurd h1 (by decide)

/-- Two letters with the same name are equal or inverse to each other. -/
theorem eq_or_eq_bar {x y : A × Bool} (h : x.1 = y.1) : x = y ∨ x = bar y := by
  obtain ⟨a, s⟩ := x
  obtain ⟨b, t⟩ := y
  have h1 : a = b := h
  rw [h1]
  cases s <;> cases t
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

end Letters

section Values

variable {V G : Type*} [Group G] (x : V → G)

/-- The value of a letter. -/
def stp (l : V × Bool) : G := cond l.2 (x l.1) (x l.1)⁻¹

/-- The value of a word. -/
def val (w : List (V × Bool)) : G := (w.map (stp x)).prod

theorem val_nil : val x [] = 1 := List.prod_nil

theorem val_cons (l : V × Bool) (w : List (V × Bool)) : val x (l :: w) = stp x l * val x w :=
  List.prod_cons

theorem val_append (u w : List (V × Bool)) : val x (u ++ w) = val x u * val x w := by
  rw [val, List.map_append, List.prod_append]
  rfl

theorem stp_bar (l : V × Bool) : stp x (bar l) = (stp x l)⁻¹ := by
  obtain ⟨v, b⟩ := l
  cases b
  · exact (inv_inv (x v)).symm
  · rfl

theorem lift_mk_eq_val (w : List (V × Bool)) : FreeGroup.lift x (FreeGroup.mk w) = val x w := rfl

end Values

end FreeActionsGeometricDimension.FixedPrice
