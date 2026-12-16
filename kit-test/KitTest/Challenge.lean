/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Packaging test: a group in which every element is its own inverse is commutative

This file tests the layout of a small stand-alone package. The statement is a
textbook exercise, not a research result, and is not meant for any registry.

## Vocabulary

`Group` and `Subgroup` are Mathlib's. `SquaresTrivial` and `commutant` are
defined below; the second one carries proofs inside a definition, which is the
case where the two copies of a definition could disagree.

## Scope, mismatches and limitations

* The group may live in any universe.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work; see `README.md` and
  `formalization.yaml` for how it was made.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `KitTest/Challenge.lean` and `KitTest/Solution.lean`)

set_option autoImplicit false

namespace KitTest

/-- Every element of the group `G` is its own inverse: `g * g = 1` for all `g`. -/
def SquaresTrivial (G : Type*) [Group G] : Prop :=
  ∀ g : G, g * g = 1

/-- The elements of `G` that commute with `a`, as a subgroup: the centralizer
of the single element `a`. -/
def commutant {G : Type*} [Group G] (a : G) : Subgroup G where
  carrier := {g | g * a = a * g}
  mul_mem' := by
    intro x y hx hy
    have hx' : x * a = a * x := hx
    have hy' : y * a = a * y := hy
    change x * y * a = a * (x * y)
    rw [mul_assoc, hy', ← mul_assoc x a y, hx', mul_assoc]
  one_mem' := by
    change (1 : G) * a = a * 1
    rw [one_mul, mul_one]
  inv_mem' := by
    intro x hx
    have hx' : x * a = a * x := hx
    change x⁻¹ * a = a * x⁻¹
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hx', mul_inv_cancel_right]

-- END SHARED BLOCK

/-- If every element of a group is its own inverse, then any two elements
`a` and `b` commute, and so `b` lies in the commutant of `a`. -/
theorem main_result {G : Type*} [Group G] (h : SquaresTrivial G) :
    ∀ a b : G, a * b = b * a ∧ b ∈ commutant a := by
  sorry

end KitTest
