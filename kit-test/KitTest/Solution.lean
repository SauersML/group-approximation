/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Proof of the statement in `KitTest/Challenge.lean`

The shared block repeats the Challenge's definitions byte for byte: the
registry compares the two files constant by constant, and the Challenge may
import nothing but Mathlib.

If `g * g = 1` for all `g` then `g⁻¹ = g`, so `a * b = (a * b)⁻¹ = b⁻¹ * a⁻¹ = b * a`.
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

/-- Membership in the commutant, unfolded. -/
theorem mem_commutant {G : Type*} [Group G] {a b : G} :
    b ∈ commutant a ↔ b * a = a * b :=
  Iff.rfl

/-- A group in which every element is its own inverse is commutative. -/
theorem SquaresTrivial.comm {G : Type*} [Group G] (h : SquaresTrivial G) (a b : G) :
    a * b = b * a := by
  have self_inv : ∀ g : G, g⁻¹ = g := fun g => inv_eq_iff_mul_eq_one.mpr (h g)
  calc a * b = (a * b)⁻¹ := (self_inv (a * b)).symm
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [self_inv b, self_inv a]

/-- If every element of a group is its own inverse, then any two elements
`a` and `b` commute, and so `b` lies in the commutant of `a`. -/
theorem main_result {G : Type*} [Group G] (h : SquaresTrivial G) :
    ∀ a b : G, a * b = b * a ∧ b ∈ commutant a := by
  intro a b
  exact ⟨h.comm a b, mem_commutant.mpr (h.comm b a)⟩

end KitTest
