/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeftOrderableLaw.Solution
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Data.Int.Order.Units
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests of the definitions

Each definition is tried on a group where it holds and on one where it fails.  Nothing here is part
of the compared statement.
-/

set_option autoImplicit false

namespace LeftOrderableLaw

/-- The integers are left-orderable. -/
theorem leftOrderable_int : LeftOrderable (Multiplicative ℤ) :=
  ⟨Multiplicative.linearOrder, fun _ _ _ h ↦ mul_le_mul' le_rfl h⟩

/-- The group with two elements is not left-orderable. -/
theorem not_leftOrderable_units : ¬ LeftOrderable ℤˣ := by
  rintro ⟨o, h⟩
  have h1 : (-1 : ℤˣ) * -1 = 1 := Int.units_mul_self (-1)
  have h2 : (-1 : ℤˣ) ≠ 1 := by decide
  rcases o.le_total 1 (-1) with h3 | h3
  · have h4 := h (-1) 1 (-1) h3
    rw [h1, mul_one] at h4
    exact h2 (o.le_antisymm _ _ h4 h3)
  · have h4 := h (-1) (-1) 1 h3
    rw [h1, mul_one] at h4
    exact h2 (o.le_antisymm _ _ h3 h4)

/-- The integers are right-orderable. -/
theorem rightOrderable_int : RightOrderable (Multiplicative ℤ) :=
  ⟨Multiplicative.linearOrder, fun _ _ _ h ↦ mul_le_mul' h le_rfl⟩

/-- The group with two elements is not right-orderable. -/
example : ¬ RightOrderable ℤˣ := fun h ↦ not_leftOrderable_units h.leftOrderable

/-- Every commutative group is `1`-Engel. -/
theorem isEngel_of_comm (G : Type*) [CommGroup G] : IsEngel 1 G := by
  intro x y
  change x⁻¹ * y⁻¹ * x * y = 1
  rw [mul_right_comm x⁻¹ y⁻¹ x, inv_mul_cancel, one_mul, inv_mul_cancel]

/-- The group of permutations of three points is not `2`-Engel. -/
example : ¬ IsEngel 2 (Equiv.Perm (Fin 3)) := by
  intro h
  have h1 : (fun z : Equiv.Perm (Fin 3) ↦ z⁻¹ * (Equiv.swap 1 2)⁻¹ * z * Equiv.swap 1 2)
      ((fun z : Equiv.Perm (Fin 3) ↦ z⁻¹ * (Equiv.swap 1 2)⁻¹ * z * Equiv.swap 1 2)
        (Equiv.swap 0 1)) = 1 := h _ _
  exact absurd h1 (by decide)

/-- Every commutative group satisfies a law: the commutator of two letters. -/
theorem satisfiesLaw_of_comm (G : Type*) [CommGroup G] : SatisfiesLaw G := by
  refine ⟨2, FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹, fun h ↦ ?_,
    fun f ↦ ?_⟩
  · have h1 := congrArg
      (FreeGroup.lift ![Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2]) h
    simp only [map_mul, map_inv, map_one, FreeGroup.lift_apply_of] at h1
    exact absurd h1 (by decide)
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [mul_comm (f 0) (f 1), mul_inv_cancel_right, mul_inv_cancel]

/-- The free group of rank two satisfies no law. -/
example : ¬ SatisfiesLaw (FreeGroup (Fin 2)) := by
  rintro ⟨n, w, hw, h⟩
  obtain ⟨j, hj⟩ := exists_free_embedding n
  have h1 : FreeGroup.lift (fun i ↦ j (FreeGroup.of i)) = j :=
    FreeGroup.ext_hom _ _ fun i ↦ FreeGroup.lift_apply_of
  have h2 := h fun i ↦ j (FreeGroup.of i)
  rw [h1] at h2
  exact hw (hj (h2.trans (map_one j).symm))

/-- The theorem applies to the integers. -/
example : LocallyIndicable (Multiplicative ℤ) :=
  main_result leftOrderable_int (satisfiesLaw_of_comm _)

/-- So does the theorem on Engel groups. -/
example : LocallyIndicable (Multiplicative ℤ) :=
  engel_result rightOrderable_int 1 (isEngel_of_comm _)

/-- The group with two elements is not locally indicable. -/
example : ¬ LocallyIndicable ℤˣ := by
  intro h
  have h1 : (⊤ : Subgroup ℤˣ) ≠ ⊥ := by
    intro h2
    have h3 : (-1 : ℤˣ) ∈ (⊥ : Subgroup ℤˣ) := h2 ▸ Subgroup.mem_top (-1)
    exact absurd (Subgroup.mem_bot.mp h3) (by decide)
  obtain ⟨φ, hφ⟩ := h ⊤ ((Subgroup.fg_iff _).mpr ⟨Set.univ, by simp, Set.toFinite _⟩) h1
  obtain ⟨x, hx⟩ := hφ (Multiplicative.ofAdd 1)
  have h2 : x * x = 1 := Subtype.ext (Int.units_mul_self x)
  have h3 := congrArg φ h2
  rw [map_mul, map_one, hx, ← ofAdd_add] at h3
  exact absurd (ofAdd_eq_one.mp h3) (by decide)

/-- The trivial subgroup never maps onto the integers, and so the definition has to leave it out. -/
example (G : Type*) [Group G] :
    ¬ ∃ φ : (⊥ : Subgroup G) →* Multiplicative ℤ, Function.Surjective φ := by
  rintro ⟨φ, hφ⟩
  obtain ⟨x, hx⟩ := hφ (Multiplicative.ofAdd 1)
  have h : x = 1 := Subtype.ext (Subgroup.mem_bot.mp x.2)
  rw [h, map_one] at hx
  exact one_ne_zero (ofAdd_eq_one.mp hx.symm)

end LeftOrderableLaw
