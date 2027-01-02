/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Cost
public import ColdIsingBox.Stepped.Field
public import ColdIsingBox.Stepped.Energy
public import ColdIsingBox.Stepped.Slab

/-!
# The costs of two classes differ by the excesses of their fields
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site cost)
open ColdIsing.Columns (ground)
open ColdIsing.Frame (cylinder)

variable {g : Cell 2 → ℤ} {Q : Finset (Site 2)} {H M : ℕ} {s : ℤ} {σ τ : ℤ → ℤ}
  {a a' : Cell 2 → Col} {V V' : Finset (Site 3)}

/-- The interface of a class without standard groups has the field as its columns. -/
theorem cols_of_bare (hg : Tame g) (ha : IsConfig g a) (fw : FewWalls a)
    (hV : V ∈ stepClass g Q H M (rest a) (family a)) (e : stdGroups g V = ∅) : cols g V = a := by
  obtain ⟨-, base, walls', -⟩ := mem_stepClass.1 hV
  rw [e, biUnion_empty, sdiff_empty] at walls'
  rw [← cols_eq_compose le_rfl hg V, base, walls']
  exact compose_family (facts_of_two_le le_rfl) ha fw

/-- **The costs of two classes.** -/
theorem cost_sub_eq (hg : Tame g) (ha : IsConfig g a) (fw : FewWalls a) (ha' : IsConfig g a')
    (fw' : FewWalls a') (near : NearPath s σ a) (near' : NearPath s τ a')
    (hV : V ∈ stepClass g Q H M (rest a) (family a)) (e : stdGroups g V = ∅)
    (hV' : V' ∈ stepClass g Q H M (rest a') (family a')) (e' : stdGroups g V' = ∅) {A B : ℤ}
    (agree : ∀ x, tm s x < A ∨ B < tm s x → a x = a' x) :
    (cost (ground g) (cylinder Q H H) V : ℤ) - cost (ground g) (cylinder Q H H) V' =
      ∑ t ∈ Icc (A - 1) B, (texc s a t - texc s a' t) := by
  have sub : ∀ W : Finset (Site 3), W ∈ stepInterfaces g (cylinder Q H H) →
      W ⊆ cylinder Q H H := by
    intro W hW
    unfold stepInterfaces at hW
    exact mem_powerset.1 (mem_filter.1 hW).1
  have hU := sub V (mem_stepClass.1 hV).1
  have hU' := sub V' (mem_stepClass.1 hV').1
  obtain ⟨T, hT⟩ : ∃ T : Finset (Piece 2), T =
      (Contours.touching (cylinder Q H H)).image (fun b ↦ (Columns.plaq b).under) ∪
        (Icc (A - 1) B).biUnion (fun t ↦ (finite_tpieces near t).toFinset) ∪
        (Icc (A - 1) B).biUnion (fun t ↦ (finite_tpieces near' t).toFinset) := ⟨_, rfl⟩
  have hbd : ∀ b ∈ Contours.touching (cylinder Q H H), (Columns.plaq b).under ∈ T := by
    intro b hb
    rw [hT]
    exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hb))
  have Ta : ∀ p ∈ bad a, A - 1 ≤ ptime s p → ptime s p ≤ B → p ∈ T := by
    intro p hp lo hi
    rw [hT]
    refine mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨_, Finset.mem_Icc.2 ⟨lo, hi⟩, ?_⟩))
    exact (mem_toFinset_tpieces near _ p).2 ⟨hp, rfl⟩
  have Tb : ∀ p ∈ bad a', A - 1 ≤ ptime s p → ptime s p ≤ B → p ∈ T := by
    intro p hp lo hi
    rw [hT]
    refine mem_union_right _ (mem_biUnion.2 ⟨_, Finset.mem_Icc.2 ⟨lo, hi⟩, ?_⟩)
    exact (mem_toFinset_tpieces near' _ p).2 ⟨hp, rfl⟩
  have one := ncard_eq_cost (g := g) hU hbd
  have two := ncard_eq_cost (g := g) hU' hbd
  rw [cols_of_bare hg ha fw hV e, ncard_eq_sum_over ha.column] at one
  rw [cols_of_bare hg ha' fw' hV' e', ncard_eq_sum_over ha'.column] at two
  rw [← sum_plates_sub near near' agree T Ta Tb, ← Nat.cast_sum, ← Nat.cast_sum, one, two]
  push_cast
  ring

end ColdIsing.Stepped
