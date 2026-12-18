/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.CappedGroups
public import ColdIsingPlusStart.Ising.FlatInterface
public import ColdIsingPlusStart.Ising.GroupHeights

/-!
# A flat interface relaxes: the number of groups

An interface over a base in a box of side `L` has at most `(L + 2) ^ k` groups of walls
(`Ising/GroupHeights`).  Here this is said for the interfaces of `Ising/Frame`.  So one hypothesis of
`Ising/FlatInterface` can be left out.

* `card_groupsOf_le`: the number of groups.
* `surfaceRelaxes_of_paths`, `flatInterface_of_paths`: the theorems of `Ising/FlatInterface` without
  this hypothesis.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Flat

open Contours Bubbles Frame

variable {k : ℕ}

/-- **The number of groups of an interface** in the long cylinder over a base in the box of side
`L`. -/
theorem card_groupsOf_le (hk : 2 ≤ k) {L H M : ℕ} {Q : Finset (Site k)} (hQ : Sizes k L H M Q)
    {U : Finset (Site (k + 1))} (hU : U ∈ capped M (cylinder Q H H)) :
    (groupsOf U).card ≤ (L + 2) ^ k := by
  have hF := capped_subset M (cylinder Q H H) hU
  obtain ⟨h₁, h₂, -⟩ := walls_of_interface hk hF
  have h₃ : ∀ x : Walls.Cell k, x ∉ Q → Groups.conf (wallsOf U) x = Walls.flat 0 := by
    intro x hx
    rw [h₂]
    funext z
    refine columns_iff.2 fun h ↦ hx ?_
    have h' := (mem_cylinder.1 ((mem_flatInterfaces.1 hF).1 h)).2
    have e : (Fin.tail (Fin.cons z x : Site (k + 1)) : Site k) = x :=
      Fin.tail_cons (α := fun _ ↦ ℤ) z x
    rw [e] at h'
    exact h'
  have h₄ := Groups.flat_outside_of_escapes hk h₁ hQ.outside h₃
  have e : groupsOf U = Groups.groupsIn (wallsOf U) :=
    Finset.ext fun G ↦ mem_groupsOf.trans Groups.mem_groupsIn.symm
  rw [e]
  exact Groups.card_groupsIn_le hk h₁ (fun x hx ↦ mem_cube.1 (hQ.base hx)) h₄

/-- **The conditional mean, given the interface, relaxes**, if there are typical interfaces with
paths that remove a group. -/
theorem surfaceRelaxes_of_paths (h₂ : MassForm 2) (h₃ : Heights 2) (h₄ : Removal 2)
    (h₅ : TrueLaw 2) (h₆ : GroupsRelax 2) (h₇ : TypicalPaths 2) : SurfaceRelaxes 2 :=
  surfaceRelaxes_of_pieces h₂ h₃ h₄ h₅ h₆ h₇ fun _ _ _ _ hQ _ hU ↦ card_groupsOf_le le_rfl hQ hU

/-- **A flat interface relaxes**, if there are typical interfaces with paths that remove a group. -/
theorem flatInterface_of_paths (h₁ : SpinsAgree 3) (h₂ : MassForm 2) (h₃ : Heights 2)
    (h₄ : Removal 2) (h₅ : TrueLaw 2) (h₆ : GroupsRelax 2) (h₇ : TypicalPaths 2) :
    FlatInterface 3 :=
  flatInterface_of_pieces h₁ h₂ h₃ h₄ h₅ (surfaceRelaxes_of_paths h₂ h₃ h₄ h₅ h₆ h₇)

end ColdIsing.Flat
