import Mathlib
import GroupApproximation.Ising.Columns
import GroupApproximation.Ising.Frame.Surface

/-!
# An interface is determined by its groups of walls

In `Ising/Frame/Surface` an interface is a finite set `U` of sites, and its groups are defined by
the columns of `U`.  This file translates the theorems on walls and groups into this language.

* `mem_flatInterfaces`: the interfaces in `Λ` are the sets `U ⊆ Λ` with connected plaquettes.
* `walls_of_interface`: the walls of an interface are standard walls and connected interfaces, and
  together they give back its columns.
* `changed_conf`, `eq_of_groupsOf_eq`: an interface is determined by its walls, and by its groups.
* `eq_remove_union`: removing two groups, one after the other or both at once.
-/

set_option autoImplicit false

namespace ColdIsing.Frame

open Contours (Site bd spins NoBubble)

variable {k : ℕ}

/-! ## 1. Columns -/

theorem ground_eq (k : ℕ) : ground k = Columns.ground (0 : Walls.Cell k → ℤ) := by
  funext x
  change (if x 0 < 0 then (1 : ZMod 2) else 0) = ((if x 0 < 0 then (1 : ℤ) else 0 : ℤ) : ZMod 2)
  by_cases h : x 0 < 0
  · rw [if_pos h, if_pos h, Int.cast_one]
  · rw [if_neg h, if_neg h, Int.cast_zero]

theorem columns_eq (U : Finset (Site (k + 1))) :
    columns U = Columns.columns (spins (Columns.ground (0 : Walls.Cell k → ℤ)) U) := by
  rw [← ground_eq]
  rfl

theorem isConfig_columns (U : Finset (Site (k + 1))) : Walls.IsConfig 0 (columns U) := by
  rw [columns_eq]
  exact Columns.isConfig_columns 0 U

/-- The columns of `U` differ from the ground state exactly at the sites of `U`. -/
theorem columns_iff {U : Finset (Site (k + 1))} {x : Walls.Cell k} {z : ℤ} :
    columns U x z = Walls.flat 0 z ↔ (Fin.cons z x : Site (k + 1)) ∉ U := by
  rw [columns_eq]
  exact Columns.columns_spins_iff (g := 0)

theorem changed_columns (U : Finset (Site (k + 1))) : changed (columns U) = U := by
  have h : {x : Site (k + 1) | columns U (Fin.tail x) (x 0) ≠ Walls.flat 0 (x 0)} = ↑U := by
    ext x
    have h₁ := columns_iff (U := U) (x := Fin.tail x) (z := x 0)
    have e : (Fin.cons (x 0) (Fin.tail x) : Site (k + 1)) = x := Fin.cons_self_tail x
    have h₂ : columns U (Fin.tail x) (x 0) = Walls.flat 0 (x 0) ↔ x ∉ U :=
      h₁.trans (iff_of_eq (congrArg (fun y ↦ y ∉ U) e))
    exact (not_congr h₂).trans not_not
  have hfin : {x : Site (k + 1) | columns U (Fin.tail x) (x 0) ≠ Walls.flat 0 (x 0)}.Finite := by
    rw [h]
    exact U.finite_toSet
  unfold changed
  rw [dif_pos hfin]
  ext x
  exact hfin.mem_toFinset.trans ((Set.ext_iff.1 h x).trans Finset.mem_coe)

/-! ## 2. Interfaces and walls -/

/-- The interfaces in `Λ` are the subsets of `Λ` with connected plaquettes. -/
theorem mem_flatInterfaces (hk : 2 ≤ k) {Λ U : Finset (Site (k + 1))} :
    U ∈ flatInterfaces Λ ↔ U ⊆ Λ ∧ Walls.IsInterface (columns U) := by
  have h : Walls.IsInterface (columns U) ↔ NoBubble (bd (spins (ground k) U)) := by
    rw [columns_eq, ground_eq]
    exact Columns.isInterface_columns_iff hk 0 U
  rw [h]
  unfold flatInterfaces
  rw [Finset.mem_filter, Finset.mem_powerset]

/-- The walls of an interface have no common vertices, they give back the columns of the interface,
and each of them is an interface. -/
theorem walls_of_interface (hk : 2 ≤ k) {Λ U : Finset (Site (k + 1))}
    (hU : U ∈ flatInterfaces Λ) :
    Groups.Separate (wallsOf U) ∧ Groups.conf (wallsOf U) = columns U ∧
      ∀ b ∈ wallsOf U, Walls.IsStandard b ∧ Walls.IsInterface b := by
  have hi := ((mem_flatInterfaces hk).1 hU).2
  have h := Groups.groups_of_interface hk (isConfig_columns U) hi
  exact ⟨h.1, h.2.1, (Walls.interface_family hk (isConfig_columns U) hi).1⟩

/-- **An interface is determined by its walls.** -/
theorem changed_conf (hk : 2 ≤ k) {Λ U : Finset (Site (k + 1))} (hU : U ∈ flatInterfaces Λ) :
    changed (Groups.conf (wallsOf U)) = U := by
  rw [(walls_of_interface hk hU).2.1]
  exact changed_columns U

/-! ## 3. Groups -/

theorem mem_groupsOf {U : Finset (Site (k + 1))} {G : Finset (Walls.Cell k → Walls.Col)} :
    G ∈ groupsOf U ↔ Groups.IsGroup Groups.plaqs (Groups.root k) (wallsOf U) G := by
  unfold groupsOf
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.subset, h⟩⟩

/-- Each wall lies in a group. -/
theorem mem_wallsOf {U : Finset (Site (k + 1))} {b : Walls.Cell k → Walls.Col} :
    b ∈ wallsOf U ↔ ∃ G ∈ groupsOf U, b ∈ G := by
  constructor
  · intro h
    obtain ⟨G, hG, hb⟩ := Groups.exists_group (n := Groups.plaqs) (r := Groups.root k) h
    exact ⟨G, mem_groupsOf.2 hG, hb⟩
  · rintro ⟨G, hG, hb⟩
    exact (mem_groupsOf.1 hG).subset hb

/-- Two groups with a common wall are equal. -/
theorem group_eq_of_mem {U : Finset (Site (k + 1))} {G G' : Finset (Walls.Cell k → Walls.Col)}
    (hG : G ∈ groupsOf U) (hG' : G' ∈ groupsOf U) {b : Walls.Cell k → Walls.Col} (hb : b ∈ G)
    (hb' : b ∈ G') : G = G' :=
  (mem_groupsOf.1 hG).eq_of_mem (mem_groupsOf.1 hG') hb hb'

theorem wallsOf_eq_of_groupsOf_eq {U V : Finset (Site (k + 1))} (h : groupsOf U = groupsOf V) :
    wallsOf U = wallsOf V := by
  ext b
  rw [mem_wallsOf, mem_wallsOf, h]

/-- **An interface is determined by its groups.** -/
theorem eq_of_groupsOf_eq (hk : 2 ≤ k) {Λ U V : Finset (Site (k + 1))}
    (hU : U ∈ flatInterfaces Λ) (hV : V ∈ flatInterfaces Λ) (h : groupsOf U = groupsOf V) :
    U = V := by
  rw [← changed_conf hk hU, ← changed_conf hk hV, wallsOf_eq_of_groupsOf_eq h]

/-- An interface with the walls of `U` that are not in `A` is `U` without `A`. -/
theorem eq_remove (hk : 2 ≤ k) {Λ U V : Finset (Site (k + 1))}
    {A : Finset (Walls.Cell k → Walls.Col)} (hV : V ∈ flatInterfaces Λ)
    (h : ∀ b, b ∈ wallsOf V ↔ b ∈ wallsOf U ∧ b ∉ A) : V = remove U A := by
  have e : ∀ F : Finset (Walls.Cell k → Walls.Col), wallsOf V = F →
      V = changed (Groups.conf F) := by
    intro F hF
    rw [← hF]
    exact (changed_conf hk hV).symm
  exact e _ (Finset.ext fun b ↦ (h b).trans Finset.mem_sdiff.symm)

open scoped Classical in
/-- An interface with all groups of `U` except `G` and `G'` is `U` without the walls of both. -/
theorem eq_remove_union (hk : 2 ≤ k) {Λ U V : Finset (Site (k + 1))}
    {G G' : Finset (Walls.Cell k → Walls.Col)} (hV : V ∈ flatInterfaces Λ)
    (hG : G ∈ groupsOf U) (hG' : G' ∈ groupsOf U)
    (h : ∀ A, A ∈ groupsOf V ↔ A ∈ groupsOf U ∧ A ≠ G ∧ A ≠ G') : V = remove U (G ∪ G') := by
  refine eq_remove hk hV fun b ↦ ?_
  rw [mem_wallsOf, mem_wallsOf]
  constructor
  · rintro ⟨A, hA, hb⟩
    obtain ⟨hA', h₁, h₂⟩ := (h A).1 hA
    refine ⟨⟨A, hA', hb⟩, fun hb' ↦ ?_⟩
    rcases Finset.mem_union.1 hb' with hb' | hb'
    · exact h₁ (group_eq_of_mem hA' hG hb hb')
    · exact h₂ (group_eq_of_mem hA' hG' hb hb')
  · rintro ⟨⟨A, hA, hb⟩, hb'⟩
    refine ⟨A, (h A).2 ⟨hA, fun e ↦ hb' ?_, fun e ↦ hb' ?_⟩, hb⟩
    · exact Finset.mem_union_left _ (by rw [← e]; exact hb)
    · exact Finset.mem_union_right _ (by rw [← e]; exact hb)

end ColdIsing.Frame
