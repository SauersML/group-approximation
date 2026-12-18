/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Columns
public import ColdIsingPlusStart.Ising.Frame.Surface

/-!
# An interface is determined by its groups of walls

In `Ising/Frame/Surface` an interface is a finite set `U` of sites, and its groups are defined by
the columns of `U`.  This file translates the theorems on walls and groups into this language.

* `mem_flatInterfaces`: the interfaces in `Λ` are the sets `U ⊆ Λ` with connected plaquettes.
* `walls_of_interface`: the walls of an interface are standard walls and connected interfaces, and
  together they give back its columns.
* `changed_conf`, `eq_of_groupsOf_eq`: an interface is determined by its walls, and by its groups.
* `wallsOf_remove`, `groupsOf_remove`: removing walls leaves an interface with the other walls, and
  removing a group leaves the other groups as they are.
* `remove_remove`: removing walls in two steps or at once.
* `eq_of_remove_eq`: an interface is determined by one of its groups and what is left without it.

No bound on the size of the groups is needed here.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Frame

open Contours (Site bd spins NoBubble)

variable {k : ℕ}

/-! ## 1. Columns -/

theorem ground_eq (k : ℕ) : ground k = Columns.ground (0 : Walls.Cell k → ℤ) := by
  funext x
  change (if x 0 < 0 then (1 : ZMod 2) else 0) = ((if x 0 < 0 then (1 : ℤ) else 0 : ℤ) : ZMod 2)
  by_cases h : x 0 < 0
  · rw [ite_eq_left h, ite_eq_left h, Int.cast_one]
  · rw [ite_eq_right h, ite_eq_right h, Int.cast_zero]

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
  rw [dite_eq_left hfin]
  ext x
  exact hfin.mem_toFinset.trans ((Set.ext_iff.1 h x).trans Finset.mem_coe)

/-! ## 2. Interfaces and walls -/

open scoped Classical in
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

open scoped Classical in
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

/-- The excess of a group is positive. -/
theorem one_le_groupExcess (hk : 2 ≤ k) {Λ U : Finset (Site (k + 1))}
    {G : Finset (Walls.Cell k → Walls.Col)} (hU : U ∈ flatInterfaces Λ) (hG : G ∈ groupsOf U) :
    1 ≤ groupExcess G := by
  obtain ⟨c₀, hd⟩ := Groups.exists_countData hk
  have hsub := (mem_groupsOf.1 hG).subset
  have hw := (walls_of_interface hk hU).2.2
  obtain ⟨b, hb⟩ := (mem_groupsOf.1 hG).nonempty
  have h₁ : 1 ≤ ∑ c ∈ G, Walls.size c := (hd.one_le_size b (hw b (hsub hb))).trans
    (Finset.single_le_sum (f := Walls.size) (fun _ _ ↦ Nat.zero_le _) hb)
  have h₂ : 2 * ((∑ c ∈ G, Walls.size c : ℕ) : ℤ) ≤ 3 * groupExcess G :=
    Groups.two_mul_sum_size_le fun c hc ↦ (hw c (hsub hc)).1.config
  omega

/-! ## 4. Removing walls -/

section Remove

variable {Λ Λ' U V : Finset (Site (k + 1))} {G : Finset (Walls.Cell k → Walls.Col)}

/-- Connected standard walls without common vertices are the walls of an interface. -/
theorem interface_of_walls (hk : 2 ≤ k) {F : Finset (Walls.Cell k → Walls.Col)}
    (hF : Groups.Separate F) (hi : ∀ b ∈ F, Walls.IsInterface b) :
    columns (changed (Groups.conf F)) = Groups.conf F ∧ Walls.IsInterface (Groups.conf F) ∧
      wallsOf (changed (Groups.conf F)) = F := by
  have P := Walls.facts_of_two_le hk
  have h := Walls.config_of_family P hF.isFamily
  have ha : Walls.IsConfig 0 (Groups.conf F) := h.1
  have hfam : Walls.family (Groups.conf F) = F := h.2.2.2
  obtain ⟨V, hV, -⟩ := Columns.existsUnique_sites ha
  have hV' : columns V = Groups.conf F := (columns_eq V).trans hV
  have h₁ : columns (changed (Groups.conf F)) = Groups.conf F := by
    rw [← hV', changed_columns]
  refine ⟨h₁, (Walls.isInterface_iff_of_zero hk P ha).2 fun b hb ↦ ?_, ?_⟩
  · rw [hfam] at hb
    exact hi b hb
  · unfold wallsOf
    rw [h₁]
    exact hfam

open scoped Classical in
theorem walls_remove (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ)
    (A : Finset (Walls.Cell k → Walls.Col)) :
    columns (remove U A) = Groups.conf (wallsOf U \ A) ∧
      Walls.IsInterface (Groups.conf (wallsOf U \ A)) ∧ wallsOf (remove U A) = wallsOf U \ A := by
  obtain ⟨h₁, -, h₂⟩ := walls_of_interface hk hU
  exact interface_of_walls hk (h₁.subset Finset.sdiff_subset) fun b hb ↦
    (h₂ b (Finset.sdiff_subset hb)).2

open scoped Classical in
theorem columns_remove (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ)
    (A : Finset (Walls.Cell k → Walls.Col)) :
    columns (remove U A) = Groups.conf (wallsOf U \ A) :=
  (walls_remove hk hU A).1

/-- Without some of its walls an interface is still an interface. -/
theorem isInterface_remove (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ)
    (A : Finset (Walls.Cell k → Walls.Col)) : Walls.IsInterface (columns (remove U A)) := by
  rw [columns_remove hk hU A]
  exact (walls_remove hk hU A).2.1

open scoped Classical in
/-- **Removing walls leaves the other walls as they are.** -/
theorem wallsOf_remove (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ)
    (A : Finset (Walls.Cell k → Walls.Col)) : wallsOf (remove U A) = wallsOf U \ A :=
  (walls_remove hk hU A).2.2

open scoped Classical in
/-- Removing walls in two steps or at once. -/
theorem remove_remove (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ)
    (A B : Finset (Walls.Cell k → Walls.Col)) :
    remove (remove U A) B = remove U (A ∪ B) := by
  have e : (wallsOf U \ A) \ B = wallsOf U \ (A ∪ B) := by
    ext b
    rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
  change changed (Groups.conf (wallsOf (remove U A) \ B)) =
    changed (Groups.conf (wallsOf U \ (A ∪ B)))
  rw [wallsOf_remove hk hU A, e]

open scoped Classical in
/-- **Removing a group leaves the other groups as they are.** -/
theorem groupsOf_remove (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ) (hG : G ∈ groupsOf U) :
    groupsOf (remove U G) = (groupsOf U).erase G := by
  have e : ((groupsOf U).erase G).biUnion id = wallsOf U \ G := by
    ext b
    rw [Finset.mem_biUnion, Finset.mem_sdiff, mem_wallsOf]
    constructor
    · rintro ⟨B, hB, hb⟩
      obtain ⟨hne, hB'⟩ := Finset.mem_erase.1 hB
      exact ⟨⟨B, hB', hb⟩, fun hb' ↦ hne (group_eq_of_mem hB' hG hb hb')⟩
    · rintro ⟨⟨B, hB, hb⟩, hb'⟩
      exact ⟨B, Finset.mem_erase.2 ⟨fun e ↦ hb' (by rw [← e]; exact hb), hB⟩, hb⟩
  have hB : ∀ B ∈ (groupsOf U).erase G, Groups.IsGroup Groups.plaqs (Groups.root k) (wallsOf U) B :=
    fun B hB ↦ mem_groupsOf.1 (Finset.mem_of_mem_erase hB)
  ext B
  rw [mem_groupsOf, wallsOf_remove hk hU G, ← e]
  exact Groups.isGroup_biUnion (Groups.one_le_root hk)
    (fun B h ↦ (hB B h).isStd (Groups.one_le_root hk))
    (fun B h B' h' hne ↦ (hB B h).farApart (Groups.one_le_root hk) (hB B' h') hne) B

/-- **An interface is determined by one of its groups and what is left without this group.** -/
theorem eq_of_remove_eq (hk : 2 ≤ k) (hU : U ∈ flatInterfaces Λ) (hV : V ∈ flatInterfaces Λ')
    (hG : G ∈ groupsOf U) (hG' : G ∈ groupsOf V) (h : remove U G = remove V G) : U = V := by
  classical
  have h₁ : wallsOf U \ G = wallsOf V \ G := by
    rw [← wallsOf_remove hk hU G, h, wallsOf_remove hk hV G]
  have h₂ : wallsOf U = wallsOf V := by
    have e₁ := Finset.sdiff_union_of_subset (mem_groupsOf.1 hG).subset
    have e₂ := Finset.sdiff_union_of_subset (mem_groupsOf.1 hG').subset
    rw [h₁] at e₁
    exact e₁.symm.trans e₂
  exact (changed_conf hk hU).symm.trans ((congrArg (fun F ↦ changed (Groups.conf F)) h₂).trans
    (changed_conf hk hV))

end Remove

end ColdIsing.Frame
