/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Walls
public import ColdIsingBox.Ising.GroupsOfWalls

/-!
# Groups of walls with one infinite wall

The base of a stepped configuration is one more wall. Its plaquettes near a cell are finitely many,
so closeness and groups are defined as for the flat interface. One group contains the infinite wall;
all other groups are groups of standard walls, each a group by itself and far from the special one.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Stepped

open Walls Walls.Compose Groups
open scoped Classical

/-- The pieces near a cell are finitely many. -/
theorem finite_near_pieces {k : ℕ} (u : Walls.Cell k) : {p : Piece k | u ∈ near {p}}.Finite := by
  have hbox : {x : Walls.Cell k | ∀ j, u j - 2 ≤ x j ∧ x j ≤ u j + 2}.Finite := by
    refine (Fintype.piFinset fun j : Fin k ↦ Finset.Icc (u j - 2) (u j + 2)).finite_toSet.subset
      fun x hx ↦ ?_
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    exact fun j ↦ Finset.mem_Icc.2 (hx j)
  refine ((hbox.image Piece.cell).union
    ((hbox.prod (Set.finite_univ (α := Fin k))).image fun y ↦ Piece.face y.1 y.2)).subset
    fun p hp ↦ ?_
  obtain ⟨v, ⟨q, hq, hvq⟩, hvu⟩ := hp
  have e : q = p := hq
  rw [e] at hvq
  have hu : ∀ j, u j ≤ v j ∧ v j ≤ u j + 1 := hvu
  cases p with
  | cell x =>
    refine Or.inl ⟨x, fun j ↦ ?_, rfl⟩
    have h1 : x j ≤ v j ∧ v j ≤ x j + 1 := hvq j
    have h2 := hu j
    omega
  | face x i =>
    refine Or.inr ⟨(x, i), ⟨fun j ↦ ?_, Set.mem_univ _⟩, rfl⟩
    have h1 : x j ≤ v j ∧ v j ≤ x j + 1 := hvq.2 j
    have h2 := hu j
    change u j - 2 ≤ x j ∧ x j ≤ u j + 2
    omega

/-- Over any configuration of columns, finitely many bad plaquettes are near a cell. -/
theorem finite_plaqs {k : ℕ} {b : Walls.Cell k → Col} (hb : ∀ x, IsColumn (b x)) (u : Walls.Cell k) :
    {q ∈ surface b | q.under ∈ bad b ∧ u ∈ near {q.under}}.Finite :=
  ((finite_near_pieces u).biUnion fun p _ ↦ finite_fiber hb p).subset fun _ hq ↦
    Set.mem_biUnion hq.2.2 ⟨hq.1, rfl⟩

/-- A wall, finite or infinite, has plaquettes exactly near its bad pieces. -/
theorem plaqs_ne_zero_of_column {k : ℕ} {b : Walls.Cell k → Col} (hb : ∀ x, IsColumn (b x)) {u : Walls.Cell k} :
    plaqs b u ≠ 0 ↔ u ∈ near (bad b) := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := Set.nonempty_of_ncard_ne_zero h
    exact mem_near_iff.2 ⟨q.under, hq.2.1, hq.2.2⟩
  · intro h
    obtain ⟨p, hp, hu⟩ := mem_near_iff.1 h
    obtain ⟨q, hq⟩ := Set.nonempty_of_ncard_ne_zero
      (Nat.one_le_iff_ne_zero.1 (one_le_over hb hp))
    have e : q.under = p := hq.2
    refine Set.ncard_ne_zero_of_mem (a := q) ?_ (finite_plaqs hb u)
    exact ⟨hq.1, e ▸ hp, e ▸ hu⟩

/-- All walls of a configuration, the base included. -/
noncomputable def stepWalls (a : Walls.Cell 2 → Col) : Finset (Walls.Cell 2 → Col) :=
  insert (rest a) (family a)

/-- **One special group and groups of standard walls.** For the staircase ground state there is a
group `S` containing the infinite wall; every other group consists of standard walls, is a group by
itself, and is far from `S`. -/
theorem exists_special_group {a₀ c₀ M : ℤ} (ha : a₀ ≤ M) (hc : c₀ ≤ M) {a : Walls.Cell 2 → Col}
    (h : IsConfig (stair a₀ c₀ M) a) :
    ∃ S, IsGroup plaqs (root 2) (stepWalls a) S ∧ rest a ∈ S ∧
      IsStd plaqs (root 2) S ∧
      ∀ G, IsGroup plaqs (root 2) (stepWalls a) G → G ≠ S →
        G ⊆ family a ∧ IsStd plaqs (root 2) G ∧ FarApart plaqs (root 2) G S := by
  have hr : ∀ m, 1 ≤ m → 1 ≤ root 2 m := fun m hm ↦ one_le_root le_rfl m hm
  obtain ⟨S, hS, hmem⟩ := exists_group (n := plaqs) (r := root 2) (B := stepWalls a)
    (b := rest a) (Finset.mem_insert_self _ _)
  refine ⟨S, hS, hmem, hS.isStd hr, fun G hG hne ↦ ⟨fun b hb ↦ ?_, hG.isStd hr,
    hG.farApart hr hS hne⟩⟩
  rcases Finset.mem_insert.1 (hG.subset hb) with rfl | hf
  · exact absurd (hG.eq_of_mem hS hb hmem) hne
  · exact hf

end ColdIsing.Stepped
