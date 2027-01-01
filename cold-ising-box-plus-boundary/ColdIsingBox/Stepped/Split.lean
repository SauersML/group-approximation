/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Extract
public import ColdIsingBox.Stepped.ThetaBounds

/-!
# Decorations and clear times

A linked set of cells which keeps away from a clear time is entirely before it or entirely after
it.  So the decorations of a field are split by each of its clear times.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s j : ℤ} {a : Cell 2 → Col} {r N₀ : ℕ} {R : Finset (Cell 2)}
  {D D₁ D₂ : Finset (Finset (Cell 2))}

/-- The clear time with decorations is a clear time away from the decorations. -/
theorem clear_iff_apart : Clear r N₀ s a D j ↔
    Clear r N₀ s a ∅ j ∧ ∀ R ∈ D, ∀ w ∈ R, (r : ℤ) < |tm s w - j| :=
  ⟨fun h ↦ ⟨⟨h.straight, h.quiet, fun _ hR ↦ absurd hR (notMem_empty _)⟩, h.apart⟩,
    fun h ↦ ⟨h.1.straight, h.1.quiet, h.2⟩⟩

theorem clear_union : Clear r N₀ s a (D₁ ∪ D₂) j ↔
    Clear r N₀ s a D₁ j ∧ Clear r N₀ s a D₂ j := by
  rw [clear_iff_apart, clear_iff_apart (D := D₁), clear_iff_apart (D := D₂)]
  simp only [forall_mem_union]
  tauto

theorem tm_near_cube {u v : Cell 2} (h : v ∈ Groups.cube u 1) : |tm s v - tm s u| ≤ 2 := by
  rw [Groups.mem_cube] at h
  have := abs_tm_sub_le (s := s) u v
  omega

/-- **A linked set keeps to one side of a time which it stays away from.** -/
theorem side_of_linked (hR : FootLinked R) (room : 1 ≤ r)
    (away : ∀ w ∈ R, (r : ℤ) < |tm s w - j|) :
    (∀ w ∈ R, tm s w < j) ∨ ∀ w ∈ R, j < tm s w := by
  by_contra h
  rw [not_or] at h
  push Not at h
  obtain ⟨⟨x, hx, lx⟩, ⟨y, hy, ly⟩⟩ := h
  have hs : ∀ u v : Cell 2, v ∈ Groups.cube u 1 → u ∈ Groups.cube v 1 := by
    intro u v h
    rw [Groups.mem_cube] at h ⊢
    rwa [Groups.gap_comm]
  have path := (LinkedSets.linked_iff hs R).1 hR y hy x hx
  have keep : ∀ z, Relation.ReflTransGen (fun u v ↦ v ∈ R ∧ v ∈ Groups.cube u 1) y z →
      z ∈ R ∧ tm s z < j := by
    intro z p
    induction p with
    | refl =>
      have := away y hy
      have := abs_cases (tm s y - j)
      exact ⟨hy, by omega⟩
    | @tail b c _ l ih =>
      have := away c l.1
      have := tm_near_cube (s := s) l.2
      have := abs_cases (tm s c - j)
      have := abs_cases (tm s c - tm s b)
      have := ih.2
      have := away b ih.1
      have := abs_cases (tm s b - j)
      exact ⟨l.1, by omega⟩
  have := (keep x path).2
  omega

/-- The decorations before `j`. -/
noncomputable def before (s j : ℤ) (D : Finset (Finset (Cell 2))) : Finset (Finset (Cell 2)) :=
  D.filter fun R ↦ ∀ w ∈ R, tm s w < j

/-- The decorations after `j`. -/
noncomputable def after (s j : ℤ) (D : Finset (Finset (Cell 2))) : Finset (Finset (Cell 2)) :=
  D.filter fun R ↦ ¬∀ w ∈ R, tm s w < j

theorem before_union_after : before s j D ∪ after s j D = D :=
  filter_union_filter_not_eq _ D

theorem mem_after (hD : ∀ R ∈ D, FootLinked R) (room : 1 ≤ r) (h : Clear r N₀ s a D j)
    (hR : R ∈ after s j D) : ∀ w ∈ R, j + r < tm s w := by
  rw [after, mem_filter] at hR
  intro w hw
  have := h.apart R hR.1 w hw
  have := abs_cases (tm s w - j)
  have := (side_of_linked (hD R hR.1) room (h.apart R hR.1)).resolve_left hR.2 w hw
  omega

theorem mem_before (h : Clear r N₀ s a D j) (hR : R ∈ before s j D) :
    ∀ w ∈ R, tm s w < j - r := by
  rw [before, mem_filter] at hR
  intro w hw
  have := h.apart R hR.1 w hw
  have := abs_cases (tm s w - j)
  have := hR.2 w hw
  omega

end ColdIsing.Stepped
