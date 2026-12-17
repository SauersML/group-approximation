/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Construction.BoxFunction
public import DegreeOneSelfMap.Construction.ConvexMaps

/-!
# Every finite union of boxes is a compact domain up to homotopy

`exists_domain_of_boxes`: for finitely many boxes `[l j, u j]` in `ι → ℝ` there is a `Domain` whose
carrier is homotopy equivalent to their union.  The boxes may be thin or empty, and they may touch
each other.

Choose `m > 0` such that every positive difference `l j i - u k i` is at least `m`, and move every
wall outwards by `m / 4`.  Then

* no lower wall is an upper wall any more, so the union of the thick boxes is the carrier of a
  domain by `exists_domain_of_gap`;
* thick boxes with a common point come from thin boxes with a common point
  (`exists_common_point`), so the two unions are homotopy equivalent by
  `nonempty_homotopyEquiv_of_maps`.
-/

@[expose] public section

set_option autoImplicit false

namespace DegreeOneSelfMap.Construction

open Topology ContinuousMap

/-- The positive ones among finitely many numbers have a positive lower bound. -/
theorem exists_pos_le {K : Type} [Finite K] (f : K → ℝ) :
    ∃ m, 0 < m ∧ ∀ k, 0 < f k → m ≤ f k := by
  rcases isEmpty_or_nonempty {k // 0 < f k} with e | _
  · exact ⟨1, one_pos, fun k hk ↦ (e.false ⟨k, hk⟩).elim⟩
  · obtain ⟨⟨k₀, h₀⟩, hk₀⟩ := Finite.exists_min fun k : {k // 0 < f k} ↦ f k
    exact ⟨f k₀, h₀, fun k hk ↦ hk₀ ⟨k, hk⟩⟩

/-- **When boxes have a common point.**  It is enough that in every direction each lower wall of a
box of the family `A` is at most each upper wall. -/
theorem exists_mem_boxes {ι J : Type} [Finite J] {l u : J → ι → ℝ} {A : Set J}
    (h : ∀ i, ∀ j ∈ A, ∀ k ∈ A, l j i ≤ u k i) :
    ∃ z : ι → ℝ, ∀ j ∈ A, z ∈ Set.Icc (l j) (u j) := by
  have key : ∀ i, ∃ t : ℝ, ∀ j ∈ A, l j i ≤ t ∧ t ≤ u j i := by
    intro i
    rcases isEmpty_or_nonempty A with e | _
    · exact ⟨0, fun j hj ↦ (e.false ⟨j, hj⟩).elim⟩
    · -- the largest of the lower walls
      obtain ⟨⟨j₀, h₀⟩, hj₀⟩ := Finite.exists_max fun j : A ↦ l j i
      exact ⟨l j₀ i, fun j hj ↦ ⟨hj₀ ⟨j, hj⟩, h i j₀ h₀ j hj⟩⟩
  choose z hz using key
  exact ⟨z, fun j hj ↦ ⟨fun i ↦ (hz i j hj).1, fun i ↦ (hz i j hj).2⟩⟩

/-- Every point `y` has a point `z` that lies in the box `j` whenever `y` lies in the thick
box `j`. -/
theorem exists_common_point {ι J : Type} [Finite J] {l u : J → ι → ℝ} {m : ℝ}
    (h : ∀ i j k, 0 < l j i - u k i → m ≤ l j i - u k i) (y : ι → ℝ) :
    ∃ z : ι → ℝ, ∀ j, y ∈ Set.Icc (fun i ↦ l j i - m / 4) (fun i ↦ u j i + m / 4) →
      z ∈ Set.Icc (l j) (u j) := by
  refine exists_mem_boxes
    (A := {j | y ∈ Set.Icc (fun i ↦ l j i - m / 4) (fun i ↦ u j i + m / 4)})
    fun i j hj k hk ↦ ?_
  by_contra! hlt
  have h1 : m ≤ l j i - u k i := h i j k (sub_pos.2 hlt)
  have h2 : l j i - m / 4 ≤ y i := hj.1 i
  have h3 : y i ≤ u k i + m / 4 := hk.2 i
  linarith

/-- **Every finite union of boxes is a compact domain, up to homotopy.** -/
theorem exists_domain_of_boxes {ι J : Type} [Fintype ι] [Fintype J] [Nonempty J]
    (l u : J → ι → ℝ) :
    ∃ D : Domain ι, Nonempty (D.carrier ≃ₕ (⋃ j, Set.Icc (l j) (u j) : Set (ι → ℝ))) := by
  obtain ⟨m, hm, hd⟩ := exists_pos_le fun q : ι × J × J ↦ l q.2.1 q.1 - u q.2.2 q.1
  have hd' : ∀ i j k, 0 < l j i - u k i → m ≤ l j i - u k i := fun i j k ↦ hd (i, j, k)
  have gap : ∀ i j k, m / 2 ≤ |l j i - m / 4 - (u k i + m / 4)| := by
    intro i j k
    by_cases h : 0 < l j i - u k i
    · exact le_abs.2 (.inl (by linarith [hd' i j k h]))
    · exact le_abs.2 (.inr (by linarith [not_lt.1 h]))
  obtain ⟨D, hD⟩ := exists_domain_of_gap (l := fun j i ↦ l j i - m / 4)
    (u := fun j i ↦ u j i + m / 4) (half_pos hm) gap
  refine ⟨D, ?_⟩
  rw [hD]
  choose ω hω using exists_common_point (l := l) (u := u) hd'
  refine nonempty_homotopyEquiv_of_maps
    (fun j ↦ Set.Icc (fun i ↦ l j i - m / 4) fun i ↦ u j i + m / 4)
    (fun j ↦ Set.Icc (l j) (u j)) (fun _ ↦ isClosed_Icc) (fun _ ↦ isClosed_Icc)
    (fun _ ↦ convex_Icc _ _) (fun _ ↦ convex_Icc _ _) ω id (fun j x hx ↦ hω x j hx)
    fun j y hy ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have h1 : l j i ≤ y i := hy.1 i
    change l j i - m / 4 ≤ y i
    linarith
  · have h1 : y i ≤ u j i := hy.2 i
    change y i ≤ u j i + m / 4
    linarith

end DegreeOneSelfMap.Construction
