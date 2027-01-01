/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Blocks
public import ColdIsingBox.Stepped.Relevance

/-!
# Groups across a clear time

A group of small walls before a clear time is far from everything beyond it.  So whether it is
far from the base and walls of a glued field is decided by the side it is on.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s j : ℤ} {σ τ : ℤ → ℤ} {a b e : Cell 2 → Col} {r N₀ : ℕ} {G : Finset (Cell 2 → Col)}

/-- Farness only depends on the loads of the base and its walls. -/
theorem farApart_iff_loads {B : Finset (Cell 2 → Col)} :
    Groups.FarApart Groups.plaqs (Groups.root 2) B G ↔
      ∀ u u', Groups.load Groups.plaqs B u ≠ 0 → Groups.load Groups.plaqs G u' ≠ 0 →
        Groups.root 2 (Groups.load Groups.plaqs B u) +
          Groups.root 2 (Groups.load Groups.plaqs G u') < dist u u' := by
  have split : ∀ (W : Finset (Cell 2 → Col)) (u : Cell 2),
      Groups.load Groups.plaqs W u ≠ 0 ↔ ∃ c ∈ W, Groups.plaqs c u ≠ 0 := by
    intro W u
    unfold Groups.load
    rw [Ne, sum_eq_zero_iff]
    push Not
    rfl
  constructor
  · intro h u u' hu hu'
    obtain ⟨c, hc, n⟩ := (split B u).1 hu
    obtain ⟨c', hc', n'⟩ := (split G u').1 hu'
    exact h c hc c' hc' u u' n n'
  · intro h c hc c' hc' u u' n n'
    exact h u u' ((split B u).2 ⟨c, hc, n⟩) ((split G u').2 ⟨c', hc', n'⟩)

/-- A load beyond the junction is far from a small load before it. -/
theorem far_of_beyond (cl : Clear r N₀ s e ∅ j) (big : 4 * Real.sqrt N₀ + 10 < r)
    {u u' : Cell 2} (hu : j - 4 ≤ tm s u) (hu' : tm s u' < j - r) {m : ℕ} (hm : m ≤ N₀)
    (r4 : 4 ≤ r) :
    Groups.root 2 (Groups.plaqs e u) + Groups.root 2 m < dist u u' := by
  rw [Groups.dist_eq_gap, root_two, root_two]
  have sm : Real.sqrt m ≤ Real.sqrt N₀ := Real.sqrt_le_sqrt (by exact_mod_cast hm)
  have s0 := Real.sqrt_nonneg (N₀ : ℝ)
  have t := abs_tm_sub_le (s := s) u u'
  have far : (r : ℤ) - 4 ≤ 2 * (Groups.gap u u' : ℤ) := by
    have := abs_cases (tm s u' - tm s u)
    omega
  have far' : (r : ℝ) - 4 ≤ 2 * (Groups.gap u u' : ℝ) := by exact_mod_cast far
  rcases le_or_gt (Groups.plaqs e u) N₀ with c | c
  · have : Real.sqrt (Groups.plaqs e u) ≤ Real.sqrt N₀ := Real.sqrt_le_sqrt (by exact_mod_cast c)
    linarith
  · have lt : Real.sqrt m < Real.sqrt (Groups.plaqs e u) :=
      Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast lt_of_le_of_lt hm c)
    have out : 2 * Real.sqrt (Groups.plaqs e u) < (Groups.gap u u' : ℝ) := by
      by_contra g
      rw [not_lt] at g
      rcases le_or_gt (j - r) (tm s u) with d | d
      · obtain ⟨v, tv, gv⟩ := exists_mid (s := s) u u' (m := j - r) (Or.inr ⟨hu'.le, d⟩)
        exact cl.quiet u v c (abs_le.2 (by omega)) (le_trans (by exact_mod_cast gv) g)
      · omega
    linarith

/-- A load before the junction is far from a small load beyond it. -/
theorem far_of_before (cl : Clear r N₀ s e ∅ j) (big : 4 * Real.sqrt N₀ + 10 < r)
    {u u' : Cell 2} (hu : tm s u ≤ j + 4) (hu' : j + r < tm s u') {m : ℕ} (hm : m ≤ N₀)
    (r4 : 4 ≤ r) :
    Groups.root 2 (Groups.plaqs e u) + Groups.root 2 m < dist u u' := by
  rw [Groups.dist_eq_gap, root_two, root_two]
  have sm : Real.sqrt m ≤ Real.sqrt N₀ := Real.sqrt_le_sqrt (by exact_mod_cast hm)
  have s0 := Real.sqrt_nonneg (N₀ : ℝ)
  have t := abs_tm_sub_le (s := s) u u'
  have far : (r : ℤ) - 4 ≤ 2 * (Groups.gap u u' : ℤ) := by
    have := abs_cases (tm s u' - tm s u)
    omega
  have far' : (r : ℝ) - 4 ≤ 2 * (Groups.gap u u' : ℝ) := by exact_mod_cast far
  rcases le_or_gt (Groups.plaqs e u) N₀ with c | c
  · have : Real.sqrt (Groups.plaqs e u) ≤ Real.sqrt N₀ := Real.sqrt_le_sqrt (by exact_mod_cast c)
    linarith
  · have lt : Real.sqrt m < Real.sqrt (Groups.plaqs e u) :=
      Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast lt_of_le_of_lt hm c)
    have out : 2 * Real.sqrt (Groups.plaqs e u) < (Groups.gap u u' : ℝ) := by
      by_contra g
      rw [not_lt] at g
      rcases le_or_gt (tm s u) (j + r) with d | d
      · obtain ⟨v, tv, gv⟩ := exists_mid (s := s) u u' (m := j + r) (Or.inl ⟨d, hu'.le⟩)
        exact cl.quiet u v c (abs_le.2 (by omega)) (le_trans (by exact_mod_cast gv) g)
      · omega
    linarith

namespace Junction

variable (h : Junction r N₀ s j σ τ a b)
include h

/-- **A small group before the junction sees only the field before it.** -/
theorem farApart_left (big : 4 * Real.sqrt N₀ + 10 < r) (r4 : 4 ≤ r)
    (left : ∀ u', Groups.load Groups.plaqs G u' ≠ 0 → tm s u' < j - r)
    (small : ∀ u', Groups.load Groups.plaqs G u' ≤ N₀) :
    (∀ u u', Groups.plaqs (glue s j a b) u ≠ 0 → Groups.load Groups.plaqs G u' ≠ 0 →
        Groups.root 2 (Groups.plaqs (glue s j a b) u) +
          Groups.root 2 (Groups.load Groups.plaqs G u') < dist u u') ↔
      ∀ u u', Groups.plaqs a u ≠ 0 → Groups.load Groups.plaqs G u' ≠ 0 →
        Groups.root 2 (Groups.plaqs a u) +
          Groups.root 2 (Groups.load Groups.plaqs G u') < dist u u' := by
  refine forall₂_congr fun u u' ↦ ?_
  rcases le_or_gt (tm s u) (j - 4) with c | c
  · rw [h.plaqs_lt c]
  refine iff_of_true (fun _ n ↦ ?_) (fun _ n ↦ ?_)
  · exact far_of_beyond h.clear_junction big c.le (left u' n) (small u') r4
  · exact far_of_beyond h.clear_left big c.le (left u' n) (small u') r4

/-- **A small group after the junction sees only the field after it.** -/
theorem farApart_right (big : 4 * Real.sqrt N₀ + 10 < r) (r4 : 4 ≤ r)
    (left : ∀ u', Groups.load Groups.plaqs G u' ≠ 0 → j + r < tm s u')
    (small : ∀ u', Groups.load Groups.plaqs G u' ≤ N₀) :
    (∀ u u', Groups.plaqs (glue s j a b) u ≠ 0 → Groups.load Groups.plaqs G u' ≠ 0 →
        Groups.root 2 (Groups.plaqs (glue s j a b) u) +
          Groups.root 2 (Groups.load Groups.plaqs G u') < dist u u') ↔
      ∀ u u', Groups.plaqs b u ≠ 0 → Groups.load Groups.plaqs G u' ≠ 0 →
        Groups.root 2 (Groups.plaqs b u) +
          Groups.root 2 (Groups.load Groups.plaqs G u') < dist u u' := by
  refine forall₂_congr fun u u' ↦ ?_
  rcases le_or_gt (j + 4) (tm s u) with c | c
  · rw [h.plaqs_gt c]
  refine iff_of_true (fun _ n ↦ ?_) (fun _ n ↦ ?_)
  · exact far_of_before h.clear_junction big c.le (left u' n) (small u') r4
  · exact far_of_before h.clear_right big c.le (left u' n) (small u') r4

end Junction

end ColdIsing.Stepped
