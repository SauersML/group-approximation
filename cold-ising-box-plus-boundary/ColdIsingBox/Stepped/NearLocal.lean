/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.NearWeight
public import ColdIsingBox.Stepped.GlueGroup

/-!
# The relevance weight `n_R` does not see the field beyond a clear time (P7 L12)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s j : ℤ} {σ τ : ℤ → ℤ} {a b e : Cell 2 → Col} {r N₀ rm : ℕ} {R : Finset (Cell 2)}

/-- A large load does not reach a cell far before a clear time from beyond it. -/
theorem not_big_before (cl : Clear r N₀ s e ∅ j) {u w : Cell 2} (hu : j - 4 < tm s u)
    (hw : tm s w < j - r) (r4 : 4 ≤ r) (big : N₀ < Groups.plaqs e u) :
    ¬(Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs e u) := by
  intro g
  obtain ⟨v, tv, gv⟩ := exists_mid (s := s) u w (m := j - r) (Or.inr ⟨hw.le, by omega⟩)
  exact cl.quiet u v big (abs_le.2 (by omega)) (le_trans (by exact_mod_cast gv) g)

/-- The same on the other side. -/
theorem not_big_after (cl : Clear r N₀ s e ∅ j) {u w : Cell 2} (hu : tm s u < j + 4)
    (hw : j + r < tm s w) (r4 : 4 ≤ r) (big : N₀ < Groups.plaqs e u) :
    ¬(Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs e u) := by
  intro g
  obtain ⟨v, tv, gv⟩ := exists_mid (s := s) u w (m := j + r) (Or.inl ⟨by omega, hw.le⟩)
  exact cl.quiet u v big (abs_le.2 (by omega)) (le_trans (by exact_mod_cast gv) g)

/-- The relevant plaquettes only see the columns next to `R`. -/
theorem relPlaq_congr {c d : Cell 2 → Col}
    (h : ∀ q : Plaq 2, (∃ u ∈ near {q.under}, ∃ w ∈ R, Groups.gap u w ≤ rm) →
      ∀ x ∈ cellsOf q.under, c x = d x) : relPlaq rm R c = relPlaq rm R d := by
  ext q
  have key : (∃ u ∈ near {q.under}, ∃ w ∈ R, Groups.gap u w ≤ rm) →
      ((q ∈ surface c ↔ q ∈ surface d) ∧ (q.under ∈ bad c ↔ q.under ∈ bad d)) := fun k ↦
    ⟨mem_surface_congr (h q k), bad_congr (h q k)⟩
  constructor
  · rintro ⟨a1, a2, k⟩
    exact ⟨(key k).1.1 a1, (key k).2.1 a2, k⟩
  · rintro ⟨a1, a2, k⟩
    exact ⟨(key k).1.2 a1, (key k).2.2 a2, k⟩

theorem Junction.relBig_left (J : Junction r N₀ s j σ τ a b) (left : ∀ w ∈ R, tm s w < j - r) :
    relBig N₀ R (Groups.plaqs (glue s j a b)) = relBig N₀ R (Groups.plaqs a) := by
  have room := J.room
  ext ⟨u, w⟩
  simp only [relBig, Set.mem_setOf_eq]
  refine and_congr_right fun hw ↦ ?_
  rcases le_or_gt (tm s u) (j - 4) with c | c
  · rw [J.plaqs_lt c]
  · refine iff_of_false (fun h ↦ ?_) (fun h ↦ ?_)
    · exact not_big_before J.clear_junction c (left w hw) (by omega) h.1 h.2
    · exact not_big_before J.clear_left c (left w hw) (by omega) h.1 h.2

theorem Junction.relBig_right (J : Junction r N₀ s j σ τ a b)
    (right : ∀ w ∈ R, j + r < tm s w) :
    relBig N₀ R (Groups.plaqs (glue s j a b)) = relBig N₀ R (Groups.plaqs b) := by
  have room := J.room
  ext ⟨u, w⟩
  simp only [relBig, Set.mem_setOf_eq]
  refine and_congr_right fun hw ↦ ?_
  rcases le_or_gt (j + 4) (tm s u) with c | c
  · rw [J.plaqs_gt c]
  · refine iff_of_false (fun h ↦ ?_) (fun h ↦ ?_)
    · exact not_big_after J.clear_junction c (right w hw) (by omega) h.1 h.2
    · exact not_big_after J.clear_right c (right w hw) (by omega) h.1 h.2

theorem Junction.nR_left (J : Junction r N₀ s j σ τ a b) (wide : 2 * rm + 4 ≤ r)
    (left : ∀ w ∈ R, tm s w < j - r) : nR rm N₀ (glue s j a b) R = nR rm N₀ a R := by
  unfold nR
  rw [J.relBig_left left, relPlaq_congr (d := a)]
  rintro q ⟨u, hu, w, hw, g⟩ x hx
  have p := ptime_near (s := s) hu
  have t := tm_cellsOf (s := s) hx
  have d := abs_tm_sub_le (s := s) u w
  have := left w hw
  refine J.glue_left ?_
  have := abs_cases (tm s w - tm s u)
  omega

theorem Junction.nR_right (J : Junction r N₀ s j σ τ a b) (wide : 2 * rm + 4 ≤ r)
    (right : ∀ w ∈ R, j + r < tm s w) : nR rm N₀ (glue s j a b) R = nR rm N₀ b R := by
  unfold nR
  rw [J.relBig_right right, relPlaq_congr (d := b)]
  rintro q ⟨u, hu, w, hw, g⟩ x hx
  have p := ptime_near (s := s) hu
  have t := tm_cellsOf (s := s) hx
  have d := abs_tm_sub_le (s := s) u w
  have := right w hw
  refine J.glue_right ?_
  have := abs_cases (tm s w - tm s u)
  omega

end ColdIsing.Stepped
