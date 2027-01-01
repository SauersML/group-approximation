/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Blocks

/-!
# Straight fields, and cutting a field at a clear time

A straight field is a front at every time.  Gluing a field to a straight one cuts it at a clear
time, and the field is the glue of its two parts.  The part between two clear times is a block.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s j t y : ℤ} {σ : ℤ → ℤ} {a : Cell 2 → Col} {r N₀ : ℕ}

/-- The straight path which is at `y` at the time `t`. -/
def lineP (t y : ℤ) : ℤ → ℤ := fun x ↦ y + (x - t)

/-- The straight field. -/
def line (s t y : ℤ) : Cell 2 → Col := diag s (lineP t y)

theorem isPath_lineP (t y : ℤ) : IsPath (lineP t y) := fun x ↦ by
  unfold lineP
  omega

theorem nearPath_line : NearPath s (lineP t y) (line s t y) := by
  refine ⟨fun x ↦ isColumn_flat _, Set.finite_empty.subset fun x hx ↦ absurd rfl hx⟩

theorem atTime_line (h : (y + t + s) % 2 = 0) (k : ℤ) :
    AtTime s (line s t y) k (lineP t y k) := by
  refine ⟨by unfold lineP; omega, fun x hx ↦ ?_⟩
  change flat (diagH s _ x) = _
  unfold diagH
  rw [hx]

theorem texc_line (h : (y + t + s) % 2 = 0) (k : ℤ) : texc s (line s t y) k = 0 :=
  texc_of_straight nearPath_line (isPath_lineP t y k) (atTime_line h k) (atTime_line h (k + 1))

theorem good_line (h : (y + t + s) % 2 = 0) : Good s (lineP t y) (line s t y) := by
  have tail : Tail s (line s t y) := ⟨0, fun k _ ↦ texc_line h k⟩
  have fw : FewWalls (line s t y) := few_of_tail nearPath_line tail
  have even : (lineP t y 0 + s) % 2 = 0 := by
    unfold lineP
    omega
  have P : Facts 2 := facts_of_two_le le_rfl
  have none : finWalls (line s t y) = ∅ := by
    refine eq_empty_of_forall_notMem fun w hw ↦ ?_
    rw [P.mem_finWalls fw] at hw
    exact infinite_wall_diag (isPath_lineP t y) even w hw.1 hw.2
  refine ⟨nearPath_line, tail, isInterface_diag, ?_, fun k ↦ by unfold lineP; omega⟩
  rw [oneGroup_iff]
  intro b hb
  unfold family at hb
  rw [none, image_empty] at hb
  exact absurd hb (notMem_empty b)

theorem plaqs_line (h : (y + t + s) % 2 = 0) (u : Cell 2) : Groups.plaqs (line s t y) u ≤ 27 :=
  straight_plaqs_le nearPath_line fun k _ _ ↦ texc_line h k

theorem clear_line (h : (y + t + s) % 2 = 0) (load : 27 ≤ N₀) (k : ℤ) :
    Clear r N₀ s (line s t y) ∅ k := by
  refine ⟨fun x _ _ ↦ texc_line h x, fun u w hu ↦ ?_, fun R hR ↦ absurd hR (notMem_empty R)⟩
  have := plaqs_line h u
  omega

theorem front_line (h : (y + t + s) % 2 = 0) (load : 27 ≤ N₀) :
    Front r N₀ s t y (lineP t y) (line s t y) := by
  refine ⟨good_line h, clear_line h load t, ?_⟩
  have := atTime_line h t
  rwa [show lineP t y t = y by unfold lineP; omega] at this

/-! ## The two parts of a field -/

/-- The part of `a` before `j`, continued straight. -/
noncomputable def cutL (s j y : ℤ) (a : Cell 2 → Col) : Cell 2 → Col := glue s j a (line s j y)

/-- The part of `a` from `j` on, continued straight. -/
noncomputable def cutR (s j y : ℤ) (a : Cell 2 → Col) : Cell 2 → Col := glue s j (line s j y) a

/-- A field is the glue of its two parts. -/
theorem glue_cut : glue s j (cutL s j y a) (cutR s j y a) = a := by
  funext x
  unfold cutL cutR glue
  split_ifs <;> rfl

variable (h : Front r N₀ s j y σ a) (room : 7 ≤ r) (load : 27 ≤ N₀)
include h room load

theorem junction_cutL : Junction r N₀ s j σ (lineP j y) a (line s j y) := by
  have f := front_line (r := r) h.at_time.1 load
  exact ⟨room, load, h.near, f.near,
    fun x hx ↦ (h.at_time.2 x hx).trans (f.at_time.2 x hx).symm, h.clear, f.clear⟩

theorem junction_cutR : Junction r N₀ s j (lineP j y) σ (line s j y) a := by
  have f := front_line (r := r) h.at_time.1 load
  exact ⟨room, load, f.near, h.near,
    fun x hx ↦ (f.at_time.2 x hx).trans (h.at_time.2 x hx).symm, f.clear, h.clear⟩

theorem texc_cutL (k : ℤ) : texc s (cutL s j y a) k = if k < j then texc s a k else 0 := by
  have J := junction_cutL h room load
  unfold cutL
  split_ifs with c
  · exact J.texc_lt c
  · rw [J.texc_ge (not_lt.1 c), texc_line h.at_time.1]

theorem texc_cutR (k : ℤ) : texc s (cutR s j y a) k = if k < j then 0 else texc s a k := by
  have J := junction_cutR h room load
  unfold cutR
  split_ifs with c
  · rw [J.texc_lt c, texc_line h.at_time.1]
  · exact J.texc_ge (not_lt.1 c)

theorem front_cutL (big : 4 * Real.sqrt N₀ + 10 < r) :
    ∃ σ', Front r N₀ s j y σ' (cutL s j y a) := by
  have J := junction_cutL h room load
  have f := front_line (r := r) h.at_time.1 load
  have K := J.joint h.tail f.tail
  refine ⟨_, ⟨J.near, J.tail h.tail f.tail, K.isInterface h.interface f.interface,
    K.oneGroup big h.group f.group, fun t ↦ by
      dsimp only
      split_ifs
      exacts [h.even t, f.even t]⟩, J.clear_junction, h.at_time.1, fun x hx ↦ ?_⟩
  unfold cutL
  rw [J.glue_left hx.le]
  exact h.at_time.2 x hx

theorem front_cutR (big : 4 * Real.sqrt N₀ + 10 < r) :
    ∃ σ', Front r N₀ s j y σ' (cutR s j y a) := by
  have J := junction_cutR h room load
  have f := front_line (r := r) h.at_time.1 load
  have K := J.joint f.tail h.tail
  refine ⟨_, ⟨J.near, J.tail f.tail h.tail, K.isInterface f.interface h.interface,
    K.oneGroup big f.group h.group, fun t ↦ by
      dsimp only
      split_ifs
      exacts [f.even t, h.even t]⟩, J.clear_junction, h.at_time.1, fun x hx ↦ ?_⟩
  unfold cutR
  rw [J.glue_right hx.ge]
  exact h.at_time.2 x hx

/-- Before `j` the left part is as clear as the field. -/
theorem clear_cutL {D : Finset (Finset (Cell 2))} {k : ℤ} (hk : k ≤ j) :
    Clear r N₀ s (cutL s j y a) D k ↔ Clear r N₀ s a D k :=
  (junction_cutL h room load).clear_iff_left hk

theorem clear_cutR {D : Finset (Finset (Cell 2))} {k : ℤ} (hk : j ≤ k) :
    Clear r N₀ s (cutR s j y a) D k ↔ Clear r N₀ s a D k :=
  (junction_cutR h room load).clear_iff_right hk

end ColdIsing.Stepped
