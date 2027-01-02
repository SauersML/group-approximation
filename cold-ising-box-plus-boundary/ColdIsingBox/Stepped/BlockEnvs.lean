/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.MirrorEnv
public import ColdIsingBox.Stepped.FieldDeco

/-!
# Environments of a normal block in a large cube (P7 L12)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)
open ColdIsing.Frame (Sizes)

variable {s : ℤ} {r N₀ : ℕ}

/-- The centre of a translated cube. -/
theorem mid_cube (z : Cell 2) (K : ℕ) :
    mid ((Groups.cube (0 : Cell 2) K).image fun x ↦ x + z) = z := by
  have mem : ∀ t : ℤ, -(K : ℤ) ≤ t → t ≤ K →
      (fun _ ↦ t) + z ∈ (Groups.cube (0 : Cell 2) K).image fun x ↦ x + z := by
    intro t t1 t2
    refine mem_image_of_mem (fun x : Cell 2 ↦ x + z)
      (Groups.mem_cube.2 (Groups.gap_le_iff.2 fun i ↦ ?_))
    simp only [Pi.zero_apply]
    omega
  have bound : ∀ y ∈ (Groups.cube (0 : Cell 2) K).image (fun x ↦ x + z), ∀ i,
      z i - K ≤ y i ∧ y i ≤ z i + K := by
    intro y hy i
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    have g := Groups.gap_le_iff.1 (Groups.mem_cube.1 hx) i
    simp only [Pi.zero_apply] at g
    rw [Pi.add_apply]
    omega
  have ne : ((Groups.cube (0 : Cell 2) K).image fun x ↦ x + z).Nonempty :=
    ⟨_, mem 0 (by omega) (by omega)⟩
  funext i
  unfold mid
  rw [dif_pos ne]
  have lo : (((Groups.cube (0 : Cell 2) K).image fun x ↦ x + z).image fun x ↦ x i).min'
      (ne.image _) = z i - K := by
    refine le_antisymm (min'_le _ _ (mem_image.2 ⟨_, mem (-K) le_rfl (by omega), ?_⟩))
      (le_min' _ _ _ fun y hy ↦ ?_)
    · rw [Pi.add_apply]
      ring
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hy
      exact (bound v hv i).1
  have hi : (((Groups.cube (0 : Cell 2) K).image fun x ↦ x + z).image fun x ↦ x i).max'
      (ne.image _) = z i + K := by
    refine le_antisymm (max'_le _ _ _ fun y hy ↦ ?_)
      (le_max' _ _ (mem_image.2 ⟨_, mem K (by omega) le_rfl, ?_⟩))
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hy
      exact (bound v hv i).2
    · rw [Pi.add_apply]
      ring
  rw [lo, hi]
  omega

/-- **A normal block has the environments of every nearby set**, in a large enough cube. -/
theorem Block.envs {B : Block r N₀ s} (h : B.Normal) {E : ℕ} (hE : B.exc + B.n ≤ E)
    {R : Finset (Cell 2)} {K H L M : ℕ}
    (k1 : B.side E + |corner R 0| + |corner R 1| + 1 ≤ K)
    (k2 : B.side E + |corner (R.image mirrorCell) 0| +
      |corner (R.image mirrorCell) 1| + 1 ≤ K)
    (hH : 8 ≤ H) (room : Room H (2 * E + 5)) (z : Cell 2)
    (sizes : Sizes 2 L H M ((Groups.cube (0 : Cell 2) K).image fun x ↦ x + z)) :
    Envs ((Groups.cube (0 : Cell 2) K).image fun x ↦ x + z) H L M B.b R := by
  have tall : 4 * (2 * E + 5) ≤ H := room.room
  constructor
  · have r3 : Room H (2 * E + 3) := ⟨by omega, by omega⟩
    have r4 : Room H (2 * E + 3 + 1) := ⟨by omega, by omega⟩
    have e : (fun x ↦ B.b (x + pin ((Groups.cube (0 : Cell 2) K).image fun x ↦ x + z) R)) =
        (tr z).map fun x ↦ B.b (x + corner R) := by
      funext x
      rw [tr_apply]
      unfold pin
      rw [mid_cube]
      exact congrArg B.b (by abel)
    rw [e]
    exact ⟨_, 2 * E + 3, B.env h hE (corner R) (by omega) hH le_rfl r3 z sizes, r4⟩
  · obtain ⟨c, hc⟩ : ∃ c, c = corner (R.image mirrorCell) := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : Cell 2, w = fun i ↦ -c i.rev := ⟨_, rfl⟩
    have w0 : w 0 = -c 1 := by
      rw [hw]
      rfl
    have w1 : w 1 = -c 0 := by
      rw [hw]
      rfl
    have e : (fun x ↦ mir.map B.b
          (x + pin ((Groups.cube (0 : Cell 2) K).image fun x ↦ x + z) (R.image mirrorCell))) =
        (tr z).map (mir.map fun x ↦ B.b (x + w)) := by
      funext x
      rw [tr_apply]
      unfold pin
      rw [mid_cube, ← hc]
      have key : mirrorCell (x + (c - z)) = mirrorCell (x - z) + w := by
        funext i
        rw [hw]
        change -(x + (c - z)) i.rev - 1 = (-(x - z) i.rev - 1) + -c i.rev
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
      change mirrorCol 1 (B.b (mirrorCell (x + (c - z)))) =
        mirrorCol 1 (B.b (mirrorCell (x - z) + w))
      rw [key]
    have r4 : Room H (2 * E + 4) := ⟨by omega, by omega⟩
    have r5 : Room H (2 * E + 4 + 1) := ⟨by omega, by omega⟩
    have bound : B.side E + |w 0| + |w 1| + 1 ≤ K := by
      rw [w0, w1, abs_neg, abs_neg, hc]
      omega
    rw [e]
    exact ⟨_, 2 * E + 4, B.env_mir h hE w bound hH le_rfl r4 z sizes, r5⟩

/-- **The environment of a normal block in a translated cube**, with the step of the block. -/
theorem Block.env_at {B : Block r N₀ s} (h : B.Normal) {E : ℕ} (hE : B.exc + B.n ≤ E)
    (w : Cell 2) {K H L M : ℕ} (hK : B.side E + |w 0| + |w 1| ≤ K) (hH : 8 ≤ H)
    (room : Room H (2 * E + 4))
    (sizes : Sizes 2 L H M ((Groups.cube (0 : Cell 2) K).image fun x ↦ x + w)) :
    Env (stepG 0 B.c₁ B.c₂) ((Groups.cube (0 : Cell 2) K).image fun x ↦ x + w) H L M (2 * E + 3)
      (rest B.b) (family B.b) := by
  have tall : 4 * (2 * E + 4) ≤ H := room.room
  have r3 : Room H (2 * E + 3) := ⟨by omega, by omega⟩
  have moved := B.env h hE w hK hH le_rfl r3 w sizes
  have g : (fun x ↦ stepG (-w 0) (B.c₁ - w 1) (B.c₂ - w 1) (x - w)) = stepG 0 B.c₁ B.c₂ := by
    funext x
    unfold stepG
    simp only [Pi.sub_apply]
    refine if_congr ?_ rfl rfl
    by_cases c : x 0 ≤ 0
    · rw [if_pos c, if_pos (by omega)]
      omega
    · rw [if_neg c, if_neg (by omega)]
      omega
  have back : (tr w).map (fun x ↦ B.b (x + w)) = B.b := by
    funext x
    rw [tr_apply, sub_add_cancel]
  rw [g, back] at moved
  exact moved

end ColdIsing.Stepped
