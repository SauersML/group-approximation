/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.BlockEnvs

/-!
# The boxes of L10 for a normal block
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site)
open ColdIsing.Frame (Sizes)

variable {s : ℤ} {r N₀ : ℕ}

/-- A translated cube lies in a larger translated cube. -/
theorem cube_image_subset {K K₀ : ℕ} {z v : Cell 2} (h : ∀ i, |z i - v i| + K ≤ K₀) :
    (Groups.cube (0 : Cell 2) K).image (fun x ↦ x + z) ⊆
      (Groups.cube (0 : Cell 2) K₀).image fun x ↦ x + v := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
  refine mem_image.2 ⟨y + z - v, Groups.mem_cube.2 (Groups.gap_le_iff.2 fun i ↦ ?_),
    sub_add_cancel _ _⟩
  have g := Groups.gap_le_iff.1 (Groups.mem_cube.1 hy) i
  have a := h i
  have b := abs_le.1 (le_refl |z i - v i|)
  simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply] at g ⊢
  omega

/-- The mirror image of a centred cube moved to `w` is the cube moved to the mirror of `w`. -/
theorem image_mirrorCell_cube (K : ℕ) (w : Cell 2) :
    ((Groups.cube (0 : Cell 2) K).image fun x ↦ x + mirrorCell w).image mirrorCell =
      (Groups.cube (0 : Cell 2) K).image fun x ↦ x + w := by
  have neg : ∀ y ∈ Groups.cube (0 : Cell 2) K,
      (fun i ↦ -y i.rev) ∈ Groups.cube (0 : Cell 2) K := by
    intro y hy
    refine Groups.mem_cube.2 (Groups.gap_le_iff.2 fun i ↦ ?_)
    have g := Groups.gap_le_iff.1 (Groups.mem_cube.1 hy) i.rev
    simp only [Pi.zero_apply] at g ⊢
    omega
  have key : ∀ y : Cell 2, mirrorCell (y + mirrorCell w) = (fun i ↦ -y i.rev) + w := by
    intro y
    funext i
    simp only [mirrorCell_apply, Pi.add_apply, Fin.rev_rev]
    ring
  rw [image_image]
  ext x
  simp only [mem_image, Function.comp]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, neg y hy, (key y).symm⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨_, neg y hy, ?_⟩
    rw [key]
    funext i
    simp only [Pi.add_apply, Fin.rev_rev, neg_neg]

/-- **All the boxes L10 asks for** exist for a normal block, once the reference box is large. -/
theorem Block.boxes {B : Block r N₀ s} (h : B.Normal) {E : ℕ} (hE : B.exc + B.n ≤ E)
    {R : Finset (Cell 2)} {K K₀ H L M : ℕ} (z z₀ : Cell 2)
    (k1 : B.side E + |corner R 0| + |corner R 1| + 2 ≤ K₀)
    (k2 : B.side E + |corner (R.image mirrorCell) 0| +
      |corner (R.image mirrorCell) 1| + 2 ≤ K₀)
    (far1 : ∀ i, |z i - corner R i| + K ≤ K₀)
    (far2 : ∀ i, |z i - mirrorCell (corner (R.image mirrorCell)) i| + K ≤ K₀)
    (hH : 8 ≤ H) (room : Room H (2 * E + 5))
    (sizes₀ : Sizes 2 L H M ((Groups.cube (0 : Cell 2) K₀).image fun x ↦ x + z₀))
    (sizes₁ : Sizes 2 L H M ((Groups.cube (0 : Cell 2) K₀).image fun x ↦ x + corner R))
    (sizes₂ : Sizes 2 L H M ((Groups.cube (0 : Cell 2) K₀).image
      fun x ↦ x + mirrorCell (corner (R.image mirrorCell)))) :
    let Q₀ := (Groups.cube (0 : Cell 2) K₀).image fun x ↦ x + z₀
    let Q := (Groups.cube (0 : Cell 2) K).image fun x ↦ x + z
    let g := stepG 0 B.c₁ B.c₂
    Envs Q₀ H L M B.b R ∧
      (∃ Q₁ Rm', Env g Q₁ H L M Rm' (rest B.b) (family B.b) ∧ Room H (Rm' + 1) ∧
        Q ⊆ Q₁ ∧ Q₁.image (fun x ↦ x + -pin Q₀ R) = Q₀) ∧
      ∃ Q₂ Rm'', Env g Q₂ H L M Rm'' (rest B.b) (family B.b) ∧ Room H (Rm'' + 2) ∧ Q ⊆ Q₂ ∧
        Q₂.image mirrorCell = Q₀.image fun x ↦ x + pin Q₀ (R.image mirrorCell) := by
  intro Q₀ Q g
  have tall : 4 * (2 * E + 5) ≤ H := room.room
  have r4 : Room H (2 * E + 4) := ⟨by omega, by omega⟩
  have mid0 : mid Q₀ = z₀ := mid_cube z₀ K₀
  have move : ∀ c : Cell 2, Q₀.image (fun x ↦ x + (c - z₀)) =
      (Groups.cube (0 : Cell 2) K₀).image fun x ↦ x + c := by
    intro c
    change ((Groups.cube (0 : Cell 2) K₀).image fun x ↦ x + z₀).image _ = _
    rw [image_image]
    refine image_congr fun x _ ↦ ?_
    change x + z₀ + (c - z₀) = x + c
    abel
  refine ⟨B.envs h hE (by omega) (by omega) hH room z₀ sizes₀, ?_, ?_⟩
  · refine ⟨_, 2 * E + 3, B.env_at h hE (corner R) (by omega) hH r4 sizes₁,
      ⟨by omega, by omega⟩, cube_image_subset far1, ?_⟩
    change _ = (Groups.cube (0 : Cell 2) K₀).image fun x ↦ x + z₀
    rw [image_image]
    refine image_congr fun x _ ↦ ?_
    change x + corner R + -pin Q₀ R = x + z₀
    unfold pin
    rw [mid0]
    abel
  · obtain ⟨c, hc⟩ : ∃ c, c = corner (R.image mirrorCell) := ⟨_, rfl⟩
    rw [← hc] at k2 far2 sizes₂
    have w0 : |mirrorCell c 0| ≤ |c 1| + 1 := by
      rw [mirrorCell_apply, show (0 : Fin 2).rev = 1 from rfl]
      have := abs_sub (-c 1) 1
      rwa [abs_neg, abs_one] at this
    have w1 : |mirrorCell c 1| ≤ |c 0| + 1 := by
      rw [mirrorCell_apply, show (1 : Fin 2).rev = 0 from rfl]
      have := abs_sub (-c 0) 1
      rwa [abs_neg, abs_one] at this
    refine ⟨_, 2 * E + 3, B.env_at h hE (mirrorCell c) (by omega) hH r4 sizes₂,
      ⟨by omega, by omega⟩, cube_image_subset far2, ?_⟩
    rw [image_mirrorCell_cube]
    unfold pin
    rw [mid0, ← hc, move]

end ColdIsing.Stepped
