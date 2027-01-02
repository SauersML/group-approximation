/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.MirrorEnv
public import ColdIsingBox.Stepped.FieldDeco
public import ColdIsingBox.Stepped.EnvShift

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

/-- **A normal block has the environments of every nearby set**, in a large enough cube. -/
theorem Block.envs {B : Block r N₀ s} (h : B.Normal) {E : ℕ} (hE : B.exc + B.n ≤ E)
    {R : Finset (Cell 2)} {K H L M : ℕ}
    (k1 : B.side E + |corner R 0| + |corner R 1| + 1 ≤ K)
    (k2 : B.side E + |corner (R.image mirrorCell) 0| +
      |corner (R.image mirrorCell) 1| + 1 ≤ K)
    (hH : 8 ≤ H) (room : Room H (2 * E + 5))
    (sizes : Sizes 2 L H M (Groups.cube (0 : Cell 2) K)) :
    Envs (Groups.cube (0 : Cell 2) K) H L M B.b R := by
  have tall : 4 * (2 * E + 5) ≤ H := room.room
  constructor
  · have r3 : Room H (2 * E + 3) := ⟨by omega, by omega⟩
    have r4 : Room H (2 * E + 3 + 1) := ⟨by omega, by omega⟩
    exact ⟨_, 2 * E + 3, B.env h hE (corner R) (by omega) hH le_rfl r3 sizes, r4⟩
  · obtain ⟨c, hc⟩ : ∃ c, c = corner (R.image mirrorCell) := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : Cell 2, w = fun i ↦ -c i.rev := ⟨_, rfl⟩
    have w0 : w 0 = -c 1 := by
      rw [hw]
      rfl
    have w1 : w 1 = -c 0 := by
      rw [hw]
      rfl
    have e : (fun x ↦ mir.map B.b (x + c)) = mir.map fun x ↦ B.b (x + w) := by
      funext x
      have key : mirrorCell (x + c) = mirrorCell x + w := by
        funext i
        rw [hw]
        change -(x + c) i.rev - 1 = (-x i.rev - 1) + -c i.rev
        rw [Pi.add_apply]
        ring
      change mirrorCol 1 (B.b (mirrorCell (x + c))) = mirrorCol 1 (B.b (mirrorCell x + w))
      rw [key]
    have r4 : Room H (2 * E + 4) := ⟨by omega, by omega⟩
    have r5 : Room H (2 * E + 4 + 1) := ⟨by omega, by omega⟩
    have bound : B.side E + |w 0| + |w 1| + 1 ≤ K := by
      rw [w0, w1, abs_neg, abs_neg, hc]
      omega
    rw [← hc, e]
    exact ⟨_, 2 * E + 4, B.env_mir h hE w bound hH le_rfl r4 sizes, r5⟩

/-- **The environment of a normal block in a translated cube**, with the step of the block. -/
theorem Block.env_at {B : Block r N₀ s} (h : B.Normal) {E : ℕ} (hE : B.exc + B.n ≤ E)
    (w : Cell 2) {K H L M : ℕ} (hK : B.side E + |w 0| + |w 1| ≤ K) (hH : 8 ≤ H)
    (room : Room H (2 * E + 4)) (sizes : Sizes 2 L H M (Groups.cube (0 : Cell 2) K))
    (sizes' : Sizes 2 L H M ((Groups.cube (0 : Cell 2) K).image fun x ↦ x + w)) :
    Env (stepG 0 B.c₁ B.c₂) ((Groups.cube (0 : Cell 2) K).image fun x ↦ x + w) H L M (2 * E + 3)
      (rest B.b) (family B.b) := by
  have tall : 4 * (2 * E + 4) ≤ H := room.room
  have r3 : Room H (2 * E + 3) := ⟨by omega, by omega⟩
  have moved := env_shift w le_rfl (B.env h hE w hK hH le_rfl r3 sizes) sizes'
  have e : (fun x ↦ B.b (x + w)) = (tr (-w)).map B.b := by
    funext x
    rw [tr_apply, sub_neg_eq_add]
  have good := B.good
  obtain ⟨t1, t2⟩ := family_tr (w := -w) good.near good.few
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
  have back : ∀ a : Cell 2 → Col, (tr w).map ((tr (-w)).map a) = a := fun a ↦ by
    funext x
    rw [tr_apply, tr_apply, sub_neg_eq_add, sub_add_cancel]
  have base : (tr w).map (rest fun x ↦ B.b (x + w)) = rest B.b := by
    rw [e, t1, back]
  have walls : (family fun x ↦ B.b (x + w)).image (tr w).map = family B.b := by
    rw [e, t2, image_image]
    conv_rhs => rw [← image_id (s := family B.b)]
    exact image_congr fun a _ ↦ back a
  rw [g, base, walls] at moved
  exact moved

end ColdIsing.Stepped
