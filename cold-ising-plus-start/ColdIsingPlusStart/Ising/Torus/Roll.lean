/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Torus.Defs

/-!
# From the lattice to the torus

* `roll v x`: the site of the torus that is reached from `v` by the steps `x`, for `x` in `ℤ^d`.
* `roll_single`: one more step leads to the other end of a bond.
* `roll_inj`: sites whose coordinates differ by less than `n` lead to different sites.
* `cube v r`: the box of radius `r` around the site `v`.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace ColdIsing.Torus

noncomputable section

variable {d n : ℕ}

/-! ## 1. Steps -/

/-- The site of the torus that is reached from `v` by the steps `x`. -/
def roll (v : Site d n) (x : Contours.Site d) : Site d n :=
  fun i ↦ v i + (x i : ZMod n)

theorem roll_apply (v : Site d n) (x : Contours.Site d) (i : Fin d) :
    roll v x i = v i + (x i : ZMod n) :=
  rfl

theorem roll_zero (v : Site d n) : roll v 0 = v := by
  funext i
  rw [roll_apply, Pi.zero_apply, Int.cast_zero, add_zero]

theorem roll_add (v : Site d n) (x y : Contours.Site d) : roll v (x + y) = roll (roll v x) y := by
  funext i
  rw [roll_apply, roll_apply, roll_apply, Pi.add_apply, Int.cast_add, add_assoc]

/-- A step in the direction `i` leads to the other end of a bond. -/
theorem roll_single (v : Site d n) (x : Contours.Site d) (i : Fin d) :
    roll v (x + (Pi.single i 1 : Contours.Site d)) = tip (roll v x, i) := by
  funext j
  have h : (((Pi.single i 1 : Contours.Site d) j : ℤ) : ZMod n) = (Pi.single i 1 : Site d n) j := by
    rw [Pi.single_apply, Pi.single_apply]
    split_ifs
    · exact Int.cast_one
    · exact Int.cast_zero
  rw [roll_add, roll_apply, h]
  rfl

/-- Two sites of the lattice whose coordinates differ by less than `n` lead to different sites. -/
theorem roll_inj {v : Site d n} {x y : Contours.Site d} (h : ∀ i, |x i - y i| < (n : ℤ))
    (e : roll v x = roll v y) : x = y := by
  funext i
  have h1 : v i + (x i : ZMod n) = v i + (y i : ZMod n) := congrFun e i
  have h2 : (n : ℤ) ∣ x i - y i :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (add_left_cancel h1).symm
  exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h2 (h i))

/-! ## 2. Boxes -/

theorem mem_box {r : ℕ} {x : Contours.Site d} :
    x ∈ box d r ↔ ∀ i, -(r : ℤ) ≤ x i ∧ x i ≤ (r : ℤ) := by
  unfold box
  rw [Fintype.mem_piFinset]
  exact forall_congr' fun _ ↦ mem_Icc

theorem box_mono {r s : ℕ} (h : r ≤ s) : box d r ⊆ box d s := by
  intro x hx
  refine mem_box.2 fun i ↦ ?_
  have h1 := mem_box.1 hx i
  omega

theorem card_box (d r : ℕ) : (box d r).card = (2 * r + 1) ^ d := by
  have h : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
  unfold box
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc, h]

theorem box_nonempty (d r : ℕ) : (box d r).Nonempty :=
  ⟨_, (centre d r).2⟩

/-- A box with a side of at most `n` sites goes one-to-one into the torus. -/
theorem roll_inj_box {v : Site d n} {r : ℕ} (hr : 2 * r + 1 ≤ n) {x y : Contours.Site d}
    (hx : x ∈ box d r) (hy : y ∈ box d r) (e : roll v x = roll v y) : x = y := by
  refine roll_inj (fun i ↦ ?_) e
  have h1 := mem_box.1 hx i
  have h2 := mem_box.1 hy i
  rw [abs_lt]
  omega

/-- The box of radius `r` around the site `v`. -/
def cube (v : Site d n) (r : ℕ) : Finset (Site d n) :=
  (box d r).image (roll v)

theorem mem_cube {v u : Site d n} {r : ℕ} : u ∈ cube v r ↔ ∃ x ∈ box d r, roll v x = u :=
  mem_image

theorem roll_mem_cube (v : Site d n) {r : ℕ} {x : Contours.Site d} (hx : x ∈ box d r) :
    roll v x ∈ cube v r :=
  mem_cube.2 ⟨x, hx, rfl⟩

theorem self_mem_cube (v : Site d n) (r : ℕ) : v ∈ cube v r :=
  mem_cube.2 ⟨0, (centre d r).2, roll_zero v⟩

theorem cube_mono (v : Site d n) {r s : ℕ} (h : r ≤ s) : cube v r ⊆ cube v s :=
  image_subset_image (box_mono h)

theorem card_cube (v : Site d n) {r : ℕ} (hr : 2 * r + 1 ≤ n) :
    (cube v r).card = (2 * r + 1) ^ d := by
  have h : Set.InjOn (roll v) (box d r : Set (Contours.Site d)) := fun _ hx _ hy e ↦
    roll_inj_box hr (mem_coe.1 hx) (mem_coe.1 hy) e
  exact (card_image_of_injOn h).trans (card_box d r)

/-- A sum over the cube, as a sum over the box. -/
theorem sum_cube (v : Site d n) {r : ℕ} (hr : 2 * r + 1 ≤ n) (F : Site d n → ℝ) :
    ∑ u ∈ cube v r, F u = ∑ x : box d r, F (roll v x) := by
  have h : Set.InjOn (roll v) (box d r : Set (Contours.Site d)) := fun _ hx _ hy e ↦
    roll_inj_box hr (mem_coe.1 hx) (mem_coe.1 hy) e
  exact (sum_image h).trans (sum_coe_sort (box d r) fun x ↦ F (roll v x)).symm

end

end ColdIsing.Torus
