/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.FenceWalk

/-!
# How far one has to look (Lemma 2.1 of chapter 1)

The edges which meet a unit cell are decided by the points near the cell.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter
open ProximityRoutesKPZ.Grid ProximityRoutesKPZ.Linear ProximityRoutesKPZ.Good
open scoped ENNReal

namespace ProximityRoutesKPZ
namespace Cells

universe u

/-- The centre of the unit cell `q`. -/
noncomputable def xc (q : ℤ × ℤ) : ℂ := ⟨q.1 + 1 / 2, q.2 + 1 / 2⟩

/-- Every square of the grid of side `s` through the centre of the cell which meets the disc of
radius `20 s` holds a point. -/
def Occ (V : Set ℂ) (q : ℤ × ℤ) (s : ℝ) : Prop :=
  ∀ w ∈ ball (xc q) (20 * s), ∃ v ∈ V, idx s (v - xc q) = idx s (w - xc q)

variable {V V' : Set ℂ} {q : ℤ × ℤ} {s : ℝ} {E : Set ℂ → ℂ → ℂ → Prop}

lemma dist_of_idx_eq {s : ℝ} (hs : 0 < s) {v w z : ℂ} (e : idx s (v - z) = idx s (w - z)) :
    dist v w < 3 / 2 * s := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.fst e)
  have h2 := Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.snd e)
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs, Complex.sub_re, Complex.sub_re,
    sub_sub_sub_cancel_right] at h1
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs, Complex.sub_im, Complex.sub_im,
    sub_sub_sub_cancel_right] at h2
  have hsq : dist v w ^ 2 ≤ s ^ 2 + s ^ 2 := by
    rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im]
    have a := sq_le_sq' (abs_le.1 h1.le).1 (abs_le.1 h1.le).2
    have b := sq_le_sq' (abs_le.1 h2.le).1 (abs_le.1 h2.le).2
    nlinarith
  nlinarith [dist_nonneg (x := v) (y := w)]

lemma Occ.fill (h : Occ V q s) (hs : 0 < s) {w : ℂ} (hw : dist w (xc q) < 20 * s) :
    ∃ v ∈ V, dist v w < 3 / 2 * s := by
  obtain ⟨v, hv, e⟩ := h w (mem_ball.2 hw)
  exact ⟨v, hv, dist_of_idx_eq hs e⟩

/-- **Lemma 2.1 (a).** The edges which meet the cell are near it. -/
lemma Occ.near (h : Occ V q s) (hs : 10 ≤ s) (hE : IsNetworkRule E) {x y z : ℂ}
    (hxy : E V x y) (hz : z ∈ segment ℝ x y) (hzq : dist z (xc q) ≤ 1) :
    dist x (xc q) ≤ 7 * s ∧ dist y (xc q) ≤ 7 * s := by
  have hs0 : 0 < s := by linarith
  -- one end `a`, the other end `b`
  have key : ∀ a b : ℂ, (a = x ∧ b = y) ∨ (a = y ∧ b = x) → dist a (xc q) ≤ 7 * s := by
    intro a b hab
    by_contra hcon
    rw [not_le] at hcon
    have hza : 6 * s ≤ dist z a := by
      have := dist_triangle a z (xc q)
      rw [dist_comm a z] at this
      linarith
    have hzab : z ∈ segment ℝ a b := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hz, segment_symm ℝ b a ▸ hz]
    have hza0 : 0 < dist z a := by linarith
    set θ : ℝ := 3 * s / dist z a with hθ
    have θ0 : 0 ≤ θ := by positivity
    have θ1 : θ ≤ 1 := by
      rw [hθ, div_le_one hza0]
      linarith
    set u := AffineMap.lineMap z a θ with hu
    have hθd : θ * dist z a = 3 * s := by rw [hθ, div_mul_cancel₀ _ hza0.ne']
    have uz : dist u z = 3 * s := by
      rw [hu, dist_lineMap_left, Real.norm_of_nonneg θ0, hθd]
    have ua : dist u a = dist z a - 3 * s := by
      rw [hu, dist_lineMap_right, Real.norm_of_nonneg (by linarith), sub_mul, one_mul, hθd]
    have uza : u ∈ segment ℝ z a := by
      rw [segment_eq_image_lineMap]
      exact ⟨θ, ⟨θ0, θ1⟩, rfl⟩
    have uab : u ∈ segment ℝ a b :=
      (convex_segment a b).segment_subset hzab (left_mem_segment ℝ a b) uza
    have ub : 3 * s ≤ dist u b := by
      -- `u`, `z`, `b` are in this order on the line
      have h1 := dist_add_dist_of_mem_segment uab
      have h2 := dist_add_dist_of_mem_segment hzab
      have h3 := dist_add_dist_of_mem_segment uza
      rw [dist_comm a u, dist_comm a z] at *
      rw [dist_comm z u] at h3
      linarith [dist_nonneg (x := z) (y := b)]
    have useg : u ∈ segment ℝ x y := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [uab, segment_symm ℝ a b ▸ uab]
    have far : 3 * s ≤ dist u x ∧ 3 * s ≤ dist u y := by
      have fa : 3 * s ≤ dist u a := by rw [ua]; linarith
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨fa, ub⟩, ⟨ub, fa⟩]
    obtain ⟨c, hc, hdisj⟩ := Fence.empty_near hE hxy useg (by linarith) far.1 far.2
    have cq : dist c (xc q) < 20 * s := by
      have := dist_triangle4 c u z (xc q)
      linarith
    obtain ⟨v, hv, hvc⟩ := h.fill hs0 cq
    exact Set.disjoint_left.1 hdisj (mem_ball.2 (by linarith)) hv
  exact ⟨key x y (Or.inl ⟨rfl, rfl⟩), key y x (Or.inr ⟨rfl, rfl⟩)⟩

/-- **Lemma 2.1 (b).** The occupation is decided by the points within `22 s`. -/
lemma occ_iff_of_agree (hs : 0 < s) (hV : V ∩ ball (xc q) (22 * s) = V' ∩ ball (xc q) (22 * s)) :
    Occ V q s ↔ Occ V' q s := by
  have key : ∀ A B : Set ℂ, A ∩ ball (xc q) (22 * s) = B ∩ ball (xc q) (22 * s) →
      Occ A q s → Occ B q s := by
    intro A B e h w hw
    obtain ⟨v, hv, ev⟩ := h w hw
    refine ⟨v, (e ▸ ⟨hv, mem_ball.2 ?_⟩ : v ∈ B ∩ ball (xc q) (22 * s)).1, ev⟩
    have := dist_triangle v w (xc q)
    linarith [dist_of_idx_eq hs ev, mem_ball.1 hw]
  exact ⟨key V V' hV, key V' V hV.symm⟩

/-- **Lemma 2.1 (b).** So are the edges which meet the cell. -/
lemma adj_of_agree (hE : IsNetworkRule E) (hs : 10 ≤ s) (h : Occ V q s)
    (hV : V ∩ ball (xc q) (22 * s) = V' ∩ ball (xc q) (22 * s)) {x y z : ℂ} (hxy : E V x y)
    (hz : z ∈ segment ℝ x y) (hzq : dist z (xc q) ≤ 1) : E V' x y := by
  have hs0 : 0 < s := by linarith
  obtain ⟨nx, ny⟩ := h.near hs hE hxy hz hzq
  have same : ∀ v, dist v (xc q) < 22 * s → v ∈ V' → v ∈ V := fun v hv hv' =>
    (hV.symm ▸ ⟨hv', mem_ball.2 hv⟩ : v ∈ V ∩ ball (xc q) (22 * s)).1
  rcases hE with ⟨S, hS, rfl⟩ | rfl
  · refine ⟨hxy.1, Set.disjoint_left.2 fun v hv hv' => ?_⟩
    have lune := region_subset_lune hS hxy.1 hv
    have vx := mem_ball.1 lune.1
    have dxy : dist x y ≤ 14 * s := by
      have := dist_triangle x (xc q) y
      rw [dist_comm (xc q)] at this
      linarith
    refine Set.disjoint_left.1 hxy.2 hv (same v ?_ hv')
    have := dist_triangle v x (xc q)
    linarith
  · obtain ⟨hne, o, ρ, hox, hoy, hd⟩ := hxy
    refine ⟨hne, o, ρ, hox, hoy, ?_⟩
    have zo : dist z o ≤ ρ := by
      have hx : x ∈ closedBall o ρ := mem_closedBall.2 (by rw [dist_comm, hox])
      have hy : y ∈ closedBall o ρ := mem_closedBall.2 (by rw [dist_comm, hoy])
      exact mem_closedBall.1 ((convex_closedBall o ρ).segment_subset hx hy hz)
    have z3 : dist z o < 3 * s := by
      by_contra hcon
      rw [not_lt] at hcon
      have zo0 : 0 < dist z o := by linarith
      set θ : ℝ := 3 * s / dist z o with hθ
      have θ0 : 0 ≤ θ := by positivity
      have θ1 : θ ≤ 1 := by
        rw [hθ, div_le_one zo0]
        exact hcon
      set w := AffineMap.lineMap z o θ with hw
      have hθd : θ * dist z o = 3 * s := by rw [hθ, div_mul_cancel₀ _ zo0.ne']
      have wz : dist w z = 3 * s := by
        rw [hw, dist_lineMap_left, Real.norm_of_nonneg θ0, hθd]
      have wo : dist w o = dist z o - 3 * s := by
        rw [hw, dist_lineMap_right, Real.norm_of_nonneg (by linarith), sub_mul, one_mul, hθd]
      have wq : dist w (xc q) < 20 * s := by
        have := dist_triangle w z (xc q)
        linarith
      obtain ⟨v, hv, hvw⟩ := h.fill hs0 wq
      refine Set.disjoint_left.1 hd (mem_ball.2 ?_) hv
      have := dist_triangle v w o
      linarith
    have oq : dist o (xc q) < 3 * s + 1 := by
      have := dist_triangle o z (xc q)
      rw [dist_comm o z] at this
      linarith
    have ρ6 : ρ < 6 * s := by
      by_contra hcon
      rw [not_lt] at hcon
      obtain ⟨v, hv, hvo⟩ := h.fill hs0 (show dist o (xc q) < 20 * s by linarith)
      exact Set.disjoint_left.1 hd (mem_ball.2 (by linarith)) hv
    refine Set.disjoint_left.2 fun v hv hv' => Set.disjoint_left.1 hd hv (same v ?_ hv')
    have := dist_triangle v o (xc q)
    linarith [mem_ball.1 hv]

end Cells
end ProximityRoutesKPZ
