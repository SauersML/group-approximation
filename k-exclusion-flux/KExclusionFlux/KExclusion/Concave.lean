/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.RoundTwo

/-!
# The speed is strictly concave

`speed K u` is the mean rise of the height in a unit of time in the long run, for the straight
start of the slope `u`.  It is concave on `[0, K]` (`concaveOn_speed`).  A concave function that is
not strictly concave is straight on some interval (`le_chord`).  The middle half of this
interval keeps away from `0` and `K`, and there the two rounds lead to a contradiction
(`not_straight`).  So the speed is strictly concave on `[0, K]`, for every whole number `K`
(`strictConcaveOn_speed`).
-/

@[expose] public section

set_option autoImplicit false

namespace KExclusionFlux.KExclusion

/-! ### Concave functions of a real variable -/

variable {S : Set ℝ} {f : ℝ → ℝ} {x y w p : ℝ}

/-- Concavity for three points, without fractions. -/
theorem three_points (hf : ConcaveOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S) (hxp : x ≤ p) (hpy : p ≤ y) :
    (y - p) * f x + (p - x) * f y ≤ (y - x) * f p := by
  rcases (hxp.trans hpy).eq_or_lt with h | h
  · have h1 : p = x := le_antisymm (hpy.trans h.ge) hxp
    rw [h1, ← h, sub_self, zero_mul, add_zero]
  · have h1 : 0 < y - x := sub_pos.2 h
    have h2 := hf.2 hx hy (div_nonneg (sub_nonneg.2 hpy) h1.le)
      (div_nonneg (sub_nonneg.2 hxp) h1.le) (by
        rw [← add_div, div_eq_one_iff_eq h1.ne']
        ring)
    simp only [smul_eq_mul] at h2
    have h3 : (y - p) / (y - x) * x + (p - x) / (y - x) * y = p := by
      have h4 : (y - p) / (y - x) * x + (p - x) / (y - x) * y = p * (y - x) / (y - x) := by ring
      rw [h4, mul_div_cancel_right₀ _ h1.ne']
    rw [h3] at h2
    have h4 := mul_le_mul_of_nonneg_left h2 h1.le
    have h5 : (y - x) * ((y - p) / (y - x) * f x + (p - x) / (y - x) * f y) =
        ((y - p) * f x + (p - x) * f y) * ((y - x) / (y - x)) := by ring
    rw [h5, div_self h1.ne', mul_one] at h4
    exact h4

/-- **A concave function that touches a chord is straight.**  If the value at one inner point `w` is
not above the chord from `x` to `y`, then this holds for all points between. -/
theorem le_chord (hf : ConcaveOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S) (hxw : x < w) (hwy : w < y)
    (hw : (y - x) * f w ≤ (y - w) * f x + (w - x) * f y) (hxp : x ≤ p) (hpy : p ≤ y) :
    (y - x) * f p ≤ (y - p) * f x + (p - x) * f y := by
  have hS := hf.1.ordConnected
  have hp : p ∈ S := hS.out hx hy ⟨hxp, hpy⟩
  have hxy : 0 ≤ y - x := by linarith
  rcases le_total p w with h | h
  · have h1 := mul_le_mul_of_nonneg_left (three_points hf hp hy h hwy.le) hxy
    have h2 := mul_le_mul_of_nonneg_left hw (sub_nonneg.2 hpy)
    have h3 : (y - w) * ((y - x) * f p) ≤ (y - w) * ((y - p) * f x + (p - x) * f y) := by
      linarith
    exact le_of_mul_le_mul_left h3 (sub_pos.2 hwy)
  · have h1 := mul_le_mul_of_nonneg_left (three_points hf hx hp hxw.le h) hxy
    have h2 := mul_le_mul_of_nonneg_left hw (sub_nonneg.2 hxp)
    have h3 : (w - x) * ((y - x) * f p) ≤ (w - x) * ((y - p) * f x + (p - x) * f y) := by
      linarith
    exact le_of_mul_le_mul_left h3 (sub_pos.2 hxw)

/-- So the value in the middle of two points between `x` and `y` is at most the mean of the two
values. -/
theorem two_mul_le_of_chord (hf : ConcaveOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S) (hxw : x < w)
    (hwy : w < y) (hw : (y - x) * f w ≤ (y - w) * f x + (w - x) * f y) {e : ℝ} (he : 0 ≤ e)
    (h1 : x ≤ p - e) (h2 : p + e ≤ y) : 2 * f p ≤ f (p - e) + f (p + e) := by
  have h3 := le_chord hf hx hy hxw hwy hw (by linarith : x ≤ p) (by linarith)
  have h4 := three_points hf hx hy h1 (by linarith)
  have h5 := three_points hf hx hy (by linarith : x ≤ p + e) h2
  have h6 : (y - x) * (2 * f p) ≤ (y - x) * (f (p - e) + f (p + e)) := by linarith
  exact le_of_mul_le_mul_left h6 (by linarith)

/-! ### The speed -/

/-- The inequality for two different slopes, the smaller one first. -/
theorem speed_lt (K : ℕ) {u v : ℝ} (hu : u ∈ Set.Icc 0 (K : ℝ)) (hv : v ∈ Set.Icc 0 (K : ℝ))
    (huv : u < v) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * speed K u + b * speed K v < speed K (a * u + b * v) := by
  by_contra h
  have h0 := not_lt.1 h
  obtain ⟨w, hw⟩ : ∃ w, w = a * u + b * v := ⟨_, rfl⟩
  have hvu : 0 < v - u := sub_pos.2 huv
  have hb' : b = 1 - a := by linarith
  have h1 : v - w = a * (v - u) := by
    rw [hw, hb']
    ring
  have h2 : w - u = b * (v - u) := by
    rw [hw, hb']
    ring
  have h3 : 0 < v - w := by
    rw [h1]
    exact mul_pos ha hvu
  have h4 : 0 < w - u := by
    rw [h2]
    exact mul_pos hb hvu
  have h5 : (v - u) * speed K w ≤ (v - w) * speed K u + (w - u) * speed K v := by
    rw [h1, h2]
    rw [← hw] at h0
    have h6 := mul_le_mul_of_nonneg_left h0 hvu.le
    linarith
  -- the middle half of the interval
  refine not_straight K (d := (v - u) / 4) (c := (u + v) / 2) (L := (v - u) / 4) (by linarith)
    (by linarith) (by linarith [hu.1]) (by linarith [hv.2]) fun p e he hp ↦ ?_
  have h6 := abs_le.1 (le_refl |p - (u + v) / 2|)
  exact two_mul_le_of_chord concaveOn_speed hu hv (by linarith : u < w) (by linarith) h5 he
    (by linarith [h6.1]) (by linarith [h6.2])

/-- **The speed is strictly concave on `[0, K]`.** -/
theorem strictConcaveOn_speed (K : ℕ) : StrictConcaveOn ℝ (Set.Icc (0 : ℝ) K) (speed K) := by
  refine ⟨convex_Icc _ _, fun u hu v hv huv a b ha hb hab ↦ ?_⟩
  change a * speed K u + b * speed K v < speed K (a * u + b * v)
  rcases lt_or_gt_of_ne huv with h | h
  · exact speed_lt K hu hv h ha hb hab
  · have h1 := speed_lt K hv hu h hb ha (by linarith)
    rwa [add_comm (b * speed K v), add_comm (b * v)] at h1

end KExclusionFlux.KExclusion
