import GroupApproximation.SmoothCAT.Hadamard

/-!
# Small balls are Hadamard spaces, if exponential maps do not shrink distances

This file is about metric spaces only. Suppose that at each point `x` near `p₀` there is a map
`Ex x : T x → M` from a Euclidean space, which sends rays from `0` to shortest paths from `x`, which
does not shrink distances, and such that a new start at a point of a ray stays on that ray
(`HasExpMaps`). Then the ball `B(p₀, r)` satisfies the inequality of Stewart, and it is convex
(`HasExpMaps.isHadamard_ball`).

The point of the proof: let `m` lie between `x` and `y`. Look at the triangle from `m`, not from one
of its vertices. In `T m` the points `x`, `y` are opposite to each other, the distances from `m` are
exact, and the distances from the third point `z` to `x` and `y` are at least the Euclidean ones. So
Stewart's equality in `T m` gives the inequality.
-/

open Metric Set
open scoped RealInnerProductSpace

namespace SmoothCAT

section Euclidean

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]

/-- Stewart's equality for two points `-t w` and `(1 - t) w` on a line through `0`. -/
theorem stewart_line (ζ w : T) (t : ℝ) :
    (1 - t) * ‖ζ - -(t • w)‖ ^ 2 + t * ‖ζ - (1 - t) • w‖ ^ 2 =
      ‖ζ‖ ^ 2 + t * (1 - t) * ‖w‖ ^ 2 := by
  rw [sub_neg_eq_add, norm_add_sq_real, norm_sub_sq_real, inner_smul_right, inner_smul_right,
    norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

/-- Equality in the triangle inequality of a Euclidean space. -/
theorem eq_smul_of_norm {m v : T} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h1 : ‖m‖ = t * ‖v‖)
    (h2 : ‖m - v‖ ≤ (1 - t) * ‖v‖) : m = t • v := by
  have k := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [norm_sub_sq_real, h1] at k
  have k2 := mul_le_mul_of_nonneg_left k ht.1
  have e : ‖m - t • v‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, h1, mul_pow, mul_pow, Real.norm_eq_abs,
      sq_abs]
    nlinarith
  have e0 : ‖m - t • v‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm e (sq_nonneg _))
  exact sub_eq_zero.1 (norm_eq_zero.1 e0)

end Euclidean

/-- Exponential maps `Ex x : T x → M` at the points `x` of `B(p₀, 4 r)`, for vectors shorter than
`4 r`. -/
structure HasExpMaps {M : Type*} [MetricSpace M] (p₀ : M) (r : ℝ) (T : M → Type*)
    [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] (Ex : ∀ x, T x → M) :
    Prop where
  zero : ∀ x ∈ ball p₀ (4 * r), Ex x 0 = x
  /-- Rays from `0` go to paths of constant speed. -/
  radial : ∀ x ∈ ball p₀ (4 * r), ∀ v : T x, ‖v‖ < 4 * r → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
    dist (Ex x (s • v)) (Ex x (t • v)) ≤ (t - s) * ‖v‖
  /-- Distances do not shrink. -/
  expand : ∀ x ∈ ball p₀ (4 * r), ∀ v w : T x, ‖v‖ < 4 * r → ‖w‖ < 4 * r →
    ‖v - w‖ ≤ dist (Ex x v) (Ex x w)
  /-- Every near point is reached by a vector whose length is the distance. -/
  surj : ∀ x ∈ ball p₀ (4 * r), ∀ y, dist x y < 4 * r → ∃ v : T x, ‖v‖ = dist x y ∧ Ex x v = y
  /-- A new start at a point of a ray stays on the ray. -/
  restart : ∀ x ∈ ball p₀ (4 * r), ∀ v : T x, ‖v‖ < 4 * r → ∀ t ∈ Icc (0 : ℝ) 1,
    Ex x (t • v) ∈ ball p₀ (4 * r) → ∃ w : T (Ex x (t • v)), ‖w‖ = ‖v‖ ∧
      Ex (Ex x (t • v)) (-(t • w)) = x ∧ Ex (Ex x (t • v)) ((1 - t) • w) = Ex x v

namespace HasExpMaps

variable {M : Type*} [MetricSpace M] {p₀ : M} {r : ℝ} {T : M → Type*}
  [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)] {Ex : ∀ x, T x → M}

/-- The inequality of Stewart for three points of `B(p₀, r)`. -/
theorem stewart (h : HasExpMaps p₀ r T Ex) {x y z m : M} (hx : x ∈ ball p₀ r)
    (hy : y ∈ ball p₀ r) (hz : z ∈ ball p₀ r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h1 : dist x m = t * dist x y) (h2 : dist m y = (1 - t) * dist x y) :
    dist z m ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  have r0 : 0 < r := pos_of_mem_ball hx
  have sub : ball p₀ r ⊆ ball p₀ (4 * r) := ball_subset_ball (by linarith)
  have dxy : dist x y < 2 * r := by
    have := dist_triangle_right x y p₀
    rw [mem_ball] at hx hy
    linarith
  have d0 : 0 ≤ dist x y := dist_nonneg
  have tx : t * dist x y ≤ dist x y := mul_le_of_le_one_left d0 ht.2
  obtain ⟨v, nv, ev⟩ := h.surj x (sub hx) y (by linarith)
  obtain ⟨m', nm, em⟩ := h.surj x (sub hx) m (by linarith)
  have k := h.expand x (sub hx) m' v (by linarith) (by linarith)
  rw [em, ev, h2, ← nv] at k
  have e : m' = t • v := eq_smul_of_norm ht (by rw [nm, h1, nv]) k
  subst e
  subst em
  have hm : Ex x (t • v) ∈ ball p₀ (3 * r) := by
    have := dist_triangle_left (Ex x (t • v)) p₀ x
    rw [mem_ball] at hx ⊢
    linarith
  have hm4 : Ex x (t • v) ∈ ball p₀ (4 * r) := ball_subset_ball (by linarith) hm
  obtain ⟨w, nw, e1, e2⟩ := h.restart x (sub hx) v (by linarith) t ht hm4
  have dz : dist (Ex x (t • v)) z < 4 * r := by
    have := dist_triangle_right (Ex x (t • v)) z p₀
    rw [mem_ball] at hm hz
    linarith
  obtain ⟨ζ, nζ, eζ⟩ := h.surj _ hm4 z dz
  have wd : ‖w‖ = dist x y := nw.trans nv
  have n1 : ‖-(t • w)‖ < 4 * r := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, wd]
    linarith
  have n2 : ‖(1 - t) • w‖ < 4 * r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.2), wd]
    nlinarith [mul_nonneg ht.1 d0]
  have b1 := h.expand _ hm4 ζ (-(t • w)) (by rw [nζ]; exact dz) n1
  have b2 := h.expand _ hm4 ζ ((1 - t) • w) (by rw [nζ]; exact dz) n2
  rw [eζ, e1] at b1
  rw [eζ, e2, ev] at b2
  have c1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) b1 2)
    (sub_nonneg.2 ht.2)
  have c2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) b2 2) ht.1
  have s := stewart_line ζ w t
  rw [nζ, wd, dist_comm (Ex x (t • v)) z] at s
  linarith

/-- **A ball in which exponential maps do not shrink distances is a Hadamard space.** -/
theorem isHadamard_ball (h : HasExpMaps p₀ r T Ex) : IsHadamard (ball p₀ r) where
  seg := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ t ht
    have r0 : 0 < r := pos_of_mem_ball hx
    have sub : ball p₀ r ⊆ ball p₀ (4 * r) := ball_subset_ball (by linarith)
    have dxy : dist x y < 4 * r := by
      have := dist_triangle_right x y p₀
      rw [mem_ball] at hx hy
      linarith
    obtain ⟨v, nv, ev⟩ := h.surj x (sub hx) y dxy
    have a1 := h.radial x (sub hx) v (by rw [nv]; exact dxy) 0 t le_rfl ht.1 ht.2
    have a2 := h.radial x (sub hx) v (by rw [nv]; exact dxy) t 1 ht.1 ht.2 le_rfl
    rw [zero_smul, h.zero x (sub hx), sub_zero, nv] at a1
    rw [one_smul, ev, nv] at a2
    have a3 := dist_triangle x (Ex x (t • v)) y
    have e1 : dist x (Ex x (t • v)) = t * dist x y := by linarith
    have e2 : dist (Ex x (t • v)) y = (1 - t) * dist x y := by linarith
    have k := h.stewart hx hy (mem_ball_self r0) ht e1 e2
    have hm : Ex x (t • v) ∈ ball p₀ r := by
      rw [mem_ball'] at hx hy ⊢
      have x2 : dist p₀ x ^ 2 < r ^ 2 := pow_lt_pow_left₀ hx dist_nonneg two_ne_zero
      have y2 : dist p₀ y ^ 2 < r ^ 2 := pow_lt_pow_left₀ hy dist_nonneg two_ne_zero
      have c0 : 0 ≤ t * (1 - t) * dist x y ^ 2 :=
        mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
      have c1 : (1 - t) * dist p₀ x ^ 2 + t * dist p₀ y ^ 2 < r ^ 2 := by
        rcases ht.1.eq_or_lt with t0 | t0
        · rw [← t0]
          linarith
        · have b1 := mul_lt_mul_of_pos_left y2 t0
          have b2 := mul_le_mul_of_nonneg_left x2.le (sub_nonneg.2 ht.2)
          linarith
      exact lt_of_pow_lt_pow_left₀ 2 r0.le (by linarith)
    exact ⟨⟨Ex x (t • v), hm⟩, e1, e2⟩
  stewart := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨m, hm⟩ ⟨z, hz⟩ t ht h1 h2
    exact h.stewart hx hy hz ht h1 h2

end HasExpMaps

end SmoothCAT
