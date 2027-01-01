/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Chapter 3, §2: the old map near a contact is linear

The estimate (2.7). Near a contact the costs from the sources grow linearly in the direction of the
tail, and the costs to the right face decrease at the same rate.
-/

@[expose] public section

set_option autoImplicit false

open Complex

namespace ProximityRoutesKPZ
namespace Ch3

/-- The length of a vector with a small second coordinate. -/
lemma norm_le_flat (w : ℂ) {X : ℝ} (X0 : 0 < X) (e : w.re = X) :
    ‖w‖ ≤ X + w.im ^ 2 / (2 * X) := by
  have q : 0 ≤ w.im ^ 2 / (2 * X) := div_nonneg (sq_nonneg _) (by linarith)
  refine (pow_le_pow_iff_left₀ (norm_nonneg w) (by linarith) two_ne_zero).1 ?_
  rw [← normSq_eq_norm_sq, normSq_apply, e]
  have k : (X + w.im ^ 2 / (2 * X)) ^ 2
      = X * X + w.im * w.im + (w.im ^ 2 / (2 * X)) ^ 2 := by
    field_simp
    ring
  rw [k]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **(2.7)**, in the coordinates of the tail: the point `E` on the positive axis is on the tail,
`m` is a point of the route from the source, at the same distance `E`, and `w` is a point near the
centre. -/
lemma linear_flat {E h κ g τ Δ r V0 Vp Vx U Jx Jm d0p dm0 dmp dxp dmx : ℝ} {z0 m w : ℂ}
    (hΔ : Δ = g + 2 * κ + 3 * τ + 2 * h) (h0 : 0 ≤ h) (κ0 : 0 ≤ κ) (g0 : 0 ≤ g) (τ0 : 0 ≤ τ)
    (E0 : 0 < E) (small : 12 * Δ ≤ E) (z0h : ‖z0‖ ≤ h) (mE : ‖m‖ = E) (wE : ‖w‖ ≤ E / 3)
    (a0p : |d0p - ‖z0 - E‖| ≤ τ) (am0 : |dm0 - ‖m - z0‖| ≤ τ) (amp : |dmp - ‖m - E‖| ≤ τ)
    (axp : |dxp - ‖w - E‖| ≤ τ) (amx : |dmx - ‖m - w‖| ≤ τ)
    (vx : Vx ≤ dxp + Vp) (vp : Vp ≤ V0 - d0p + κ) (low : U ≤ Jx + Vx) (near : r + V0 ≤ U + g)
    (jm : Jm + dm0 ≤ r + κ) (jmp : U ≤ Jm + dmp + Vp) (jx : Jx ≤ Jm + dmx) (up : U ≤ r + V0) :
    |Jx - r - w.re| ≤ 2 * w.im ^ 2 / E + 10 * Δ ∧
      |Vx - V0 + w.re| ≤ 2 * w.im ^ 2 / E + 11 * Δ := by
  rw [abs_le] at a0p am0 amp axp amx
  have Δ0 : 0 ≤ Δ := by linarith
  have q0 : 0 ≤ w.im ^ 2 / E := div_nonneg (sq_nonneg _) E0.le
  have nE : ‖(E : ℂ)‖ = E := by rw [norm_real, Real.norm_of_nonneg E0.le]
  have wr := (abs_le.1 (abs_re_le_norm w))
  have wr2 : w.re ≤ E / 3 := wr.2.trans wE
  have wr1 : -(E / 3) ≤ w.re := (neg_le_neg wE).trans wr.1
  -- the tail
  have t0 : E - h ≤ ‖z0 - E‖ := by
    have := norm_sub_norm_le (E : ℂ) z0
    rw [norm_sub_rev, nE] at this
    linarith
  have t1 : ‖w - E‖ ≤ E - w.re + w.im ^ 2 / E := by
    have X0 : 0 < E - w.re := by linarith
    have k := norm_le_flat (E - w) X0 (by rw [sub_re, ofReal_re])
    rw [norm_sub_rev, sub_im, ofReal_im, zero_sub, neg_sq] at k
    have l : w.im ^ 2 / (2 * (E - w.re)) ≤ w.im ^ 2 / E :=
      div_le_div_of_nonneg_left (sq_nonneg _) E0 (by linarith)
    linarith
  have Vup : Vx ≤ V0 - w.re + w.im ^ 2 / E + h + 2 * τ + κ := by linarith [axp.2, a0p.1]
  -- the point on the route from the source
  have far : 2 * E - Δ ≤ ‖m - E‖ := by
    have k1 : dm0 + d0p ≤ dmp + g + 2 * κ := by linarith
    have k2 : E - h ≤ ‖m - z0‖ := by
      have := norm_sub_norm_le m z0
      linarith
    linarith [am0.1, a0p.1, amp.2]
  have sq_far : (2 * E - Δ) ^ 2 ≤ (m.re - E) ^ 2 + m.im ^ 2 := by
    have := pow_le_pow_left₀ (by linarith) far 2
    rw [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero] at this
    linarith
  have circ : m.re ^ 2 + m.im ^ 2 = E ^ 2 := by
    rw [← mE, ← normSq_eq_norm_sq, normSq_apply]
    ring
  have mre : m.re ≤ -E + 2 * Δ := by
    have k : 2 * E * m.re ≤ 2 * E * (-E + 2 * Δ) := by nlinarith [sq_nonneg Δ]
    exact le_of_mul_le_mul_left k (by linarith)
  have mre' : -E ≤ m.re := by
    have := (abs_le.1 (abs_re_le_norm m)).1
    rwa [mE] at this
  have mim : m.im ^ 2 ≤ 4 * E * Δ := by
    have k : (E - 2 * Δ) ^ 2 ≤ m.re ^ 2 := by
      have := pow_le_pow_left₀ (show 0 ≤ E - 2 * Δ by linarith)
        (show E - 2 * Δ ≤ -m.re by linarith) 2
      rwa [neg_sq] at this
    nlinarith [sq_nonneg Δ]
  have span : ‖m - w‖ ≤ E + w.re + 2 * (w.im ^ 2 / E) + 8 * Δ := by
    have X0 : 0 < w.re - m.re := by linarith
    have Xh : E / 2 ≤ w.re - m.re := by linarith
    have k := norm_le_flat (w - m) X0 (by rw [sub_re])
    rw [norm_sub_rev, sub_im] at k
    have l : (w.im - m.im) ^ 2 / (2 * (w.re - m.re)) ≤ (2 * w.im ^ 2 + 8 * E * Δ) / E := by
      have n : (w.im - m.im) ^ 2 ≤ 2 * w.im ^ 2 + 8 * E * Δ := by
        nlinarith [sq_nonneg (w.im + m.im)]
      have n0 : 0 ≤ 2 * w.im ^ 2 + 8 * E * Δ := le_trans (sq_nonneg _) n
      exact (div_le_div_of_nonneg_right n (by linarith)).trans
        (div_le_div_of_nonneg_left n0 E0 (by linarith))
    have e : (2 * w.im ^ 2 + 8 * E * Δ) / E = 2 * (w.im ^ 2 / E) + 8 * Δ := by
      field_simp
    linarith
  have m0 : E - h ≤ ‖m - z0‖ := by
    have := norm_sub_norm_le m z0
    linarith
  have Jup : Jx ≤ r + w.re + 2 * (w.im ^ 2 / E) + 10 * Δ := by linarith [am0.1, amx.2]
  have e : 2 * w.im ^ 2 / E = 2 * (w.im ^ 2 / E) := mul_div_assoc _ _ _
  rw [e]
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The coordinates of a point in the frame of the direction `e` at `p`. -/
noncomputable def frame (p e x : ℂ) : ℂ := (x - p) * (starRingEnd ℂ) e

lemma norm_frame_sub {p e : ℂ} (he : ‖e‖ = 1) (x y : ℂ) :
    ‖frame p e x - frame p e y‖ = ‖x - y‖ := by
  unfold frame
  rw [← sub_mul, norm_mul, norm_conj, he, mul_one, sub_sub_sub_cancel_right]

lemma norm_frame {p e : ℂ} (he : ‖e‖ = 1) (x : ℂ) : ‖frame p e x‖ = ‖x - p‖ := by
  unfold frame
  rw [norm_mul, norm_conj, he, mul_one]

/-- **(2.7)**. The point `xp` is on the tail of `x0` and `xm` on a shortest route from a source, both
at the distance `E` from `p`. -/
lemma linear_near {E h κ g τ Δ r V0 Vp Vx U Jx Jm d0p dm0 dmp dxp dmx : ℝ} {p x0 xp xm x : ℂ}
    (hΔ : Δ = g + 2 * κ + 3 * τ + 2 * h) (h0 : 0 ≤ h) (κ0 : 0 ≤ κ) (g0 : 0 ≤ g) (τ0 : 0 ≤ τ)
    (E0 : 0 < E) (small : 12 * Δ ≤ E) (x0h : ‖x0 - p‖ ≤ h) (xpE : ‖xp - p‖ = E)
    (xmE : ‖xm - p‖ = E) (xE : ‖x - p‖ ≤ E / 3)
    (a0p : |d0p - ‖x0 - xp‖| ≤ τ) (am0 : |dm0 - ‖xm - x0‖| ≤ τ) (amp : |dmp - ‖xm - xp‖| ≤ τ)
    (axp : |dxp - ‖x - xp‖| ≤ τ) (amx : |dmx - ‖xm - x‖| ≤ τ)
    (vx : Vx ≤ dxp + Vp) (vp : Vp ≤ V0 - d0p + κ) (low : U ≤ Jx + Vx) (near : r + V0 ≤ U + g)
    (jm : Jm + dm0 ≤ r + κ) (jmp : U ≤ Jm + dmp + Vp) (jx : Jx ≤ Jm + dmx) (up : U ≤ r + V0) :
    let e : ℂ := (xp - p) / (E : ℂ)
    |Jx - r - (frame p e x).re| ≤ 2 * (frame p e x).im ^ 2 / E + 10 * Δ ∧
      |Vx - V0 + (frame p e x).re| ≤ 2 * (frame p e x).im ^ 2 / E + 11 * Δ := by
  intro e
  have he : ‖e‖ = 1 := by
    change ‖(xp - p) / (E : ℂ)‖ = 1
    rw [norm_div, xpE, norm_real, Real.norm_of_nonneg E0.le, div_self E0.ne']
  have axis : frame p e xp = (E : ℂ) := by
    have E0' : (E : ℂ) ≠ 0 := ofReal_ne_zero.2 E0.ne'
    have k : (xp - p) = e * E := (div_mul_cancel₀ _ E0').symm
    unfold frame
    rw [k, mul_right_comm, mul_conj, normSq_eq_norm_sq, he]
    simp
  have iso := norm_frame_sub (p := p) he
  refine linear_flat (z0 := frame p e x0) (m := frame p e xm) (w := frame p e x) hΔ h0 κ0 g0 τ0 E0
    small ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ vx vp low near jm jmp jx up
  · rwa [norm_frame he]
  · rwa [norm_frame he]
  · rwa [norm_frame he]
  · rwa [← axis, iso]
  · rwa [iso]
  · rwa [← axis, iso]
  · rwa [← axis, iso]
  · rwa [iso]

end Ch3
end ProximityRoutesKPZ
