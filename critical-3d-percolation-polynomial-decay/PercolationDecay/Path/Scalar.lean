/-
Copyright (c) 2027 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The scalar inequality behind the exponent one third
-/

@[expose] public noncomputable section

namespace PercolationDecay

theorem cube_ratio {s x : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((1 + s - 2 * x * s) / (1 + s - x * s)) ^ 3 ≤ 1 - x + x * (1 - s) ^ 3 := by
  have hxs : x * s ≤ s := by nlinarith
  have hD : 0 < 1 + s - x * s := by linarith
  rw [div_pow, div_le_iff₀ (pow_pos hD 3)]
  set G : ℝ := (2 - s) * (1 + s) ^ 2 + (2 - s) * (1 + s) * (1 - 2 * s) * x
    - s * (3 - 3 * s + s ^ 2) * x ^ 2 with hG
  have hG0 : 0 ≤ (2 - s) * (1 + s) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hG1 : 0 ≤ 4 - 3 * s := by linarith
  have hc : 0 ≤ s * (3 - 3 * s + s ^ 2) :=
    mul_nonneg hs0 (by nlinarith [sq_nonneg s])
  have hGnn : 0 ≤ G := by
    have e : G = (1 - x) * ((2 - s) * (1 + s) ^ 2) + x * (4 - 3 * s)
        + s * (3 - 3 * s + s ^ 2) * (x * (1 - x)) := by rw [hG]; ring
    rw [e]
    have h1x : 0 ≤ 1 - x := by linarith
    exact add_nonneg (add_nonneg (mul_nonneg h1x hG0) (mul_nonneg hx0 hG1))
      (mul_nonneg hc (mul_nonneg hx0 h1x))
  have key : (1 - x + x * (1 - s) ^ 3) * (1 + s - x * s) ^ 3
      - (1 + s - 2 * x * s) ^ 3 = x * (1 - x) * s ^ 3 * G := by rw [hG]; ring
  have : 0 ≤ x * (1 - x) * s ^ 3 * G :=
    mul_nonneg (mul_nonneg (mul_nonneg hx0 (by linarith)) (pow_nonneg hs0 3)) hGnn
  linarith

theorem cube_mix {m u β x P₀ P₁ : ℝ} (hu0 : 0 ≤ u) (hum : u ≤ m) (hβ0 : 0 ≤ β)
    (hβ : β ≤ 1 / 2) (hub : 2 * β * m ≤ u) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (h0 : m ^ 3 ≤ P₀) (h1 : ((m - u) / (1 - β)) ^ 3 ≤ P₁) :
    ((m - x * u) / (1 - x * β)) ^ 3 ≤ (1 - x) * P₀ + x * P₁ := by
  have hm0 : 0 ≤ m := hu0.trans hum
  have h1β : 0 < 1 - β := by linarith
  have hxβ : x * β ≤ β := by nlinarith
  have h1xβ : 0 < 1 - x * β := by linarith
  have hP0 : 0 ≤ P₀ := (pow_nonneg hm0 3).trans h0
  have hP1 : 0 ≤ P₁ := (pow_nonneg (div_nonneg (by linarith) h1β.le) 3).trans h1
  have h1x : 0 ≤ 1 - x := by linarith
  rcases eq_or_lt_of_le hm0 with hm | hm
  · have hu : u = 0 := le_antisymm (hum.trans hm.ge) hu0
    rw [← hm, hu]
    simp only [mul_zero, sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact add_nonneg (mul_nonneg h1x hP0) (mul_nonneg hx0 hP1)
  set r := (m - u) / ((1 - β) * m) with hr
  have hden : 0 < (1 - β) * m := mul_pos h1β hm
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hden.le
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one hden]
    nlinarith
  set s := 1 - r with hs
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ 1 := by linarith
  have hmr : (1 - β) * m * r = m - u := by
    rw [hr]; field_simp
  have hu_eq : u = m - (1 - β) * m * (1 - s) := by
    rw [show 1 - s = r by rw [hs]; ring, hmr]; ring
  have hβs : β * (1 + s) ≤ s := by
    have hub' := hub
    rw [hu_eq] at hub'
    have : m * (β * (1 + s)) ≤ m * s := by nlinarith
    exact le_of_mul_le_mul_left this hm
  have hxs : x * s ≤ s := by nlinarith
  have hD : 0 < 1 + s - x * s := by linarith
  set Q := (1 + s - 2 * x * s) / (1 + s - x * s) with hQ
  have hM : (m - x * u) / (1 - x * β) ≤ m * Q := by
    rw [hQ, ← mul_div_assoc, div_le_div_iff₀ h1xβ hD]
    have key : m * (1 + s - 2 * x * s) * (1 - x * β) - (m - x * u) * (1 + s - x * s)
        = m * (x * s * (1 - x) * (s - β * (1 + s))) := by rw [hu_eq]; ring
    have : 0 ≤ m * (x * s * (1 - x) * (s - β * (1 + s))) :=
      mul_nonneg hm0 (mul_nonneg (mul_nonneg (mul_nonneg hx0 hs0) h1x) (by linarith))
    linarith
  have hM0 : 0 ≤ (m - x * u) / (1 - x * β) := by
    refine div_nonneg ?_ h1xβ.le
    nlinarith
  have hM1 : (m - u) / (1 - β) = m * (1 - s) := by
    rw [div_eq_iff h1β.ne', hu_eq]; ring
  calc ((m - x * u) / (1 - x * β)) ^ 3 ≤ (m * Q) ^ 3 := pow_le_pow_left₀ hM0 hM 3
    _ = m ^ 3 * Q ^ 3 := mul_pow _ _ _
    _ ≤ m ^ 3 * (1 - x + x * (1 - s) ^ 3) :=
        mul_le_mul_of_nonneg_left (cube_ratio hs0 hs1 hx0 hx1) (pow_nonneg hm0 3)
    _ = (1 - x) * m ^ 3 + x * ((m - u) / (1 - β)) ^ 3 := by rw [hM1]; ring
    _ ≤ (1 - x) * P₀ + x * P₁ :=
        add_le_add (mul_le_mul_of_nonneg_left h0 h1x) (mul_le_mul_of_nonneg_left h1 hx0)

end PercolationDecay
