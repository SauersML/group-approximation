/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.SurfaceGroup.FreeAction

/-!
# The group of a circle is malnormal

If a conjugate of a nontrivial power of `circleGen n` is a power of `circleGen n`, then the
conjugating element is a power of `circleGen n` (`circle_malnormal`).

The proof uses the function `dst z w = |z - w|² / (im z * im w)`, which Moebius maps keep. For a map
`γ` that fixes the two ends of a half circle, `dst z (γ z)` is smallest on the half circle, and only
there (`Moves.dst_eq`).
-/

@[expose] public section

set_option autoImplicit false

namespace LochNessFiniteQuotients.PingPong

open Set

/-- A function of the hyperbolic distance. -/
noncomputable def dst (z w : Plane) : ℝ :=
  ((z.1.1 - w.1.1) ^ 2 + (z.1.2 - w.1.2) ^ 2) / (z.1.2 * w.1.2)

theorem dst_aux {a b c d u v U V M u' v' U' V' M' : ℝ} (h : a * d - b * c = 1)
    (hM : M = (c * u + d) ^ 2 + (c * v) ^ 2) (hM0 : M ≠ 0)
    (hU : U * M = (a * u + b) * (c * u + d) + a * c * v ^ 2) (hV : V * M = v)
    (hM' : M' = (c * u' + d) ^ 2 + (c * v') ^ 2) (hM0' : M' ≠ 0)
    (hU' : U' * M' = (a * u' + b) * (c * u' + d) + a * c * v' ^ 2) (hV' : V' * M' = v') :
    ((U - U') ^ 2 + (V - V') ^ 2) * (M * M') = (u - u') ^ 2 + (v - v') ^ 2 := by
  have k1 : (U - U') * (M * M') = (u - u') * ((c * u + d) * (c * u' + d) - c * c * v * v') +
      (v - v') * (c * v * (c * u' + d) + c * v' * (c * u + d)) := by
    have e : (U - U') * (M * M') = U * M * M' - U' * M' * M := by ring
    rw [e, hU, hU', hM, hM']
    linear_combination ((u - u') * ((c * u + d) * (c * u' + d) - c * c * v * v') +
      (v - v') * (c * v * (c * u' + d) + c * v' * (c * u + d))) * h
  have k2 : (V - V') * (M * M') = (v - v') * ((c * u + d) * (c * u' + d) - c * c * v * v') -
      (u - u') * (c * v * (c * u' + d) + c * v' * (c * u + d)) := by
    have e : (V - V') * (M * M') = V * M * M' - V' * M' * M := by ring
    rw [e, hV, hV', hM, hM']
    ring
  apply mul_right_cancel₀ (mul_ne_zero hM0 hM0')
  have l : ((U - U') ^ 2 + (V - V') ^ 2) * (M * M') * (M * M') =
      ((U - U') * (M * M')) ^ 2 + ((V - V') * (M * M')) ^ 2 := by ring
  rw [l, k1, k2, hM, hM']
  ring

/-- Moebius maps keep `dst`. -/
theorem IsMob.dst_apply {γ : Plane ≃ₜ Plane} {a b c d : ℝ} (h : IsMob γ a b c d) (z w : Plane) :
    dst (γ z) (γ w) = dst z w := by
  have m := den_pos h.det z.1.1 z.2
  have m' := den_pos h.det w.1.1 w.2
  have e := dst_aux h.det rfl m.ne' (h.re z) (h.im z) rfl m'.ne' (h.re w) (h.im w)
  have e' : (γ z).1.2 * (γ w).1.2 * (((c * z.1.1 + d) ^ 2 + (c * z.1.2) ^ 2) *
      ((c * w.1.1 + d) ^ 2 + (c * w.1.2) ^ 2)) = z.1.2 * w.1.2 := by
    rw [mul_mul_mul_comm, h.im z, h.im w]
  unfold dst
  rw [← e, ← e', mul_div_mul_right _ _ (mul_pos m m').ne']

theorem moves_aux {x y u v u' v' α β : ℝ} (h1 : α * β = 1)
    (hP : ((u' - x) * (u' - x) + v' ^ 2) * (α * α) * v = ((u - x) * (u - x) + v ^ 2) * v')
    (hQ : ((u' - y) * (u' - y) + v' ^ 2) * (β * β) * v = ((u - y) * (u - y) + v ^ 2) * v')
    (hS : ((u' - x) * (u' - y) + v' ^ 2) * (α * β) * v = ((u - x) * (u - y) + v ^ 2) * v') :
    (x - y) ^ 2 * ((u - u') ^ 2 + (v - v') ^ 2 + 2 * (v * v')) * v =
      v' * (((u - x) * (u - y) + v ^ 2) ^ 2 * (α - β) ^ 2 + (x - y) ^ 2 * v ^ 2 *
        (α ^ 2 + β ^ 2)) := by
  have h2 : α ^ 2 * β ^ 2 = 1 := by linear_combination (α * β + 1) * h1
  have p1 : ((u' - x) * (u' - x) + v' ^ 2) * v = ((u - x) * (u - x) + v ^ 2) * v' * β ^ 2 := by
    rw [← hP]
    linear_combination (-((u' - x) * (u' - x) + v' ^ 2) * v) * h2
  have q1 : ((u' - y) * (u' - y) + v' ^ 2) * v = ((u - y) * (u - y) + v ^ 2) * v' * α ^ 2 := by
    rw [← hQ]
    linear_combination (-((u' - y) * (u' - y) + v' ^ 2) * v) * h2
  have s1 : ((u' - x) * (u' - y) + v' ^ 2) * v = ((u - x) * (u - y) + v ^ 2) * v' := by
    rw [← hS, h1, mul_one]
  linear_combination ((u - x) * (u - x) + v ^ 2) * q1 + ((u - y) * (u - y) + v ^ 2) * p1 -
    2 * ((u - x) * (u - y) + v ^ 2) * s1 + 2 * v' * ((u - x) * (u - y) + v ^ 2) ^ 2 * h1

/-- **The displacement** of a map that fixes the ends `x` and `y`. -/
theorem Moves.dst_eq {g : Plane ≃ₜ Plane} {x y α β : ℝ} (h : Moves g x y x y α β) (h1 : α * β = 1)
    (z : Plane) : (x - y) ^ 2 * (dst z (g z) + 2) =
      (side x y z / z.1.2) ^ 2 * (α - β) ^ 2 + (x - y) ^ 2 * (α ^ 2 + β ^ 2) := by
  have hv := z.2
  have hv' := (g z).2
  have mul_out : ∀ {A B p : ℝ},
    A * p * (z.1.2 / (g z).1.2) = B → A * p * z.1.2 = B * (g z).1.2 := by
    intro A B p e
    rw [← e, mul_assoc (A * p), div_mul_cancel₀ _ hv'.ne']
  have key := moves_aux h1 (mul_out (h.first z)) (mul_out (h.second z)) (mul_out (h.mixed z))
  have eD : dst z (g z) * (z.1.2 * (g z).1.2) =
      (z.1.1 - (g z).1.1) ^ 2 + (z.1.2 - (g z).1.2) ^ 2 := div_mul_cancel₀ _ (mul_pos hv hv').ne'
  have eS : side x y z / z.1.2 * z.1.2 = (z.1.1 - x) * (z.1.1 - y) + z.1.2 ^ 2 :=
    div_mul_cancel₀ _ hv.ne'
  apply mul_right_cancel₀ (mul_pos (mul_pos hv hv) hv').ne'
  generalize dst z (g z) = D at eD ⊢
  generalize side x y z / z.1.2 = s at eS ⊢
  linear_combination key + (x - y) ^ 2 * z.1.2 * eD -
    (g z).1.2 * (α - β) ^ 2 * (s * z.1.2 + ((z.1.1 - x) * (z.1.1 - y) + z.1.2 ^ 2)) * eS

/-! ### Powers -/

theorem Moves.inv {g : Plane ≃ₜ Plane} {x y α β : ℝ} (h : Moves g x y x y α β) (hα : α ≠ 0)
    (hβ : β ≠ 0) : Moves g⁻¹ x y x y α⁻¹ β⁻¹ := by
  have key : ∀ {s t p q : ℝ}, p ≠ 0 → q ≠ 0 →
      (∀ z, side s t (g z) * (p * q) * (z.1.2 / (g z).1.2) = side s t z) →
      ∀ z, side s t (g⁻¹ z) * (p⁻¹ * q⁻¹) * (z.1.2 / (g⁻¹ z).1.2) = side s t z := by
    intro s t p q hp hq H z
    have e := H (g⁻¹ z)
    have e1 : g (g⁻¹ z) = z := g.apply_symm_apply z
    rw [e1] at e
    have e2 : (g⁻¹ z).1.2 / z.1.2 * (z.1.2 / (g⁻¹ z).1.2) = 1 := by
      rw [div_mul_div_comm, mul_comm (g⁻¹ z).1.2, div_self (mul_pos z.2 (g⁻¹ z).2).ne']
    have e3 : p * p⁻¹ = 1 := mul_inv_cancel₀ hp
    have e4 : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
    rw [← e]
    generalize (g⁻¹ z).1.2 / z.1.2 = r at e2 ⊢
    generalize z.1.2 / (g⁻¹ z).1.2 = r' at e2 ⊢
    linear_combination (side s t z * (p * p⁻¹) * (q * q⁻¹)) * e2 +
      (side s t z * (q * q⁻¹)) * e3 + side s t z * e4
  exact ⟨key hα hα h.first, key hβ hβ h.second, key hα hβ h.mixed⟩

theorem Moves.zpow {g : Plane ≃ₜ Plane} {x y α β : ℝ} (h : Moves g x y x y α β) (hα : α ≠ 0)
    (hβ : β ≠ 0) (t : ℤ) : Moves (g ^ t) x y x y (α ^ t) (β ^ t) := by
  induction t using Int.induction_on with
  | zero =>
    rw [zpow_zero, zpow_zero, zpow_zero]
    exact Moves.one x y
  | succ t ih =>
    rw [zpow_add_one, zpow_add_one₀ hα, zpow_add_one₀ hβ]
    exact ih.comp h
  | pred t ih =>
    rw [zpow_sub_one, zpow_sub_one₀ hα, zpow_sub_one₀ hβ]
    exact ih.comp (h.inv hα hβ)

/-! ### Conjugate powers -/

/-- If `g` conjugates a nontrivial power of `c` to a power of `c`, then it keeps the half circle
between the fixed ends of `c`. -/
theorem side_eq_zero_of_conj {c g : Plane ≃ₜ Plane} {x y α β p q r s : ℝ} (h : Moves c x y x y α β)
    (h1 : α * β = 1) (hβ : 0 < β) (hα : 1 < α) (_ : x ≠ y) (hg : IsMob g p q r s) {i j : ℤ}
    (hi : i ≠ 0) (e : c ^ i * g = g * c ^ j) {z : Plane} (hz : side x y z = 0) :
    side x y (g z) = 0 := by
  have hα0 : 0 < α := one_pos.trans hα
  have m := fun t : ℤ => h.zpow hα0.ne' hβ.ne' t
  have m1 : ∀ t : ℤ, α ^ t * β ^ t = 1 := fun t => by rw [← mul_zpow, h1, one_zpow]
  have e' : ∀ w, (c ^ i) (g w) = g ((c ^ j) w) := fun w => DFunLike.congr_fun e w
  -- the point `g z`
  have d1 := (m i).dst_eq (m1 i) (g z)
  rw [e', hg.dst_apply, (m j).dst_eq (m1 j) z, hz, zero_div] at d1
  -- the point `g⁻¹ z`
  have d2 := (m j).dst_eq (m1 j) (g⁻¹ z)
  have e1 : g (g⁻¹ z) = z := g.apply_symm_apply z
  rw [← hg.dst_apply, ← e', e1, (m i).dst_eq (m1 i) z, hz, zero_div] at d2
  have h2 : (side x y (g z) / (g z).1.2) ^ 2 * (α ^ i - β ^ i) ^ 2 = 0 := by
    have p1 := mul_nonneg (sq_nonneg (side x y (g z) / (g z).1.2)) (sq_nonneg (α ^ i - β ^ i))
    have p2 := mul_nonneg (sq_nonneg (side x y (g⁻¹ z) / (g⁻¹ z).1.2)) (sq_nonneg (α ^ j - β ^ j))
    linarith
  have h3 : α ^ i - β ^ i ≠ 0 := by
    intro h4
    have h5 := congrArg Real.log (sub_eq_zero.1 h4)
    rw [Real.log_zpow, Real.log_zpow] at h5
    have h6 : Real.log α = Real.log β := mul_left_cancel₀ (Int.cast_ne_zero.2 hi) h5
    have h7 : β < 1 := by
      by_contra h8
      have h9 := mul_le_mul_of_nonneg_left (not_lt.1 h8) hα0.le
      rw [h1, mul_one] at h9
      linarith
    linarith [Real.log_pos hα, Real.log_neg hβ h7]
  have h4 := (mul_eq_zero.1 h2).resolve_right (pow_ne_zero 2 h3)
  have h5 := pow_eq_zero_iff two_ne_zero |>.1 h4
  exact (div_eq_zero_iff.1 h5).resolve_right (g z).2.ne'

/-- **The group of a circle is malnormal.** -/
theorem circle_malnormal {n : ℕ} (hn : 1 ≤ n) {g : surfaceGroup} {i j : ℤ} (hi : i ≠ 0)
    (h : g⁻¹ * circleGen n ^ i * g = circleGen n ^ j) : g ∈ Subgroup.zpowers (circleGen n) := by
  obtain ⟨q0, q1, -⟩ := shift_spec hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have p0 : 0 < 4 * n + 4 - shift n := by linarith
  obtain ⟨-, b2, b3, -⟩ := axis_bounds hn
  have h1 : (4 * n + 4 - shift n) / shift n * (shift n / (4 * n + 4 - shift n)) = 1 := by
    rw [div_mul_div_comm, mul_comm (shift n), div_self (mul_pos p0 q0).ne']
  have pw : ∀ t : ℤ, (circleGen n ^ t).1 = axisElt n ^ (2 * t) := by
    intro t
    have e1 : (circleGen n ^ t).1 = (axisElt n * axisElt n) ^ t := rfl
    rw [e1, zpow_mul, zpow_two]
  have e : axisElt n ^ (2 * i) * g.1 = g.1 * axisElt n ^ (2 * j) := by
    rw [← pw, ← pw]
    have e1 : circleGen n ^ i * g = g * circleGen n ^ j := by
      rw [← h, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    exact congrArg Subtype.val e1
  obtain ⟨a, b, c, d, hg⟩ := isIntegral_of_mem g.2
  -- a point of the axis
  obtain ⟨χ, -, -, hχ⟩ := exists_line hn
  have hz : χ.symm 0 ∈ arc n 0 :=
    (hχ (χ.symm 0)).2.2.1 (congrArg Prod.snd (χ.apply_symm_apply 0))
  have h2 := side_eq_zero_of_conj (axisElt_moves hn) h1 (div_pos q0 p0)
    ((one_lt_div q0).2 (by linarith)) (by linarith : rgt n 0 < lft n 0).ne hg (by omega) e
    (mem_axis_iff.1 hz)
  by_contra h3
  refine axis_disjoint hn g.2 ?_ hz (mem_axis_iff.2 h2)
  rintro ⟨t, ht⟩
  exact h3 ⟨t, Subtype.ext ht⟩

end LochNessFiniteQuotients.PingPong
