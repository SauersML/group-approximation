/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Interlace.Ends

/-!
# Parabolic maps do not cross an axis

Let `N` be a matrix with `tr N ^ 2 = 4` that is not `1` or `-1`. Then `N = ε * (1 + X)` with
`ε = ± 1` and `X * X = 0`, and `N ^ n = ε ^ n * (1 + n X)`. So the height `hgt M` over the axis of
another matrix `M` is a polynomial of degree two in `n` along an orbit, with the leading coefficient
`- trace (X * pt z) * trace (M * X)`. If this is not zero, both ends are on the same side
(`not_ends_of_parabolic`).

For integral matrices, with `M` hyperbolic, the leading coefficient is not zero
(`trace_mul_ne_zero`): otherwise `tr M ^ 2 - 4` would be the square of an integer.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LochNessFiniteQuotients.Interlace

open Matrix Filter PingPong

/-- The matrix `1 + s X` for `X = (x, y; w, -x)`. -/
def up (x y w s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 + s * x, s * y; s * w, 1 - s * x]

theorem up_mul {x y w : ℝ} (hX : x ^ 2 + y * w = 0) (s t : ℝ) :
    up x y w s * up x y w t = up x y w (s + t) := by
  unfold up
  rw [Matrix.mul_fin_two]
  refine of_congr ?_ ?_ ?_ ?_
  · linear_combination s * t * hX
  · ring
  · ring
  · linear_combination s * t * hX

theorem pt_up_pow {x y w s : ℝ} (hX : x ^ 2 + y * w = 0) {γ : Plane ≃ₜ Plane}
    (h : ∀ z, pt (γ z) = up x y w s * pt z * up x y w (-s)) (n : ℕ) (z : Plane) :
    pt ((γ ^ n) z) = up x y w (n * s) * pt z * up x y w (-(n * s)) := by
  induction n with
  | zero =>
    have h0 : up x y w 0 = 1 := by
      unfold up
      rw [Matrix.one_fin_two]
      refine of_congr ?_ ?_ ?_ ?_ <;> ring
    rw [Nat.cast_zero, zero_mul, neg_zero, h0, Matrix.one_mul, Matrix.mul_one, pow_zero]
    rfl
  | succ n ih =>
    have h1 : pt ((γ ^ (n + 1)) z) = pt (γ ((γ ^ n) z)) := by
      rw [pow_succ']
      rfl
    have e1 : ((n + 1 : ℕ) : ℝ) * s = s + n * s := by
      push_cast
      ring
    have e2 : -(((n + 1 : ℕ) : ℝ) * s) = -(n * s) + -s := by
      push_cast
      ring
    rw [h1, h, ih, e2, e1, ← up_mul hX, ← up_mul hX]
    simp only [Matrix.mul_assoc]

/-- The height along an orbit is a polynomial of degree two. -/
theorem trace_up {x y w : ℝ} (hX : x ^ 2 + y * w = 0) (M R : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ L : ℝ, ∀ s : ℝ, (M * (up x y w s * R * up x y w (-s))).trace = (M * R).trace + L * s +
      -((x * R 0 0 + y * R 1 0 + w * R 0 1 - x * R 1 1) *
        (M 0 0 * x + M 0 1 * w + M 1 0 * y - M 1 1 * x)) * s ^ 2 := by
  refine ⟨M 0 0 * (x * R 0 0 + y * R 1 0) + M 0 1 * (w * R 0 0 - x * R 1 0) +
    M 1 0 * (x * R 0 1 + y * R 1 1) + M 1 1 * (w * R 0 1 - x * R 1 1) -
    (M 0 0 * (R 0 0 * x + R 0 1 * w) + M 0 1 * (R 1 0 * x + R 1 1 * w) +
      M 1 0 * (R 0 0 * y - R 0 1 * x) + M 1 1 * (R 1 0 * y - R 1 1 * x)), fun s => ?_⟩
  have a00 : ∀ t, up x y w t 0 0 = 1 + t * x := fun _ => rfl
  have a01 : ∀ t, up x y w t 0 1 = t * y := fun _ => rfl
  have a10 : ∀ t, up x y w t 1 0 = t * w := fun _ => rfl
  have a11 : ∀ t, up x y w t 1 1 = 1 - t * x := fun _ => rfl
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, a00, a01, a10, a11]
  linear_combination (-(s ^ 2) *
    (M 0 0 * R 1 1 - M 0 1 * R 1 0 - M 1 0 * R 0 1 + M 1 1 * R 0 0)) * hX

theorem growth_sq {c : ℝ} (hc : 0 < c) (E L : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < E + L * n + c * (n : ℝ) ^ 2 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
    ((|E| + |L| + 1) / c), eventually_ge_atTop 1] with n hn h1
  have h2 : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have h0 : (0 : ℝ) ≤ n := zero_le_one.trans h2
  rw [div_lt_iff₀ hc] at hn
  have h3 := mul_le_mul_of_nonneg_right hn.le h0
  have h4 := mul_le_mul_of_nonneg_left h2 (abs_nonneg E)
  have h5 := mul_le_mul_of_nonneg_right (neg_abs_le L) h0
  have h6 := neg_abs_le E
  have h7 : (n : ℝ) * c * n = c * (n : ℝ) ^ 2 := by ring
  rw [h7] at h3
  linarith

/-- The normal form `N = ε * (1 + X)`. -/
theorem exists_nilpotent {N : SpecialLinearGroup (Fin 2) ℝ} (ht : tr N ^ 2 = 4) :
    ∃ ε : ℝ, ε * ε = 1 ∧ tr N = 2 * ε ∧
      (ε * N.1 0 0 - 1) ^ 2 + ε * N.1 0 1 * (ε * N.1 1 0) = 0 ∧
      N.1 = ε • up (ε * N.1 0 0 - 1) (ε * N.1 0 1) (ε * N.1 1 0) 1 ∧
      (N⁻¹).1 = ε • up (ε * N.1 0 0 - 1) (ε * N.1 0 1) (ε * N.1 1 0) (-1) := by
  have hd := det_eq N
  have hN := Matrix.eta_fin_two N.1
  have hi := inv_val N
  unfold tr at ht ⊢
  generalize N.1 0 0 = p at hN hi hd ht ⊢
  generalize N.1 0 1 = q at hN hi hd ht ⊢
  generalize N.1 1 0 = r at hN hi hd ht ⊢
  generalize N.1 1 1 = s at hN hi hd ht ⊢
  have he : (p + s) / 2 * ((p + s) / 2) = 1 := by linear_combination ht / 4
  obtain ⟨ε, h1⟩ : ∃ ε : ℝ, ε = (p + s) / 2 := ⟨_, rfl⟩
  rw [← h1] at he
  have hs : s = 2 * ε - p := by linear_combination (-2 : ℝ) * h1
  refine ⟨ε, he, by linear_combination hs, ?_, ?_, ?_⟩
  · linear_combination (p ^ 2 + q * r) * he - hd + p * hs
  · rw [hN]
    unfold up
    simp only [Matrix.smul_of, Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    refine of_congr ?_ ?_ ?_ ?_
    · linear_combination (-p) * he
    · linear_combination (-q) * he
    · linear_combination (-r) * he
    · linear_combination hs + p * he
  · rw [hi]
    unfold up
    simp only [Matrix.smul_of, Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    refine of_congr ?_ ?_ ?_ ?_
    · linear_combination hs + p * he
    · linear_combination q * he
    · linear_combination r * he
    · linear_combination (-p) * he

/-- The matrix `pt z` determines the point. -/
theorem pt_injective {z z' : Plane} (h : pt z = pt z') : z = z' := by
  have h1 : -(1 / z.1.2) = -(1 / z'.1.2) := congrFun (congrFun h 1) 0
  have h2 : z.1.1 / z.1.2 = z'.1.1 / z'.1.2 := congrFun (congrFun h 1) 1
  have h3 : z.1.2 = z'.1.2 := by
    have h4 := neg_injective h1
    rwa [one_div, one_div, _root_.inv_inj] at h4
  refine Subtype.ext (Prod.ext ?_ h3)
  rw [h3] at h2
  exact (div_left_inj₀ z'.2.ne').1 h2

/-- **Both ends of a parabolic map are on the same side of an axis**, if its fixed point is not
an end of the axis (`hMN`). -/
theorem not_ends_of_parabolic {γ : Plane ≃ₜ Plane} {N M : SpecialLinearGroup (Fin 2) ℝ}
    (hN : Acts γ N) (ht : tr N ^ 2 = 4) (h0 : γ ≠ 1)
    (hMN : ∀ ε : ℝ, ε * ε = 1 → tr N = 2 * ε → ε * (M.1 * N.1).trace ≠ tr M)
    {f : Plane → ℝ} {k : ℝ} (hk : k ≠ 0) (hf : ∀ z, f z = k * hgt M z) :
    ¬ (((∀ z, ∀ᶠ n : ℕ in atTop, 0 < f ((γ ^ n) z)) ∧
        ∀ z, ∀ᶠ n : ℕ in atTop, f ((γ⁻¹ ^ n) z) < 0) ∨
      ((∀ z, ∀ᶠ n : ℕ in atTop, f ((γ ^ n) z) < 0) ∧
        ∀ z, ∀ᶠ n : ℕ in atTop, 0 < f ((γ⁻¹ ^ n) z))) := by
  obtain ⟨ε, he, het, hX, e1, e2⟩ := exists_nilpotent ht
  have hMX : M.1 0 0 * (ε * N.1 0 0 - 1) + M.1 0 1 * (ε * N.1 1 0) +
      M.1 1 0 * (ε * N.1 0 1) - M.1 1 1 * (ε * N.1 0 0 - 1) ≠ 0 := by
    intro h
    refine hMN ε he het ?_
    unfold tr at het ⊢
    rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    linear_combination h + M.1 1 1 * ε * het + 2 * M.1 1 1 * he
  generalize ε * N.1 0 0 - 1 = x at hX e1 e2 hMX
  generalize ε * N.1 0 1 = y at hX e1 e2 hMX
  generalize ε * N.1 1 0 = w at hX e1 e2 hMX
  have g1 : ∀ z, pt (γ z) = up x y w 1 * pt z * up x y w (-1) := by
    intro z
    rw [hN z, e1, e2, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, he, one_smul]
  have g2 : ∀ z, pt (γ⁻¹ z) = up x y w (-1) * pt z * up x y w (- -1) := by
    intro z
    rw [hN.inv z, inv_inv, e1, e2, neg_neg, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, he, one_smul]
  obtain ⟨L, hL⟩ := trace_up hX M.1 (pt ⟨(0, 1), one_pos⟩)
  have hR : x * pt ⟨(0, 1), one_pos⟩ 0 0 + y * pt ⟨(0, 1), one_pos⟩ 1 0 +
      w * pt ⟨(0, 1), one_pos⟩ 0 1 - x * pt ⟨(0, 1), one_pos⟩ 1 1 = w - y := by
    rw [pt_00, pt_01, pt_10, pt_11]
    change x * -((0 : ℝ) / 1) + y * -(1 / 1) + w * ((0 ^ 2 + 1 ^ 2) / 1) - x * (0 / 1) = w - y
    ring
  have hwy : w - y ≠ 0 := by
    intro h
    have h1 : x ^ 2 + w ^ 2 = 0 := by linear_combination hX + w * h
    have hx : x = 0 := by
      by_contra h2
      linarith [sq_pos' h2, sq_nonneg w]
    have hw : w = 0 := by
      by_contra h2
      linarith [sq_pos' h2, sq_nonneg x]
    have hy : y = 0 := by linarith
    refine h0 (Homeomorph.ext fun z => pt_injective ?_)
    have h3 : ∀ s, up x y w s = 1 := by
      intro s
      unfold up
      rw [Matrix.one_fin_two, hx, hy, hw]
      refine of_congr ?_ ?_ ?_ ?_ <;> ring
    rw [g1 z, h3, h3, Matrix.one_mul, Matrix.mul_one]
    rfl
  rw [hR] at hL
  have hc : -((w - y) * (M.1 0 0 * x + M.1 0 1 * w + M.1 1 0 * y - M.1 1 1 * x)) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero hwy hMX)
  generalize -((w - y) * (M.1 0 0 * x + M.1 0 1 * w + M.1 1 0 * y - M.1 1 1 * x)) = c at hL hc
  have v1 : ∀ (s : ℝ) (n : ℕ), s * f ((γ ^ n) ⟨(0, 1), one_pos⟩) =
      s * k * (M.1 * pt ⟨(0, 1), one_pos⟩).trace + s * k * L * n + s * k * c * (n : ℝ) ^ 2 := by
    intro s n
    have h1 : hgt M ((γ ^ n) ⟨(0, 1), one_pos⟩) = _ := (congrArg (fun P => (M.1 * P).trace)
      (pt_up_pow hX g1 n ⟨(0, 1), one_pos⟩)).trans (hL _)
    rw [hf, h1]
    ring
  have v2 : ∀ (s : ℝ) (n : ℕ), s * f ((γ⁻¹ ^ n) ⟨(0, 1), one_pos⟩) =
      s * k * (M.1 * pt ⟨(0, 1), one_pos⟩).trace + -(s * k * L) * n + s * k * c * (n : ℝ) ^ 2 := by
    intro s n
    have h1 : hgt M ((γ⁻¹ ^ n) ⟨(0, 1), one_pos⟩) = _ := (congrArg (fun P => (M.1 * P).trace)
      (pt_up_pow hX g2 n ⟨(0, 1), one_pos⟩)).trans (hL _)
    rw [hf, h1]
    ring
  -- for the right sign `s` both ends are positive
  have key : ∀ s : ℝ, 0 < s * k * c →
      (∀ᶠ n : ℕ in atTop, 0 < s * f ((γ ^ n) ⟨(0, 1), one_pos⟩)) ∧
      ∀ᶠ n : ℕ in atTop, 0 < s * f ((γ⁻¹ ^ n) ⟨(0, 1), one_pos⟩) := by
    intro s hs
    constructor
    · simp only [v1]
      exact growth_sq hs _ _
    · simp only [v2]
      exact growth_sq hs _ _
  intro H
  rcases lt_or_gt_of_ne (mul_ne_zero hk hc) with h1 | h1
  · obtain ⟨h2, h3⟩ := key (-1) (by linarith)
    rcases H with ⟨h4, _⟩ | ⟨_, h4⟩
    · obtain ⟨n, h5, h6⟩ := (h2.and (h4 ⟨(0, 1), one_pos⟩)).exists
      linarith
    · obtain ⟨n, h5, h6⟩ := (h3.and (h4 ⟨(0, 1), one_pos⟩)).exists
      linarith
  · obtain ⟨h2, h3⟩ := key 1 (by linarith)
    rcases H with ⟨_, h4⟩ | ⟨h4, _⟩
    · obtain ⟨n, h5, h6⟩ := (h3.and (h4 ⟨(0, 1), one_pos⟩)).exists
      linarith
    · obtain ⟨n, h5, h6⟩ := (h2.and (h4 ⟨(0, 1), one_pos⟩)).exists
      linarith

/-! ### Integral matrices -/

/-- `t ^ 2 - 4` is not a square for an integer `t` with `4 < t ^ 2`. -/
theorem sq_sub_four_ne {t m : ℤ} (ht : 4 < t ^ 2) : m ^ 2 ≠ t ^ 2 - 4 := by
  intro h
  have h1 : 2 < |t| := by
    by_contra h2
    have h3 := abs_nonneg t
    have h4 : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith [not_lt.1 h2, mul_nonneg (sub_nonneg.2 (not_lt.1 h2)) h3]
  have h2 : |t| ^ 2 = t ^ 2 := sq_abs t
  have h3 : |m| ^ 2 = m ^ 2 := sq_abs m
  have h4 := abs_nonneg m
  have h5 : |m| < |t| := by
    by_contra h6
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h6)) h4,
      mul_nonneg (sub_nonneg.2 (not_lt.1 h6)) (abs_nonneg t)]
  have h6 : |t| - 1 < |m| := by
    by_contra h7
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h7)) h4, sq_nonneg (|t| - 1 - |m|)]
  omega

/-- If an integral nilpotent matrix `(x, y; w, -x)` that is not zero is orthogonal to an integral
matrix `M` of determinant one, then `M` has a rational fixed point. So `M` is not hyperbolic. -/
theorem trace_mul_ne_zero {p q r s x y w : ℤ} (hd : p * s - q * r = 1) (ht : 4 < (p + s) ^ 2)
    (hw : w ≠ 0 ∨ y ≠ 0) (hX : x ^ 2 + y * w = 0) : p * x + q * w + r * y - s * x ≠ 0 := by
  intro h
  by_cases hw0 : w = 0
  · have hy := hw.resolve_left (not_not.2 hw0)
    have hx : x = 0 := by
      rw [hw0, mul_zero, add_zero] at hX
      exact pow_eq_zero_iff two_ne_zero |>.1 hX
    have hr : r = 0 := by
      rw [hx, hw0] at h
      have h1 : r * y = 0 := by linear_combination h
      exact (mul_eq_zero.1 h1).resolve_right hy
    rw [hr, mul_zero, sub_zero] at hd
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      (rw [h3, h4] at ht; norm_num at ht)
  · have h1 : (2 * r * x - (p - s) * w) ^ 2 = w ^ 2 * ((p + s) ^ 2 - 4) := by
      linear_combination 4 * r ^ 2 * hX - 4 * r * w * h - 4 * w ^ 2 * hd
    have h2 : w ^ 2 ∣ (2 * r * x - (p - s) * w) ^ 2 := ⟨_, h1⟩
    obtain ⟨m, hm⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 h2
    rw [hm, mul_pow] at h1
    exact sq_sub_four_ne ht (mul_left_cancel₀ (pow_ne_zero 2 hw0) h1)

theorem trace_conj_mul (S A B : SpecialLinearGroup (Fin 2) ℝ) :
    ((MulAut.conj S A).1 * (MulAut.conj S B).1).trace = (A.1 * B.1).trace := by
  have h1 : (MulAut.conj S A).1 * (MulAut.conj S B).1 = (MulAut.conj S (A * B)).1 := by
    rw [map_mul]
    rfl
  have h2 : ∀ Y : SpecialLinearGroup (Fin 2) ℝ, tr Y = Matrix.trace Y.1 := fun Y =>
    (Matrix.trace_fin_two Y.1).symm
  rw [h1, ← h2, tr_conj, h2]
  rfl

/-- For an integral parabolic matrix `N` and an integral hyperbolic matrix `M` the nilpotent part of
`N` is not orthogonal to `M`. The matrix `S` is a common change of coordinates. -/
theorem trace_ne_int {γ : Plane ≃ₜ Plane} {N M : SpecialLinearGroup (Fin 2) ℤ}
    {S : SpecialLinearGroup (Fin 2) ℝ} (hN : Acts γ (MulAut.conj S (toReal N))) (h0 : γ ≠ 1)
    (hM : 4 < tr (toReal M) ^ 2) {ε : ℝ} (he : ε * ε = 1)
    (het : tr (MulAut.conj S (toReal N)) = 2 * ε) :
    ε * ((MulAut.conj S (toReal M)).1 * (MulAut.conj S (toReal N)).1).trace ≠
      tr (MulAut.conj S (toReal M)) := by
  rw [tr_conj] at het ⊢
  rw [trace_conj_mul]
  have hdM : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact M.2
  have hdN : N.1 0 0 * N.1 1 1 - N.1 0 1 * N.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact N.2
  -- the sign `ε` is an integer
  obtain ⟨e, he1, rfl⟩ : ∃ e : ℤ, e * e = 1 ∧ (e : ℝ) = ε := by
    have h1 : (ε - 1) * (ε + 1) = 0 := by linear_combination he
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact ⟨1, by norm_num, by push_cast; linarith⟩
    · exact ⟨-1, by norm_num, by push_cast; linarith⟩
  unfold tr at hM het ⊢
  rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [toReal_apply] at hM het ⊢
  have hM' : 4 < (M.1 0 0 + M.1 1 1) ^ 2 := by exact_mod_cast hM
  have hs : N.1 0 0 + N.1 1 1 = 2 * e := by exact_mod_cast het
  have hX : (e * N.1 0 0 - 1) ^ 2 + e * N.1 0 1 * (e * N.1 1 0) = 0 := by
    linear_combination (N.1 0 0 ^ 2 + N.1 0 1 * N.1 1 0) * he1 - hdN + N.1 0 0 * hs
  -- one of the entries beside the diagonal is not zero, because `γ` is not the identity
  have hne : e * N.1 1 0 ≠ 0 ∨ e * N.1 0 1 ≠ 0 := by
    by_contra hc
    obtain ⟨h1', h2'⟩ := not_or.1 hc
    have h1 := not_ne_iff.1 h1'
    have h2 := not_ne_iff.1 h2'
    have he0 : e ≠ 0 := fun h => by
      rw [h, zero_mul] at he1
      exact zero_ne_one he1
    have h3 : N.1 1 0 = 0 := (mul_eq_zero.1 h1).resolve_left he0
    have h4 : N.1 0 1 = 0 := (mul_eq_zero.1 h2).resolve_left he0
    have h5 : e * N.1 0 0 = 1 := by
      rw [h1, mul_zero, add_zero] at hX
      linarith [pow_eq_zero_iff two_ne_zero |>.1 hX]
    have h6 : N.1 0 0 = e := by linear_combination e * h5 - N.1 0 0 * he1
    have h7 : N.1 1 1 = e := by linarith
    have h8 : (toReal N).1 = (e : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [Matrix.eta_fin_two (toReal N).1, toReal_apply, toReal_apply, toReal_apply, toReal_apply,
        h3, h4, h6, h7, Matrix.one_fin_two]
      simp only [Matrix.smul_of, Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul, mul_one,
        mul_zero, Int.cast_zero]
    refine h0 (Homeomorph.ext fun z => pt_injective ?_)
    have h9 : ((MulAut.conj S (toReal N)).1) = (e : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [MulAut.conj_apply]
      change S.1 * (toReal N).1 * (S⁻¹).1 = _
      have h10 : S.1 * (S⁻¹).1 = 1 := by
        have e := congrArg Subtype.val (mul_inv_cancel S)
        exact e
      rw [h8, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h10]
    have h11 : (MulAut.conj S (toReal N))⁻¹ = MulAut.conj S (toReal N) := by
      refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
      change (MulAut.conj S (toReal N)).1 * (MulAut.conj S (toReal N)).1 = 1
      rw [h9, Matrix.smul_mul, Matrix.one_mul, smul_smul, he, one_smul]
    rw [hN z, h11, h9, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      he, one_smul]
    rfl
  have h3 := trace_mul_ne_zero hdM hM' hne hX
  intro h
  refine h3 ?_
  have h4 : e * (M.1 0 0 * N.1 0 0 + M.1 0 1 * N.1 1 0 + (M.1 1 0 * N.1 0 1 + M.1 1 1 * N.1 1 1)) =
      M.1 0 0 + M.1 1 1 := by exact_mod_cast h
  linear_combination h4 - M.1 1 1 * e * hs - 2 * M.1 1 1 * he1

/-- **A parabolic integral matrix does not cross a hyperbolic one.** -/
theorem not_ends_of_parabolic_int {γ : Plane ≃ₜ Plane} {N M : SpecialLinearGroup (Fin 2) ℤ}
    {S : SpecialLinearGroup (Fin 2) ℝ} (hN : Acts γ (MulAut.conj S (toReal N)))
    (ht : tr (toReal N) ^ 2 = 4) (h0 : γ ≠ 1) (hM : 4 < tr (toReal M) ^ 2) {f : Plane → ℝ} {k : ℝ}
    (hk : k ≠ 0) (hf : ∀ z, f z = k * hgt (MulAut.conj S (toReal M)) z) :
    ¬ (((∀ z, ∀ᶠ n : ℕ in atTop, 0 < f ((γ ^ n) z)) ∧
        ∀ z, ∀ᶠ n : ℕ in atTop, f ((γ⁻¹ ^ n) z) < 0) ∨
      ((∀ z, ∀ᶠ n : ℕ in atTop, f ((γ ^ n) z) < 0) ∧
        ∀ z, ∀ᶠ n : ℕ in atTop, 0 < f ((γ⁻¹ ^ n) z))) :=
  not_ends_of_parabolic hN (by rw [tr_conj]; exact ht) h0
    (fun _ he het => trace_ne_int hN h0 hM he het) hk hf

end LochNessFiniteQuotients.Interlace

end
