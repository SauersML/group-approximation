/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.GrowthBound.Concave
public import FiniteRangeExclusion.Growth.GrowthBound.Elementary
public import FiniteRangeExclusion.Growth.GrowthBound.Moments

/-!
# The second moment of the height, by concavity

All starts here have slope `tanh a` on the left of the origin and slope `0` on its right, the ends
of the window rest, and `m a` is the mean rise of the height at the origin up to time `T`.

1. `second_le`: the exact exponential moment is at most `1` for `a = s > 0`.  With
   `1 + x + x ^ 2 / 4 ≤ exp x` this bounds the second moment by `4 / s * (T / 2 - m s)`.
2. `deficit_neg_le`: `T / 2 - m (-s)` is at most `s ^ 2 * T`, up to the error of the window.
3. `deficit_le`: `T / 2 - m a` is at most a constant divided by `a`, if `a ^ 3 * T ≤ 1`.  This is
   the lower tail.
4. `deficit_between`: `m` is concave in the probability of a step up.  So `T / 2 - m s` is at most
   of the order `s / a * (the bound in 3)`, for small `s`.

The factor `1 / s` in 1 and the factor `s` in 4 cancel.  This is `slope_le`, for every small `s`.
Going back from slope `tanh s` to slope `0` costs a factor `2` if `s = 1 / (2 * M)` (`flat_le`).
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Variance

open Rings

/-! ### The first step: the second moment from the first -/

variable {M : ℕ} {T : ℝ}

theorem tanh_nonneg' {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ Real.tanh x := by
  refine le_trans ?_ (sub_cube_le_tanh h0)
  have h2 : x ^ 3 ≤ x := by
    calc x ^ 3 ≤ x ^ 1 := pow_le_pow_of_le_one h0 h1 (by omega)
      _ = x := pow_one x
  linarith

theorem second_le (hM : 0 < M) (hT : 0 ≤ T) {s : ℝ} (hs : 0 < s) (hsT : s * T ≤ 4) :
    riseMean M (stepUp s) (stepUp 0) (frozen (2 * M)) T (fun u ↦ ((u : ℝ) - T / 2) ^ 2) ≤
      4 / s * (T / 2 - riseMean M (stepUp s) (stepUp 0) (frozen (2 * M)) T fun u ↦ (u : ℝ)) := by
  have hR := steady_frozen M
  have hq := stepUp_mem s
  have hr := stepUp_mem 0
  have hF := mild_sq (T / 2)
  have hE := mild_exp s (T / 2)
  have hL := (mild_id.mul_left s).add (mild_const (1 - s * (T / 2)))
  have h1 : riseMean M (stepUp s) (stepUp 0) (frozen (2 * M)) T
      (fun u ↦ s ^ 2 / 4 * ((u : ℝ) - T / 2) ^ 2 + (s * u + (1 - s * (T / 2)))) ≤
      riseMean M (stepUp s) (stepUp 0) (frozen (2 * M)) T
        (fun u ↦ Real.exp (s * ((u : ℝ) - T / 2))) := by
    refine riseMean_mono hR hq hr hT ((hF.mul_left _).add hL) hE fun u hu ↦ ?_
    have hu' : (0 : ℝ) ≤ u := Int.cast_nonneg hu
    have h2 := mul_nonneg hs.le hu'
    refine le_trans (le_of_eq ?_) (quadratic_le_exp (x := s * ((u : ℝ) - T / 2)) (by linarith))
    ring
  have h2 : riseMean M (stepUp s) (stepUp 0) (frozen (2 * M)) T
      (fun u ↦ Real.exp (s * ((u : ℝ) - T / 2))) ≤
      riseMean M (stepUp s) (stepUp 0) (opened (2 * M) (stepUp (-s)) (stepUp 0)) T
        (fun u ↦ Real.exp (s * ((u : ℝ) - T / 2))) := by
    refine riseMean_frozen_le_of_mono hM (stepUp_mem _).1 hr.1 hq hr hT hE fun u v huv ↦ ?_
    have h3 : (u : ℝ) ≤ v := Int.cast_le.2 huv
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (sub_le_sub_right h3 _) hs.le)
  rw [riseMean_exp_sub hM (sub_zero s) T (T / 2)] at h2
  have h3 : Real.exp ((Real.tanh s - Real.tanh 0) / 2 * T - s * (T / 2)) ≤ 1 := by
    refine Real.exp_le_one_iff.2 ?_
    have h4 := mul_le_mul_of_nonneg_right (tanh_le_self hs.le) hT
    rw [Real.tanh_zero]
    linarith
  rw [riseMean_add hR (hF.mul_left _) hL, riseMean_mul_left M _ _ _ T (s ^ 2 / 4)
    fun u ↦ ((u : ℝ) - T / 2) ^ 2, riseMean_add hR (mild_id.mul_left s) (mild_const _),
    riseMean_mul_left M _ _ _ T s fun u ↦ (u : ℝ), riseMean_const] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  refine le_of_mul_le_mul_left ?_ hs
  linarith

/-! ### The second step: a slightly negative slope -/

theorem int_le_sq (x : ℤ) : x ≤ x ^ 2 := by
  rcases le_or_gt x 0 with h | h
  · exact h.trans (sq_nonneg x)
  · nlinarith

theorem deficit_neg_le (hM : 0 < M) (hT : 0 ≤ T) {s : ℝ} (hs : 0 < s) (hsT : s ^ 3 * T ≤ 2) :
    T / 2 - riseMean M (stepUp (-s)) (stepUp 0) (frozen (2 * M)) T (fun u ↦ (u : ℝ)) ≤
      s ^ 2 * T + err M T := by
  have hq := stepUp_mem (-s)
  have hr := stepUp_mem 0
  have hl := stepUp_mem (-(-s))
  have hR := steady_opened hM hl.1 hr.1
  have hE := mild_exp (-s) (T / 2)
  have hL := (mild_id.mul_left (-s)).add (mild_const (1 + s * (T / 2)))
  -- moving ends
  have h1 : riseMean M (stepUp (-s)) (stepUp 0) (opened (2 * M) (stepUp (-(-s))) (stepUp 0)) T
      (fun u ↦ -s * (u : ℝ) + (1 + s * (T / 2))) ≤
      riseMean M (stepUp (-s)) (stepUp 0) (opened (2 * M) (stepUp (-(-s))) (stepUp 0)) T
        (fun u ↦ Real.exp (-s * ((u : ℝ) - T / 2))) := by
    refine riseMean_mono hR hq hr hT hL hE fun u _ ↦ ?_
    refine le_trans (le_of_eq ?_) (Real.add_one_le_exp (-s * ((u : ℝ) - T / 2)))
    ring
  rw [riseMean_exp_sub hM (sub_zero (-s)) T (T / 2), riseMean_add hR (mild_id.mul_left (-s))
    (mild_const _), riseMean_mul_left M _ _ _ T (-s) fun u ↦ (u : ℝ), riseMean_const] at h1
  have h2 := mul_le_mul_of_nonneg_right (sub_cube_le_tanh hs.le) hT
  have h3 := mul_le_mul_of_nonneg_right (tanh_le_self hs.le) hT
  have h4 : Real.exp ((Real.tanh (-s) - Real.tanh 0) / 2 * T - -s * (T / 2)) ≤ 1 + s ^ 3 * T := by
    have e : (Real.tanh (-s) - Real.tanh 0) / 2 * T - -s * (T / 2) =
        (s * T - Real.tanh s * T) / 2 := by
      rw [Real.tanh_neg, Real.tanh_zero]
      ring
    rw [e]
    refine (exp_le_one_add (by linarith) (by linarith)).trans ?_
    linarith
  have h5 : T / 2 - riseMean M (stepUp (-s)) (stepUp 0)
      (opened (2 * M) (stepUp (-(-s))) (stepUp 0)) T (fun u ↦ (u : ℝ)) ≤ s ^ 2 * T := by
    refine le_of_mul_le_mul_left ?_ hs
    have h6 := h1.trans h4
    have e : s * (s ^ 2 * T) = s ^ 3 * T := by ring
    rw [e]
    linarith
  -- resting ends
  have h6 := riseMean_frozen_le (T := T) hM hl hr hq hr hT (mild_id.mul_left (-1))
    (mild_id.mul_left (-1)) zero_le_one fun u v _ _ ↦ by
      have h7 : (v - u : ℤ) ≤ (v - u) ^ 2 := int_le_sq _
      have h8 : ((v - u : ℤ) : ℝ) ≤ (((v - u) ^ 2 : ℤ) : ℝ) := Int.cast_le.2 h7
      rw [Int.cast_sub] at h8
      linarith
  rw [riseMean_mul_left M _ _ _ T (-1) fun u ↦ (u : ℝ),
    riseMean_mul_left M _ _ _ T (-1) fun u ↦ (u : ℝ)] at h6
  linarith

/-! ### The third step: the lower tail -/

/-- The error of the window for the function `exp (-a * (u - T / 2))`. -/
theorem tail_frozen_le (hM : 0 < M) (hT : 0 ≤ T) {a q r l l' : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hq : 0 ≤ q ∧ q ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1) (hl : 0 ≤ l ∧ l ≤ 1) (hl' : 0 ≤ l' ∧ l' ≤ 1) :
    riseMean M q r (frozen (2 * M)) T (fun u ↦ Real.exp (-a * ((u : ℝ) - T / 2))) ≤
      riseMean M q r (opened (2 * M) l l') T (fun u ↦ Real.exp (-a * ((u : ℝ) - T / 2))) +
        Real.exp (T / 2) * err M T := by
  have hE := mild_exp (-a) (T / 2)
  refine riseMean_frozen_le hM hl hl' hq hr hT hE hE (Real.exp_pos _).le fun u v hu _ ↦ ?_
  have e : ∀ x : ℤ, Real.exp (-a * ((x : ℝ) - T / 2)) =
      Real.exp (a * (T / 2)) * Real.exp (-(a * x)) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 := exp_neg_int_le ha (v := v) hu
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (a * (T / 2))).le
  have h3 : Real.exp (a * (T / 2)) ≤ Real.exp (T / 2) := by
    refine Real.exp_le_exp.2 ?_
    have h4 := mul_le_mul_of_nonneg_right ha1 (by linarith : 0 ≤ T / 2)
    linarith
  have h5 : (0 : ℝ) ≤ (((u - v) ^ 2 : ℤ) : ℝ) := Int.cast_nonneg (sq_nonneg _)
  have h6 := mul_le_mul_of_nonneg_right h3 h5
  rw [e u, e v, sub_sq_comm v u]
  rw [mul_add] at h2
  linarith

/-- **The lower tail.** -/
theorem tail_le (hM : 0 < M) (hT : 0 ≤ T) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (haT : a ^ 3 * T ≤ 1) :
    riseMean M (stepUp a) (stepUp 0) (frozen (2 * M)) T
      (fun u ↦ Real.exp (-a * ((u : ℝ) - T / 2))) ≤
        2 * Real.exp 4 + 2 * (Real.exp (T / 2) * err M T) := by
  have h0 := mul_le_mul_of_nonneg_right (tanh_le_self ha.le) hT
  have h1 := mul_le_mul_of_nonneg_right (sub_cube_le_tanh ha.le) hT
  have h2 := mul_le_mul_of_nonneg_right (sub_cube_le_tanh (by linarith : 0 ≤ 2 * a)) hT
  have h3 : 0 ≤ a ^ 3 * T := by positivity
  have hcut := riseMean_cut (M := M) (stepUp_mem a) (stepUp_mem 0) (stepUp_mem (-a))
    (stepUp_mem (2 * a)) ha.le hT (T / 2)
  have hA := tail_frozen_le hM hT ha.le ha1 (stepUp_mem a) (stepUp_mem (2 * a)) (stepUp_mem (-a))
    (stepUp_mem (2 * a))
  have hB := tail_frozen_le hM hT ha.le ha1 (stepUp_mem (-a)) (stepUp_mem 0) (stepUp_mem (-(-a)))
    (stepUp_mem 0)
  rw [riseMean_exp_sub hM (by ring : a - 2 * a = -a) T (T / 2)] at hA
  rw [riseMean_exp_sub hM (sub_zero (-a)) T (T / 2)] at hB
  have hA' : Real.exp ((Real.tanh a - Real.tanh (2 * a)) / 2 * T - -a * (T / 2)) ≤ Real.exp 4 := by
    refine Real.exp_le_exp.2 ?_
    have e : (2 * a - (2 * a) ^ 3) * T = 2 * (a * T) - 8 * (a ^ 3 * T) := by ring
    rw [e] at h2
    linarith
  have hB' : Real.exp ((Real.tanh (-a) - Real.tanh 0) / 2 * T - -a * (T / 2)) ≤ Real.exp 4 := by
    refine Real.exp_le_exp.2 ?_
    have e : (a - a ^ 3) * T = a * T - a ^ 3 * T := by ring
    rw [e] at h1
    rw [Real.tanh_neg, Real.tanh_zero]
    linarith
  linarith

theorem deficit_le (hM : 0 < M) (hT : 0 ≤ T) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (haT : a ^ 3 * T ≤ 1) :
    T / 2 - riseMean M (stepUp a) (stepUp 0) (frozen (2 * M)) T (fun u ↦ (u : ℝ)) ≤
      (2 * Real.exp 4 + 2 * (Real.exp (T / 2) * err M T)) / a := by
  have hR := steady_frozen M
  have hL := (mild_id.mul_left (-a)).add (mild_const (a * (T / 2)))
  have h1 : riseMean M (stepUp a) (stepUp 0) (frozen (2 * M)) T
      (fun u ↦ -a * (u : ℝ) + a * (T / 2)) ≤
      riseMean M (stepUp a) (stepUp 0) (frozen (2 * M)) T
        (fun u ↦ Real.exp (-a * ((u : ℝ) - T / 2))) := by
    refine riseMean_mono hR (stepUp_mem a) (stepUp_mem 0) hT hL (mild_exp (-a) (T / 2)) fun u _ ↦ ?_
    have h2 := Real.add_one_le_exp (-a * ((u : ℝ) - T / 2))
    linarith
  rw [riseMean_add hR (mild_id.mul_left (-a)) (mild_const _),
    riseMean_mul_left M _ _ _ T (-a) fun u ↦ (u : ℝ), riseMean_const] at h1
  have h2 := h1.trans (tail_le hM hT ha ha1 haT)
  rw [le_div_iff₀ ha]
  linarith

/-! ### The fourth step: concavity -/

theorem deficit_between (hT : 0 ≤ T) {a s E W : ℝ} (hs : 0 < s) (hsa : s ≤ a / 2) (ha : a ≤ 1 / 2)
    (hE : 0 ≤ E) (hW : 0 ≤ W)
    (h0 : T / 2 - riseMean M (stepUp (-s)) (stepUp 0) (frozen (2 * M)) T (fun u ↦ (u : ℝ)) ≤ E)
    (h1 : T / 2 - riseMean M (stepUp a) (stepUp 0) (frozen (2 * M)) T (fun u ↦ (u : ℝ)) ≤ W) :
    T / 2 - riseMean M (stepUp s) (stepUp 0) (frozen (2 * M)) T (fun u ↦ (u : ℝ)) ≤
      E + 4 * s / a * W := by
  have ha0 : 0 < a := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = Real.tanh s := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Real.tanh a := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact tanh_nonneg' hs.le (by linarith)
  have hxs : x ≤ s := by
    rw [hx]
    exact tanh_le_self hs.le
  have hya : a / 2 ≤ y := by
    rw [hy]
    refine le_trans ?_ (sub_cube_le_tanh ha0.le)
    have h2 : a ^ 2 ≤ 1 / 4 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 ha0.le
    have e : a * a ^ 2 = a ^ 3 := by ring
    rw [e] at h3
    linarith
  have hD : 0 < y + x := by linarith
  obtain ⟨b, hb⟩ : ∃ b, b * (y + x) = y - x := ⟨(y - x) / (y + x), div_mul_cancel₀ _ hD.ne'⟩
  obtain ⟨c, hc⟩ : ∃ c, c * (y + x) = 2 * x := ⟨2 * x / (y + x), div_mul_cancel₀ _ hD.ne'⟩
  have hb0 : 0 ≤ b := by
    refine le_of_mul_le_mul_right ?_ hD
    rw [hb, zero_mul]
    linarith
  have hc0 : 0 ≤ c := by
    refine le_of_mul_le_mul_right ?_ hD
    rw [hc, zero_mul]
    linarith
  have hbc : b + c = 1 := by
    refine mul_right_cancel₀ hD.ne' ?_
    linear_combination hb + hc
  have hpoint : b * stepUp (-s) + c * stepUp a = stepUp s := by
    have h2 : b * -x + c * y = x := by
      refine mul_right_cancel₀ hD.ne' ?_
      linear_combination -x * hb + y * hc
    rw [stepUp_eq, stepUp_eq, stepUp_eq, Real.tanh_neg, ← hx, ← hy]
    linear_combination (1 / 2 : ℝ) * h2 + (1 / 2 : ℝ) * hbc
  have hmem : ∀ z, stepUp z ∈ Set.Icc (0 : ℝ) 1 := fun z ↦ Set.mem_Icc.2 (stepUp_mem z)
  have hconc := (concaveOn_rise M (stepUp_mem 0) hT).2 (hmem (-s)) (hmem a) hb0 hc0 hbc
  simp only [smul_eq_mul] at hconc
  rw [hpoint] at hconc
  have hca : c ≤ 4 * s / a := by
    rw [le_div_iff₀ ha0]
    have h2 := mul_le_mul_of_nonneg_left (by linarith : a / 2 ≤ y + x) hc0
    linarith
  have h2 := mul_le_mul_of_nonneg_left h0 hb0
  have h3 := mul_le_mul_of_nonneg_left h1 hc0
  have h4 := mul_le_mul_of_nonneg_right (by linarith : b ≤ 1) hE
  have h5 := mul_le_mul_of_nonneg_right hca hW
  have h6 : b * (T / 2) + c * (T / 2) = T / 2 := by
    rw [← add_mul, hbc, one_mul]
  linarith

/-! ### The second moment for a small positive slope, and for slope zero -/

theorem err_nonneg (M : ℕ) (T : ℝ) : 0 ≤ err M T := by
  unfold err
  positivity

/-- The second moment for the slope `tanh s` on the left of the origin. -/
theorem slope_le (hM : 0 < M) (hT : 0 ≤ T) {a s : ℝ} (hs : 0 < s) (hsa : s ≤ a / 2)
    (ha : a ≤ 1 / 2) (haT : a ^ 3 * T ≤ 1) (hsT : s * T ≤ 1) :
    riseMean M (stepUp s) (stepUp 0) (frozen (2 * M)) T (fun u ↦ ((u : ℝ) - T / 2) ^ 2) ≤
      4 * (s * T) + 4 * (err M T / s) +
        16 * ((2 * Real.exp 4 + 2 * (Real.exp (T / 2) * err M T)) / a ^ 2) := by
  have ha0 : 0 < a := by linarith
  have herr := err_nonneg M T
  have hs1 : s ≤ 1 := by linarith
  have h1 : s ^ 3 * T ≤ 2 := by
    have h2 : s ^ 3 * T = s ^ 2 * (s * T) := by ring
    have h3 : s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1
    have h4 : s ^ 2 * (s * T) ≤ 1 * 1 := mul_le_mul h3 hsT (by positivity) zero_le_one
    linarith
  obtain ⟨V, hV⟩ : ∃ V, V = 2 * Real.exp 4 + 2 * (Real.exp (T / 2) * err M T) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by
    rw [hV]
    positivity
  have h2 := deficit_le hM hT ha0 (by linarith) haT
  rw [← hV] at h2
  have h3 := deficit_between hT hs hsa ha (by positivity) (div_nonneg hV0 ha0.le)
    (deficit_neg_le hM hT hs h1) h2
  have h4 := second_le hM hT hs (by linarith)
  have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 / s)
  rw [← hV]
  refine (h4.trans h5).trans (le_of_eq ?_)
  have e := inv_mul_cancel₀ hs.ne'
  linear_combination (4 * (s * T) + 16 * (V / a ^ 2)) * e

/-- If the probabilities of the steps change by small factors, so does the mean of a function that
is not negative. -/
theorem prod_mul_coin_le {d p p' : ℕ → ℝ} (hd : ∀ k, 0 ≤ d k) (n : ℕ)
    (hp : ∀ k < n, 0 ≤ p k ∧ p k ≤ 1)
    (h : ∀ k < n, d k * p k ≤ p' k ∧ d k * (1 - p k) ≤ 1 - p' k) {f : Finset ℕ → ℝ}
    (hf : ∀ A, 0 ≤ f A) : (∏ k ∈ range n, d k) * coin p n f ≤ coin p' n f := by
  induction n generalizing f with
  | zero =>
    rw [prod_range_zero, one_mul, coin_zero, coin_zero]
  | succ n ih =>
    have hpn := hp n (Nat.lt_succ_self n)
    have hn := h n (Nat.lt_succ_self n)
    have i0 := ih (f := f) (fun k hk ↦ hp k (by omega)) (fun k hk ↦ h k (by omega)) hf
    have i1 := ih (f := fun A ↦ f (insert n A)) (fun k hk ↦ hp k (by omega))
      (fun k hk ↦ h k (by omega)) fun A ↦ hf _
    have p0 : 0 ≤ ∏ k ∈ range n, d k := prod_nonneg fun k _ ↦ hd k
    have x0 : 0 ≤ coin p n f := coin_nonneg (fun k hk ↦ hp k (by omega)) fun A _ ↦ hf A
    have x1 : 0 ≤ coin p n fun A ↦ f (insert n A) :=
      coin_nonneg (fun k hk ↦ hp k (by omega)) fun A _ ↦ hf _
    have b0 : 0 ≤ 1 - p' n := (mul_nonneg (hd n) (sub_nonneg.2 hpn.2)).trans hn.2
    have b1 : 0 ≤ p' n := (mul_nonneg (hd n) hpn.1).trans hn.1
    have a0 := mul_le_mul hn.2 i0 (mul_nonneg p0 x0) b0
    have a1 := mul_le_mul hn.1 i1 (mul_nonneg p0 x1) b1
    rw [prod_range_succ, coin_succ, coin_succ]
    refine le_trans (le_of_eq ?_) (add_le_add a0 a1)
    ring

theorem pow_mul_riseMean_le (hT : 0 ≤ T) {q q' r d : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q ∧ q ≤ 1)
    (hr : 0 ≤ r ∧ r ≤ 1) (h1 : d * q ≤ q') (h2 : d * (1 - q) ≤ 1 - q') {F : ℤ → ℝ}
    (hF : ∀ u, 0 ≤ F u) :
    d ^ M * riseMean M q r (frozen (2 * M)) T F ≤ riseMean M q' r (frozen (2 * M)) T F := by
  have hprod : ∏ k ∈ range (2 * M), split M d 1 k = d ^ M := by
    rw [two_mul, prod_range_add, prod_congr rfl fun k hk ↦ split_left (mem_range.1 hk) d 1,
      prod_const, card_range, prod_congr rfl fun k _ ↦ split_right (Nat.le_add_right M k) d 1,
      prod_const_one, mul_one]
  rw [← hprod]
  refine prod_mul_coin_le (fun k ↦ ?_) (2 * M) (fun k _ ↦ split_mem hq hr k) (fun k _ ↦ ?_)
    fun A ↦ tsum_nonneg fun l ↦
      mul_nonneg (weight_nonneg (steady_frozen M).nonneg hT l) (hF _)
  · unfold split
    split_ifs
    · exact hd
    · exact zero_le_one
  · unfold split
    split_ifs
    · exact ⟨h1, h2⟩
    · rw [one_mul, one_mul]
      exact ⟨le_rfl, le_rfl⟩

/-- **The second moment in equilibrium, on a long window with resting ends.** -/
theorem flat_le (hM : 0 < M) (hT : 0 ≤ T) {a : ℝ} (ha : a ≤ 1 / 2) (haT : a ^ 3 * T ≤ 1)
    (hTM : T ≤ 2 * M) (haM : 1 / (2 * (M : ℝ)) ≤ a / 2) :
    riseMean M (stepUp 0) (stepUp 0) (frozen (2 * M)) T (fun u ↦ ((u : ℝ) - T / 2) ^ 2) ≤
      8 + 8 * (2 * M * err M T) +
        32 * ((2 * Real.exp 4 + 2 * (Real.exp (T / 2) * err M T)) / a ^ 2) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < 2 * M := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = 1 / (2 * (M : ℝ)) := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    positivity
  have hsM : M * s = 1 / 2 := by
    rw [hs, mul_one_div, div_eq_div_iff hM0.ne' two_ne_zero]
    ring
  have hs1 : s ≤ 1 := by nlinarith
  have hsT : s * T ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hTM hs0.le
    linarith
  have h1 := slope_le hM hT hs0 (by rw [hs]; exact haM) ha haT hsT
  have h2 := tanh_le_self hs0.le
  have h3 := tanh_nonneg' hs0.le hs1
  have h4 := pow_mul_riseMean_le (M := M) hT (q := stepUp 0) (q' := stepUp s) (r := stepUp 0)
    (d := 1 - s) (by linarith) (stepUp_mem 0) (stepUp_mem 0)
    (by rw [stepUp_at_zero, stepUp_eq]; linarith) (by rw [stepUp_at_zero, stepUp_eq]; linarith)
    (F := fun u ↦ ((u : ℝ) - T / 2) ^ 2) fun u ↦ sq_nonneg _
  have h5 : (1 / 2 : ℝ) ≤ (1 - s) ^ M := by
    have h6 := one_add_mul_le_pow (a := -s) (by linarith) M
    have e : (1 : ℝ) + -s = 1 - s := by ring
    rw [e] at h6
    linarith
  have h7 : 0 ≤ riseMean M (stepUp 0) (stepUp 0) (frozen (2 * M)) T
      fun u ↦ ((u : ℝ) - T / 2) ^ 2 := by
    have h8 := riseMean_mono (q := stepUp 0) (r := stepUp 0) (steady_frozen M) (stepUp_mem 0)
      (stepUp_mem 0) hT (mild_const 0) (mild_sq (T / 2)) fun u _ ↦ sq_nonneg ((u : ℝ) - T / 2)
    rw [riseMean_const] at h8
    exact h8
  have h8 := mul_le_mul_of_nonneg_right h5 h7
  have h9 : err M T / s = 2 * M * err M T := by
    rw [hs, div_div_eq_mul_div, div_one]
    ring
  rw [h9] at h1
  linarith

end FiniteRangeExclusion.Growth.Variance
