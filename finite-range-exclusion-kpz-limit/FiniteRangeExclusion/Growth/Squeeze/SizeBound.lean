/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Rings.Rising
public import FiniteRangeExclusion.Growth.Variance.Mix
public import FiniteRangeExclusion.Growth.Variance.MeanHeight
public import FiniteRangeExclusion.Growth.Variance.Statement
public import FiniteRangeExclusion.Growth.Variance.Steps

/-!
# From the variance to the mean of the absolute value

For every `u > 0` the inequality `|x| ≤ u / 2 + x ^ 2 / (2 * u)` holds.  With `x` the deviation of
the height from its mean and `u` of the order of the standard deviation it gives the bound for
`boxSize` (`sizeBound_of`).  The mean over the clocks and the start is linear and keeps order, so no
inequality for integrals is needed. -/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Squeeze

variable {N m : ℕ} {a b p q k : ℝ}

theorem tame_mul {Ω I : Type*} {R : Rings Ω I} {f g : Ω → ℝ} (hf : R.Tame f) (hg : R.Tame g) :
    R.Tame fun y ↦ f y * g y := by
  intro x
  obtain ⟨C, B, hC, hB, h1⟩ := hf x
  obtain ⟨C', B', hC', hB', h2⟩ := hg x
  refine ⟨C * C', B * B', mul_nonneg hC hC', mul_nonneg hB hB', fun l ↦ ?_⟩
  rw [abs_mul, mul_pow]
  calc |f (R.run x l)| * |g (R.run x l)| ≤ (C * B ^ l.length) * (C' * B' ^ l.length) :=
        mul_le_mul (h1 l) (h2 l) (abs_nonneg _) (mul_nonneg hC (pow_nonneg hB _))
    _ = C * C' * (B ^ l.length * B' ^ l.length) := by ring

/-- The square of the deviation of the height from a number is tame. -/
theorem tame_deviation_sq (d : ℝ) :
    (boxRule N m a b p q k).Tame fun h : Front ↦ (((h 0 : ℤ) : ℝ) - d) ^ 2 := by
  have h1 : (boxRule N m a b p q k).Tame fun h : Front ↦ ((h 0 : ℤ) : ℝ) + -d :=
    Variance.tame_add tame_height (Rings.tame_const (-d))
  have e : (fun h : Front ↦ (((h 0 : ℤ) : ℝ) - d) ^ 2) =
      fun h ↦ (((h 0 : ℤ) : ℝ) + -d) * (((h 0 : ℤ) : ℝ) + -d) := funext fun h ↦ by ring
  rw [e]
  exact tame_mul h1 h1

/-- The deviation itself is tame. -/
theorem tame_deviation (d : ℝ) :
    (boxRule N m a b p q k).Tame fun h : Front ↦ |((h 0 : ℤ) : ℝ) - d| := by
  refine tame_linear (C := 1 + |d|) (by positivity) fun h ↦ ?_
  have h1 := Rings.abs_sub_le_add ((h 0 : ℤ) : ℝ) d
  have h2 := mul_nonneg (abs_nonneg d) (abs_nonneg ((h 0 : ℤ) : ℝ))
  rw [abs_abs]
  linarith

theorem abs_le_of_sq {u : ℝ} (hu : 0 < u) (x : ℝ) : |x| ≤ u / 2 + 1 / (2 * u) * x ^ 2 := by
  have h1 : 0 < 2 * u := by linarith
  have h2 : 1 / (2 * u) * (2 * u) = 1 := one_div_mul_cancel h1.ne'
  have h3 := mul_nonneg (one_div_pos.2 h1).le (sq_nonneg (|x| - u))
  have e : 1 / (2 * u) * (|x| - u) ^ 2 = 1 / (2 * u) * x ^ 2 - |x| + u / 2 := by
    rw [← sq_abs x]
    linear_combination (-|x| + u / 2) * h2
  linarith

/-- The size of the fluctuations is at most `u / 2 + spread / (2 * u)`, for every `u > 0`. -/
theorem boxSize_le_spread (hN : 0 < N) (m : ℕ) {c T u : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) (hu : 0 < u) :
    boxSize N (boxRule N m 0 0 (1 + c) c 0) T ≤
      u / 2 + 1 / (2 * u) * Variance.spread N m c T (T / 2) := by
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  have hR : (boxRule (L + 1) m 0 0 (1 + c) c 0).Nonneg := boxRule_nonneg (by linarith) hc le_rfl
  have h1 := tame_deviation_sq (N := L + 1) (m := m) (a := 0) (b := 0) (p := 1 + c) (q := c)
    (k := 0) (T / 2)
  have h2 : ∀ h : Front,
      (boxRule (L + 1) m 0 0 (1 + c) c 0).semi T (fun g ↦ |((g 0 : ℤ) : ℝ) - T / 2|) h ≤
        u / 2 + 1 / (2 * u) * (boxRule (L + 1) m 0 0 (1 + c) c 0).semi T
          (fun g ↦ (((g 0 : ℤ) : ℝ) - T / 2) ^ 2) h := by
    intro h
    rw [← Rings.semi_affine h1 (u / 2) (1 / (2 * u)) T h]
    exact Rings.semi_le_semi hR hT (tame_deviation (T / 2)) (h1.affine _ _)
      (fun g ↦ abs_le_of_sq hu _) h
  rw [boxSize, Variance.spread]
  refine (flat_mono fun h _ ↦ h2 h).trans (le_of_eq ?_)
  rw [flat_add, flat_const, flat_mul_left]

/-- **The size of the fluctuations is at most of the order `T ^ (1 / 3)`**, if the variance is at
most of the order `T ^ (2 / 3)`. -/
theorem sizeBound_of (hV : Variance.VarianceBound) : Variance.SizeBound := by
  obtain ⟨C, hC, h⟩ := hV
  refine ⟨(1 + C) / 2, by linarith, fun T hT ↦ ?_⟩
  obtain ⟨N₀, h0, h1⟩ := h T hT
  refine ⟨N₀, h0, fun N m hN c hc ↦ ?_⟩
  have hT0 : 0 < T := one_pos.trans_le hT
  have hc1 : 0 < 1 + 2 * c := by linarith
  have h2 := h1 N m hN c hc
  -- the square roots of the two factors
  have hr : 0 < T ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hT0 _
  have hs : 0 < √(1 + 2 * c) := Real.sqrt_pos.2 hc1
  have er : T ^ (2 / 3 : ℝ) = T ^ (1 / 3 : ℝ) * T ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hT0]
    norm_num
  have es := Real.mul_self_sqrt hc1.le
  have hu := mul_pos hs hr
  have h3 := boxSize_le_spread (h0.trans_le hN) m hc hT0.le hu
  rw [er, ← es] at h2
  have h4 : 0 < 2 * (√(1 + 2 * c) * T ^ (1 / 3 : ℝ)) := mul_pos two_pos hu
  have h5 := mul_le_mul_of_nonneg_left h2 (one_div_pos.2 h4).le
  have h6 := one_div_mul_cancel h4.ne'
  have e : 1 / (2 * (√(1 + 2 * c) * T ^ (1 / 3 : ℝ))) *
      (√(1 + 2 * c) * √(1 + 2 * c) * C * (T ^ (1 / 3 : ℝ) * T ^ (1 / 3 : ℝ))) =
        √(1 + 2 * c) * T ^ (1 / 3 : ℝ) * C / 2 := by
    linear_combination √(1 + 2 * c) * T ^ (1 / 3 : ℝ) * C / 2 * h6
  linarith

end FiniteRangeExclusion.Growth.Squeeze
