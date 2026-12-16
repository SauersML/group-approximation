import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Five functions on `[0, 4]`

The variable `t` is the square of the distance of an eigenvalue `w` of a unitary matrix from `1`, and
`dbl t = t * (4 - t)` is the same number for `w²`.  All functions are piecewise linear, with values in `[0, 1]`:

* `low` is `1` up to `1/2` and `0` from `9/10` on;
* `far` is `0` up to `5/2` and `1` from `7/2` on;
* `off` is `0` up to `1/4` and `1` from `1/2` on, and `mid = (1 - far) * off`, so that `off = mid + far`;
* `top` is `0` up to `9/10` and `1` from `93/100` on.

The point is that `dbl t ≥ 15/16` for `t` between `1/4` and `7/2`, that is, where `mid t ≠ 0`.
-/

namespace GroupApproximation.TwoTapes.Cheap

noncomputable section

/-- If `|w| = 1` and `t = |w - 1|²`, then `|w² - 1|² = dbl t`. -/
def dbl (t : ℝ) : ℝ := t * (4 - t)

theorem dbl_mem {t : ℝ} (h : t ∈ Set.Icc (0 : ℝ) 4) : dbl t ∈ Set.Icc (0 : ℝ) 4 := by
  obtain ⟨h0, h4⟩ := h
  refine ⟨mul_nonneg h0 (by linarith), ?_⟩
  show t * (4 - t) ≤ 4
  nlinarith [sq_nonneg (t - 2)]

/-- Between `1/4` and `7/2` the doubled number is at least `15/16`. -/
theorem le_dbl {t : ℝ} (h1 : 1 / 4 ≤ t) (h2 : t ≤ 7 / 2) : 15 / 16 ≤ dbl t := by
  show 15 / 16 ≤ t * (4 - t)
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

/-- `0` up to `a`, then linear, then `1` from `b` on. -/
def rise (a b t : ℝ) : ℝ := max 0 (min 1 ((t - a) / (b - a)))

section Rise

variable {a b t : ℝ}

theorem rise_nonneg : 0 ≤ rise a b t := le_max_left _ _

theorem rise_le_one : rise a b t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem rise_zero (hab : a < b) (h : t ≤ a) : rise a b t = 0 := by
  have h1 : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left ((min_le_right _ _).trans h1)

theorem rise_one (hab : a < b) (h : b ≤ t) : rise a b t = 1 := by
  have h1 : 1 ≤ (t - a) / (b - a) := (one_le_div (by linarith)).2 (by linarith)
  rw [rise, min_eq_left h1]
  exact max_eq_right zero_le_one

theorem rise_pos (hab : a < b) (h : a < t) : 0 < rise a b t :=
  lt_max_of_lt_right (lt_min one_pos (div_pos (sub_pos.2 h) (sub_pos.2 hab)))

theorem rise_cont (a b : ℝ) : Continuous (rise a b) := by
  have h : Continuous fun t : ℝ => max 0 (min 1 ((t - a) / (b - a))) := by fun_prop
  exact h

end Rise

/-- `1` up to `1/2` and `0` from `9/10` on. -/
def low (t : ℝ) : ℝ := 1 - rise (1 / 2) (9 / 10) t
/-- `0` up to `5/2` and `1` from `7/2` on. -/
def far (t : ℝ) : ℝ := rise (5 / 2) (7 / 2) t
/-- `0` up to `1/4` and `1` from `1/2` on. -/
def off (t : ℝ) : ℝ := rise (1 / 4) (1 / 2) t
/-- What is neither low nor far. -/
def mid (t : ℝ) : ℝ := (1 - far t) * off t
/-- `0` up to `9/10` and `1` from `93/100` on. -/
def top (t : ℝ) : ℝ := rise (9 / 10) (93 / 100) t

section Facts

variable {t : ℝ}

theorem low_eq_one (h : t ≤ 1 / 2) : low t = 1 := by rw [low, rise_zero (by norm_num) h, sub_zero]
theorem low_eq_zero (h : 9 / 10 ≤ t) : low t = 0 := by rw [low, rise_one (by norm_num) h, sub_self]
theorem far_eq_zero (h : t ≤ 5 / 2) : far t = 0 := rise_zero (by norm_num) h
theorem far_eq_one (h : 7 / 2 ≤ t) : far t = 1 := rise_one (by norm_num) h
theorem off_eq_zero (h : t ≤ 1 / 4) : off t = 0 := rise_zero (by norm_num) h
theorem off_eq_one (h : 1 / 2 ≤ t) : off t = 1 := rise_one (by norm_num) h
theorem top_eq_zero (h : t ≤ 9 / 10) : top t = 0 := rise_zero (by norm_num) h
theorem top_eq_one (h : 93 / 100 ≤ t) : top t = 1 := rise_one (by norm_num) h

theorem top_pos (h : 9 / 10 < t) : 0 < top t := rise_pos (by norm_num) h

theorem low_nonneg : 0 ≤ low t := sub_nonneg.2 rise_le_one
theorem low_le_one : low t ≤ 1 := sub_le_self _ rise_nonneg
theorem far_nonneg : 0 ≤ far t := rise_nonneg
theorem far_le_one : far t ≤ 1 := rise_le_one
theorem off_nonneg : 0 ≤ off t := rise_nonneg
theorem off_le_one : off t ≤ 1 := rise_le_one
theorem top_nonneg : 0 ≤ top t := rise_nonneg
theorem top_le_one : top t ≤ 1 := rise_le_one
theorem mid_nonneg : 0 ≤ mid t := mul_nonneg (sub_nonneg.2 far_le_one) off_nonneg
theorem mid_le_one : mid t ≤ 1 :=
  (mul_le_of_le_one_right (sub_nonneg.2 far_le_one) off_le_one).trans (sub_le_self _ far_nonneg)

theorem low_cont : Continuous low := continuous_const.sub (rise_cont _ _)
theorem far_cont : Continuous far := rise_cont _ _
theorem off_cont : Continuous off := rise_cont _ _
theorem mid_cont : Continuous mid := (continuous_const.sub far_cont).mul off_cont
theorem top_cont : Continuous top := rise_cont _ _

/-- Where `mid` is not `0`, the doubled number is large. -/
theorem mid_eq_zero (h : dbl t < 15 / 16) : mid t = 0 := by
  by_cases h1 : 1 / 4 ≤ t
  · by_cases h2 : t ≤ 7 / 2
    · exact absurd (le_dbl h1 h2) (not_le.2 h)
    · rw [mid, far_eq_one (not_le.1 h2).le, sub_self, zero_mul]
  · rw [mid, off_eq_zero (not_le.1 h1).le, mul_zero]

theorem half_le_add_low (h0 : 0 ≤ t) : 1 / 2 ≤ t + low t ^ 2 := by
  by_cases h : t ≤ 1 / 2
  · rw [low_eq_one h]
    linarith
  · have := sq_nonneg (low t)
    linarith [not_le.1 h]

theorem low_dbl_mul_mid : low (dbl t) * mid t = 0 := by
  by_cases h : 15 / 16 ≤ dbl t
  · rw [low_eq_zero (by linarith), zero_mul]
  · rw [mid_eq_zero (not_le.1 h), mul_zero]

theorem top_dbl_mul_mid : top (dbl t) * mid t = mid t := by
  by_cases h : 15 / 16 ≤ dbl t
  · rw [top_eq_one (by linarith), one_mul]
  · rw [mid_eq_zero (not_le.1 h), mul_zero]

theorem low_mul_far : low t * far t = 0 := by
  by_cases h : t ≤ 5 / 2
  · rw [far_eq_zero h, mul_zero]
  · rw [low_eq_zero (by linarith [not_le.1 h]), zero_mul]

theorem low_mul_top : low t * top t = 0 := by
  by_cases h : t ≤ 9 / 10
  · rw [top_eq_zero h, mul_zero]
  · rw [low_eq_zero (not_le.1 h).le, zero_mul]

theorem off_eq : off t = mid t + far t := by
  by_cases h : 1 / 2 ≤ t
  · rw [mid, off_eq_one h]
    ring
  · rw [mid, far_eq_zero (by linarith [not_le.1 h])]
    ring

theorem top_mul_off : top t * off t = top t := by
  by_cases h : t ≤ 9 / 10
  · rw [top_eq_zero h, zero_mul]
  · rw [off_eq_one (by linarith [not_le.1 h]), mul_one]

theorem far_le_top : far t ≤ top t := by
  by_cases h : t ≤ 5 / 2
  · rw [far_eq_zero h]
    exact top_nonneg
  · rw [top_eq_one (by linarith [not_le.1 h])]
    exact far_le_one

theorem sq_add_sq_le : mid t ^ 2 + far t ^ 2 ≤ 1 := by
  have h1 : mid t ≤ 1 - far t := mul_le_of_le_one_right (sub_nonneg.2 far_le_one) off_le_one
  have h2 : mid t ^ 2 ≤ (1 - far t) ^ 2 := pow_le_pow_left₀ mid_nonneg h1 2
  have h3 : 0 ≤ far t * (1 - far t) := mul_nonneg far_nonneg (sub_nonneg.2 far_le_one)
  nlinarith

theorem half_le_sum : 1 / 2 ≤ mid t ^ 2 + far t ^ 2 + low t ^ 2 := by
  by_cases h : t ≤ 1 / 2
  · rw [low_eq_one h]
    nlinarith [sq_nonneg (mid t), sq_nonneg (far t)]
  · have h1 : mid t = 1 - far t := by rw [mid, off_eq_one (not_le.1 h).le, mul_one]
    rw [h1]
    nlinarith [sq_nonneg (low t), sq_nonneg (2 * far t - 1)]

end Facts

end

end GroupApproximation.TwoTapes.Cheap
