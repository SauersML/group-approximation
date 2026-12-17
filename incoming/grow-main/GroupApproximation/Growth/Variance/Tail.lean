import GroupApproximation.Growth.GrowthBound.Cut
import GroupApproximation.Growth.GrowthBound.Elementary
import GroupApproximation.Growth.GrowthBound.Moments
import GroupApproximation.Growth.Variance.Box
import GroupApproximation.Growth.Variance.TailStatement

/-!
# The lower tail of the height at the origin

`lower_tail` proves `LowerTail`.  The steps:

* The box is a window, and the rule with resting ends stays below every rule with moving ends.
* The start with the slopes of `a` and `b` lies above the minimum of two starts, with the slopes of
  `a`, `a + β` and of `b - β`, `b` (`riseMean_cut`).
* For these two the exponential moment with the exponent `-β` is known exactly (`riseMean_exp_sub`),
  if the ends move at the rates that belong to their slopes.  It is at most `exp (5 * K ^ 3)`, because
  `tanh x` differs from `x` by at most `|x| ^ 3`.
* From resting to moving ends the error is a constant times `err N T`, which tends to `0` as the box
  grows and the time is fixed.

For last passage percolation the exact exponential moments are due to E. Rains, arXiv:math/0004082,
and the way from them and from the minimum of two starts to the tail is due to E. Emrah, C. Janjigian
and T. Seppäläinen, arXiv:2004.04285, Lemma 4.3.
-/

set_option autoImplicit false

open Finset

namespace GroupApproximation.Growth.Variance

theorem abs_tanh_sub_le (x : ℝ) : |Real.tanh x - x| ≤ |x| ^ 3 := by
  rcases le_total 0 x with h | h
  · have h1 := tanh_le_self h
    have h2 := sub_cube_le_tanh h
    rw [abs_of_nonneg h, abs_of_nonpos (by linarith)]
    linarith
  · have h0 : 0 ≤ -x := neg_nonneg.2 h
    have h1 := tanh_le_self h0
    have h2 := sub_cube_le_tanh h0
    rw [Real.tanh_neg] at h1 h2
    rw [abs_of_nonpos h, abs_of_nonneg (by linarith)]
    linarith

/-- The exponent in the exact moment. -/
theorem slope_gain_le {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    y - x - (Real.tanh y - Real.tanh x) ≤ A ^ 3 + B ^ 3 := by
  have h1 := (abs_le.1 (abs_tanh_sub_le x)).2
  have h2 := (abs_le.1 (abs_tanh_sub_le y)).1
  have h3 := pow_le_pow_left₀ (abs_nonneg x) hx 3
  have h4 := pow_le_pow_left₀ (abs_nonneg y) hy 3
  linarith

theorem Mild.neg {F : ℤ → ℝ} (hF : Mild F) : Mild fun u ↦ -1 * F u := by
  obtain ⟨a, b, ha, h⟩ := hF
  refine ⟨a, b, ha, fun u K hK h1 h2 ↦ ?_⟩
  rw [abs_mul, abs_neg, abs_one, one_mul]
  exact h u K hK h1 h2

section Window

variable {M : ℕ} {q r β d T : ℝ}

/-- Moving ends only raise the height. -/
theorem riseMean_exp_opened_le (hM : 0 < M) {l l' : ℝ} (hl : 0 ≤ l) (hl' : 0 ≤ l')
    (hq : 0 ≤ q ∧ q ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1) (hT : 0 ≤ T) (hβ : 0 ≤ β) :
    riseMean M q r (opened (2 * M) l l') T (fun u ↦ Real.exp (-β * (u - d))) ≤
      riseMean M q r (frozen (2 * M)) T fun u ↦ Real.exp (-β * (u - d)) := by
  have hm : Monotone fun u : ℤ ↦ -1 * Real.exp (-β * ((u : ℝ) - d)) := by
    intro u v huv
    have h1 : (u : ℝ) ≤ v := Int.cast_le.2 huv
    have h2 : Real.exp (-β * ((v : ℝ) - d)) ≤ Real.exp (-β * ((u : ℝ) - d)) := by
      refine Real.exp_le_exp.2 ?_
      have h3 := mul_le_mul_of_nonneg_left h1 hβ
      linarith
    change -1 * Real.exp (-β * ((u : ℝ) - d)) ≤ -1 * Real.exp (-β * ((v : ℝ) - d))
    linarith
  have h := riseMean_frozen_le_of_mono (T := T) hM hl hl' hq hr hT (mild_exp (-β) d).neg hm
  rw [riseMean_mul_left M q r (frozen (2 * M)) T (-1) fun u : ℤ ↦ Real.exp (-β * ((u : ℝ) - d)),
    riseMean_mul_left M q r (opened (2 * M) l l') T (-1) fun u : ℤ ↦
      Real.exp (-β * ((u : ℝ) - d))] at h
  linarith

/-- The exact moment, for the rule with resting ends, up to a small error. -/
theorem riseMean_exp_frozen_le (hM : 0 < M) (hT : 0 ≤ T) (hβ : 0 ≤ β) {x y : ℝ} (hxy : x - y = -β) :
    riseMean M (stepUp x) (stepUp y) (frozen (2 * M)) T (fun u ↦ Real.exp (-β * (u - T / 2))) ≤
      Real.exp ((y - x - (Real.tanh y - Real.tanh x)) / 2 * T) +
        Real.exp (β * (T / 2)) * err M T := by
  have h1 := riseMean_frozen_le (T := T) hM (stepUp_mem (-x)) (stepUp_mem y) (stepUp_mem x)
    (stepUp_mem y) hT (mild_exp (-β) (T / 2)) (mild_exp (-β) (T / 2)) (Real.exp_pos (β * (T / 2))).le
    fun u v hu _ ↦ by
      have e : ∀ w : ℤ, Real.exp (-β * ((w : ℝ) - T / 2)) =
          Real.exp (β * (T / 2)) * Real.exp (-(β * w)) := fun w ↦ by
        rw [← Real.exp_add]
        congr 1
        ring
      have h2 := mul_le_mul_of_nonneg_left (exp_neg_int_le hβ (v := v) hu)
        (Real.exp_pos (β * (T / 2))).le
      have h3 : (u - v) ^ 2 = (v - u) ^ 2 := by ring
      rw [mul_add, h3] at h2
      rw [e u, e v]
      exact h2
  rw [riseMean_exp_sub hM hxy T (T / 2)] at h1
  refine h1.trans (add_le_add (Real.exp_le_exp.2 (le_of_eq ?_)) le_rfl)
  have h4 : y - x = β := by linarith
  rw [h4]
  ring

end Window

/-- **The lower tail.** -/
theorem lower_tail : LowerTail := by
  intro K₀
  obtain ⟨A, hA⟩ : ∃ A, A = |K₀| := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact abs_nonneg _
  refine ⟨2 * Real.exp (5 * A ^ 3) + 1, fun T hT ↦ ?_⟩
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = T ^ (-(1 / 3) : ℝ) := ⟨_, rfl⟩
  have τ0 : 0 < τ := by
    rw [hτ]
    exact Real.rpow_pos_of_pos hT0 _
  have τ1 : τ ≤ 1 := by
    rw [hτ]
    exact Real.rpow_le_one_of_one_le_of_nonpos hT (by norm_num)
  have τ3 : τ ^ 3 * T = 1 := by
    have e : (-(1 / 3) : ℝ) * ((3 : ℕ) : ℝ) = -1 := by norm_num
    rw [hτ, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le, e, Real.rpow_neg_one,
      inv_mul_cancel₀ hT0.ne']
  -- the size of the box
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (A * (T / 2)) * (Real.exp (4 * T) * 8) := ⟨_, rfl⟩
  have c0 : 0 < c := by
    rw [hc]
    exact mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) (by norm_num))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.2 (mul_pos two_pos c0))
    (one_half_lt_one : (1 / 2 : ℝ) < 1)
  refine ⟨n + 1, Nat.succ_pos n, fun N m hN a b a' b' β ha hb hβ hβ' ↦ ?_⟩
  rw [← hτ] at ha hb hβ'
  have hN0 : 0 < N := (Nat.succ_pos n).trans_le hN
  have hK : K₀ * τ ≤ A * τ := by
    rw [hA]
    exact mul_le_mul_of_nonneg_right (le_abs_self K₀) τ0.le
  have ha1 := ha.trans hK
  have hb1 := hb.trans hK
  have hβ1 := hβ'.trans hK
  have hβA : β ≤ A := hβ1.trans (mul_le_of_le_one_right hA0 τ1)
  have hsmall : Real.exp (β * (T / 2)) * err N T ≤ 1 / 2 := by
    have h1 : Real.exp (β * (T / 2)) ≤ Real.exp (A * (T / 2)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hβA (by linarith))
    have h2 : (1 / 2 : ℝ) ^ N ≤ (1 / 2) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h3 : c * (1 / 2 : ℝ) ^ N ≤ 1 / 2 := by
      have h4 := mul_le_mul_of_nonneg_left (h2.trans hn.le) c0.le
      have h5 : c * (1 / (2 * c)) = 1 / 2 := by
        rw [mul_one_div, div_eq_div_iff (mul_pos two_pos c0).ne' two_ne_zero]
        ring
      rwa [h5] at h4
    have h6 : Real.exp (A * (T / 2)) * err N T = c * (1 / 2) ^ N := by
      rw [err, hc]
      ring
    have h7 : 0 ≤ err N T := by
      unfold err
      positivity
    calc Real.exp (β * (T / 2)) * err N T ≤ Real.exp (A * (T / 2)) * err N T :=
          mul_le_mul_of_nonneg_right h1 h7
      _ ≤ 1 / 2 := by rwa [h6]
  -- the two exact moments
  have hexp : ∀ x y : ℝ, x - y = -β → |x| ≤ A * τ ∧ |y| ≤ 2 * (A * τ) ∨
      |x| ≤ 2 * (A * τ) ∧ |y| ≤ A * τ →
      riseMean N (stepUp x) (stepUp y) (frozen (2 * N)) T
        (fun u ↦ Real.exp (-β * (u - T / 2))) ≤ Real.exp (5 * A ^ 3) + 1 / 2 := by
    intro x y hxy h
    refine (riseMean_exp_frozen_le hN0 hT0.le hβ hxy).trans
      (add_le_add (Real.exp_le_exp.2 ?_) hsmall)
    have h1 : y - x - (Real.tanh y - Real.tanh x) ≤ 9 * (A ^ 3 * τ ^ 3) := by
      rcases h with h | h
      · exact (slope_gain_le h.1 h.2).trans (le_of_eq (by ring))
      · exact (slope_gain_le h.1 h.2).trans (le_of_eq (by ring))
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ T / 2)
    have h3 : 9 * (A ^ 3 * τ ^ 3) * (T / 2) = 9 / 2 * A ^ 3 := by
      linear_combination 9 / 2 * A ^ 3 * τ3
    have h4 : 0 ≤ A ^ 3 := pow_nonneg hA0 3
    calc (y - x - (Real.tanh y - Real.tanh x)) / 2 * T
        = (y - x - (Real.tanh y - Real.tanh x)) * (T / 2) := by ring
      _ ≤ 9 * (A ^ 3 * τ ^ 3) * (T / 2) := h2
      _ ≤ 5 * A ^ 3 := by linarith
  have habs : ∀ x : ℝ, |x| ≤ A * τ → |x + β| ≤ 2 * (A * τ) ∧ |x - β| ≤ 2 * (A * τ) := by
    intro x hx
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have m1 := hexp a (a + β) (by ring) (Or.inl ⟨ha1, (habs a ha1).1⟩)
  have m2 := hexp (b - β) b (by ring) (Or.inr ⟨(habs b hb1).2, hb1⟩)
  -- together
  rw [box_mean hN0 m a b a' b' T (mild_exp (-β) (T / 2))]
  have h1 := riseMean_exp_opened_le (d := T / 2) hN0 (stepUp_mem (-a')).1 (stepUp_mem b').1
    (stepUp_mem a) (stepUp_mem b) hT0.le hβ
  have h2 := riseMean_cut (M := N) (stepUp_mem a) (stepUp_mem b) (stepUp_mem (b - β))
    (stepUp_mem (a + β)) hβ hT0.le (T / 2)
  linarith

end GroupApproximation.Growth.Variance
