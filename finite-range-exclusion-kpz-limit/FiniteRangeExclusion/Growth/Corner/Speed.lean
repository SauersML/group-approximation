/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Corner.Moments
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Growth from a corner: the speed

`tanh x` differs from `x` by at most `|x| ^ 3 / 2` (`abs_tanh_sub_le`).  So for slopes of the order
`1 / ρ` the growth rate `(tanh a - tanh b) / 2` is `(a - b) / 2` up to an error of the order
`1 / ρ ^ 3`, and up to times of the order `ρ ^ 3` the exponential moments of the height, centred by
half the time, stay bounded (`scaled_moment`).
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace FiniteRangeExclusion.Growth.Corner

theorem sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y ↦ y * Real.cosh y - Real.sinh y) (y * Real.sinh y) y := by
    intro y
    have h := ((hasDerivAt_id' y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
    refine HasDerivAt.congr_deriv h ?_
    change 1 * Real.cosh y + y * Real.sinh y - Real.cosh y = y * Real.sinh y
    ring
  have mono : MonotoneOn (fun y ↦ y * Real.cosh y - Real.sinh y) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hd y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
    have hy' : 0 ≤ y := interior_subset hy
    rw [(hd y).deriv]
    exact mul_nonneg hy' (Real.sinh_nonneg_iff.2 hy')
  have h := mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp only [Real.sinh_zero, zero_mul, sub_zero] at h
  linarith

theorem abs_tanh_sub_of_nonneg {x : ℝ} (hx : 0 ≤ x) : |Real.tanh x - x| ≤ x ^ 3 / 2 := by
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  have upper : Real.tanh x ≤ x := by
    rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ hc]
    exact sinh_le_mul_cosh hx
  have h1 : Real.cosh x * (1 - x ^ 2 / 2) ≤ 1 := by
    have e1 : 1 - x ^ 2 / 2 ≤ Real.exp (-(x ^ 2 / 2)) := by
      have := Real.add_one_le_exp (-(x ^ 2 / 2))
      linarith
    calc Real.cosh x * (1 - x ^ 2 / 2) ≤ Real.cosh x * Real.exp (-(x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left e1 hc.le
      _ ≤ Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right (Real.cosh_le_exp_half_sq x) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have lower : x - x ^ 3 / 2 ≤ Real.tanh x := by
    rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ hc]
    have h2 : x ≤ Real.sinh x := Real.self_le_sinh_iff.2 hx
    have h3 : x * (Real.cosh x * (1 - x ^ 2 / 2)) ≤ x * 1 := mul_le_mul_of_nonneg_left h1 hx
    have e : (x - x ^ 3 / 2) * Real.cosh x = x * (Real.cosh x * (1 - x ^ 2 / 2)) := by ring
    rw [e]
    linarith
  have h3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
  rw [abs_le]
  constructor <;> linarith

theorem abs_tanh_sub_le (x : ℝ) : |Real.tanh x - x| ≤ |x| ^ 3 / 2 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact abs_tanh_sub_of_nonneg hx
  · have h := abs_tanh_sub_of_nonneg (neg_nonneg.2 hx)
    have e : Real.tanh (-x) - -x = -(Real.tanh x - x) := by
      rw [Real.tanh_neg]
      ring
    rw [e, abs_neg] at h
    rw [abs_of_nonpos hx]
    exact h

theorem speed : SpeedStatement := by
  intro a b
  have ha := abs_le.1 (abs_tanh_sub_le a)
  have hb := abs_le.1 (abs_tanh_sub_le b)
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- Slices at different sites, if their distance is at most `d`. -/
theorem slice_le (n : ℕ) (a b d : ℝ) (o y : Fin (n + 2))
    (hd : |((y : ℕ) : ℝ) - ((o : ℕ) : ℝ)| ≤ d) :
    slice n a b y ≤ Real.exp (d * (a ^ 2 + b ^ 2) / 2) * slice n a b o := by
  have hd' := abs_le.1 hd
  have ca : 1 ≤ Real.cosh a := Real.one_le_cosh a
  have cb : 1 ≤ Real.cosh b := Real.one_le_cosh b
  have pa : 0 < 2 * Real.cosh a := by linarith
  have pb : 0 < 2 * Real.cosh b := by linarith
  have key : ∀ (c c' : ℝ) (j : ℕ), (j : ℝ) ≤ d →
      (2 * Real.cosh c) ^ j ≤ Real.exp (d * (c ^ 2 + c' ^ 2) / 2) * 2 ^ j := by
    intro c c' j hj
    have h1 : Real.cosh c ^ j ≤ Real.exp (d * (c ^ 2 + c' ^ 2) / 2) := by
      calc Real.cosh c ^ j ≤ Real.exp (c ^ 2 / 2) ^ j :=
            pow_le_pow_left₀ (Real.cosh_pos c).le (Real.cosh_le_exp_half_sq c) j
        _ = Real.exp (j * (c ^ 2 / 2)) := (Real.exp_natCast_mul j _).symm
        _ ≤ Real.exp (d * (c ^ 2 + c' ^ 2) / 2) := by
            refine Real.exp_le_exp.2 ?_
            have h2 : (j : ℝ) * (c ^ 2 / 2) ≤ d * (c ^ 2 / 2) :=
              mul_le_mul_of_nonneg_right hj (by positivity)
            have h3 : 0 ≤ d * (c' ^ 2 / 2) :=
              mul_nonneg ((Nat.cast_nonneg j).trans hj) (by positivity)
            linarith
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have low : ∀ (c : ℝ) (j : ℕ), 1 ≤ Real.cosh c → (2 : ℝ) ^ j ≤ (2 * Real.cosh c) ^ j := by
    intro c j hc
    exact pow_le_pow_left₀ zero_le_two (by linarith) j
  have hy : (y : ℕ) ≤ n + 1 := Nat.le_of_lt_succ y.isLt
  have ho : (o : ℕ) ≤ n + 1 := Nat.le_of_lt_succ o.isLt
  rw [slice, slice]
  rcases le_total (o : ℕ) (y : ℕ) with h | h
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    have hj' : (j : ℝ) ≤ d := by
      have e : ((y : ℕ) : ℝ) = (o : ℕ) + j := by exact_mod_cast hj
      linarith [hd'.2]
    have e1 : n + 1 - (o : ℕ) = j + (n + 1 - (y : ℕ)) := by omega
    rw [e1, pow_add, hj, pow_add]
    have k1 := (key a b j hj').trans
      (mul_le_mul_of_nonneg_left (low b j cb) (Real.exp_pos _).le)
    have q1 : 0 ≤ (2 * Real.cosh a) ^ (o : ℕ) := (pow_pos pa _).le
    have q2 : 0 ≤ (2 * Real.cosh b) ^ (n + 1 - ((o : ℕ) + j)) := (pow_pos pb _).le
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k1 q1) q2
    calc _ ≤ _ := this
      _ = _ := by ring
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    have hj' : (j : ℝ) ≤ d := by
      have e : ((o : ℕ) : ℝ) = (y : ℕ) + j := by exact_mod_cast hj
      linarith [hd'.1]
    have e1 : n + 1 - (y : ℕ) = j + (n + 1 - (o : ℕ)) := by omega
    rw [e1, pow_add, hj, pow_add]
    have k1 := (key b a j hj').trans
      (mul_le_mul_of_nonneg_left (low a j ca) (Real.exp_pos _).le)
    rw [add_comm (b ^ 2) (a ^ 2)] at k1
    have q1 : 0 ≤ (2 * Real.cosh a) ^ (y : ℕ) := (pow_pos pa _).le
    have q2 : 0 ≤ (2 * Real.cosh b) ^ (n + 1 - ((y : ℕ) + j)) := (pow_pos pb _).le
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k1 q1) q2
    calc _ = _ := by ring
      _ ≤ _ := this
      _ = _ := by ring

/-- The growth factor, centred by half the time, on the scale `ρ`. -/
theorem growth_le (a b D ρ t : ℝ) (hρ : 1 ≤ ρ) (ht : 0 ≤ t) (htD : t ≤ D * ρ ^ 3) :
    |(Real.tanh (a / ρ) - Real.tanh (b / ρ)) / 2 * t - (a - b) / ρ * (t / 2)| ≤
      D * (|a| ^ 3 + |b| ^ 3) / 4 := by
  have hρ' : 0 < ρ := one_pos.trans_le hρ
  have h := speed (a / ρ) (b / ρ)
  have e1 : (Real.tanh (a / ρ) - Real.tanh (b / ρ)) / 2 * t - (a - b) / ρ * (t / 2) =
      ((Real.tanh (a / ρ) - Real.tanh (b / ρ)) / 2 - (a / ρ - b / ρ) / 2) * t := by
    ring
  have e2 : (|a / ρ| ^ 3 + |b / ρ| ^ 3) / 4 = (|a| ^ 3 + |b| ^ 3) / 4 / ρ ^ 3 := by
    rw [abs_div, abs_div, abs_of_pos hρ', div_pow, div_pow]
    ring
  rw [e1, abs_mul, abs_of_nonneg ht]
  rw [e2] at h
  have p3 : 0 < ρ ^ 3 := pow_pos hρ' 3
  calc |(Real.tanh (a / ρ) - Real.tanh (b / ρ)) / 2 - (a / ρ - b / ρ) / 2| * t ≤
        (|a| ^ 3 + |b| ^ 3) / 4 / ρ ^ 3 * (D * ρ ^ 3) :=
        mul_le_mul h htD ht (by positivity)
    _ = D * (|a| ^ 3 + |b| ^ 3) / 4 := by
        rw [div_mul_eq_mul_div, div_eq_iff p3.ne']
        ring

theorem scaled_moment : ScaledMomentStatement := by
  intro a b D _
  refine ⟨Real.exp (D * (|a| ^ 3 + |b| ^ 3) / 4) * Real.exp (D * (a ^ 2 + b ^ 2) / 2), ?_⟩
  intro ρ t n p P o y hρ ht htD hy ho hP
  have hρ' : 0 < ρ := one_pos.trans_le hρ
  have m := moment n p (a / ρ) (b / ρ) _ P o y ho hP
  have g := (abs_le.1 (growth_le a b D ρ t hρ ht htD)).2
  have s := slice_le n (a / ρ) (b / ρ) (D * ρ ^ 2) o y hy
  have e1 : D * ρ ^ 2 * ((a / ρ) ^ 2 + (b / ρ) ^ 2) / 2 = D * (a ^ 2 + b ^ 2) / 2 := by
    have p2 : ρ ^ 2 ≠ 0 := (pow_pos hρ' 2).ne'
    rw [div_pow, div_pow, ← add_div, div_left_inj' (two_ne_zero' ℝ), mul_assoc, ← mul_div_assoc,
      mul_div_cancel_left₀ _ p2]
  rw [e1] at s
  have e2 : ∀ h g : Height n p, P h g *
      ENNReal.ofReal (Real.exp ((a - b) / ρ * (g.val y - t / 2))) =
      ENNReal.ofReal (Real.exp (-((a - b) / ρ * (t / 2)))) *
        (P h g * ENNReal.ofReal (Real.exp ((a / ρ - b / ρ) * g.val y))) := by
    intro h g
    have e3 : Real.exp ((a - b) / ρ * (g.val y - t / 2)) =
        Real.exp (-((a - b) / ρ * (t / 2))) * Real.exp ((a / ρ - b / ρ) * g.val y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e3, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm]
  have e4 : ∀ h : {h : Height n p // h.val o = 0},
      ENNReal.ofReal (weight (a / ρ) (b / ρ) h.1) *
        ∑' g, P h.1 g * ENNReal.ofReal (Real.exp ((a - b) / ρ * (g.val y - t / 2))) =
      ENNReal.ofReal (Real.exp (-((a - b) / ρ * (t / 2)))) *
        (ENNReal.ofReal (weight (a / ρ) (b / ρ) h.1) *
          ∑' g, P h.1 g * ENNReal.ofReal (Real.exp ((a / ρ - b / ρ) * g.val y))) := by
    intro h
    rw [tsum_congr (e2 h.1), ENNReal.tsum_mul_left, mul_left_comm]
  rw [tsum_congr e4, ENNReal.tsum_mul_left, m, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal ?_
  have g' : -((a - b) / ρ * (t / 2)) + (Real.tanh (a / ρ) - Real.tanh (b / ρ)) / 2 * t ≤
      D * (|a| ^ 3 + |b| ^ 3) / 4 := by linarith
  calc Real.exp (-((a - b) / ρ * (t / 2)) + (Real.tanh (a / ρ) - Real.tanh (b / ρ)) / 2 * t) *
        slice n (a / ρ) (b / ρ) y ≤ Real.exp (D * (|a| ^ 3 + |b| ^ 3) / 4) *
          (Real.exp (D * (a ^ 2 + b ^ 2) / 2) * slice n (a / ρ) (b / ρ) o) :=
        mul_le_mul (Real.exp_le_exp.2 g') s (slice_pos _ _ _).le (Real.exp_pos _).le
    _ = _ := by ring

end FiniteRangeExclusion.Growth.Corner
