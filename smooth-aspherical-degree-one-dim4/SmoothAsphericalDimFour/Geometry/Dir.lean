/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The direction function of `lem:h`

`dir r w`, in `ℝ/ℤ`, is `arg(-w)/2π` for `|w| ≤ r`, is `0` for `|w| ≥ 2r` and `arg(-w)` small, turns
with `w` near `0`, and is smooth on `w ≠ 0` (`dir_smooth`).
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff Real

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

/-- The cut-off: `1` for `|w| ≤ r`, `0` for `|w| ≥ 2r`. -/
def chi (r : ℝ) (w : ℂ) : ℝ := Real.smoothTransition ((4 * r ^ 2 - Complex.normSq w) / (3 * r ^ 2))

/-- The odd function that is `0` for `|θ| ≤ 3π/8` and `θ/2π` for `|θ| ≥ 3π/4`. -/
def jay (θ : ℝ) : ℝ :=
  θ / (2 * π) * Real.smoothTransition ((θ ^ 2 - (3 * π / 8) ^ 2) / ((3 * π / 4) ^ 2 - (3 * π / 8) ^ 2))

/-- The real value of the direction with the angle `θ`. -/
def dirVal (r : ℝ) (w : ℂ) (θ : ℝ) : ℝ := chi r w * (θ / (2 * π)) + (1 - chi r w) * jay θ

/-- **The direction function.** -/
def dir (r : ℝ) (w : ℂ) : AddCircle (1 : ℝ) := (dirVal r w (-w).arg : ℝ)

theorem chi_eq_one {r : ℝ} (hr : 0 < r) {w : ℂ} (h : ‖w‖ ≤ r) : chi r w = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [one_le_div (by positivity), Complex.normSq_eq_norm_sq]
  have := pow_le_pow_left₀ (norm_nonneg w) h 2
  linarith

theorem chi_eq_zero {r : ℝ} (hr : 0 < r) {w : ℂ} (h : 2 * r ≤ ‖w‖) : chi r w = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
  rw [Complex.normSq_eq_norm_sq]
  have := pow_le_pow_left₀ (by positivity) h 2
  linarith

theorem jay_den_pos : (0 : ℝ) < (3 * π / 4) ^ 2 - (3 * π / 8) ^ 2 := by
  have := Real.pi_pos
  nlinarith

theorem jay_eq_zero {θ : ℝ} (h : |θ| ≤ 3 * π / 8) : jay θ = 0 := by
  have h1 : θ ^ 2 ≤ (3 * π / 8) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg θ) h 2
  rw [jay, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) jay_den_pos.le), mul_zero]

theorem jay_eq {θ : ℝ} (h : 3 * π / 4 ≤ |θ|) : jay θ = θ / (2 * π) := by
  have h1 : (3 * π / 4) ^ 2 ≤ θ ^ 2 := by
    rw [← sq_abs θ]
    exact pow_le_pow_left₀ (by positivity) h 2
  rw [jay, Real.smoothTransition.one_of_one_le ((one_le_div jay_den_pos).2 (by linarith)),
    mul_one]

theorem dirVal_of_big {r : ℝ} (w : ℂ) {θ : ℝ} (h : 3 * π / 4 ≤ |θ|) :
    dirVal r w θ = θ / (2 * π) := by
  rw [dirVal, jay_eq h]
  ring

/-- Near `0` the direction is the angle. -/
theorem dir_of_small {r : ℝ} (hr : 0 < r) {w : ℂ} (h : ‖w‖ ≤ r) :
    dir r w = (((-w).arg / (2 * π) : ℝ) : AddCircle (1 : ℝ)) := by
  rw [dir, dirVal, chi_eq_one hr h, sub_self, zero_mul, add_zero, one_mul]

theorem coe_arg_div (a b : ℝ) (h : (a : Real.Angle) = (b : Real.Angle)) :
    ((a / (2 * π) : ℝ) : AddCircle (1 : ℝ)) = ((b / (2 * π) : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have h2 : a / (2 * π) - b / (2 * π) = (k : ℝ) := by
    rw [← sub_div, hk]
    have := Real.pi_pos
    field_simp
  rw [← sub_eq_zero, ← AddCircle.coe_sub, h2, AddCircle.coe_eq_zero_iff]
  exact ⟨k, by simp⟩

/-- **The direction turns with `w`.** -/
theorem dir_turn {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) (h : ‖w‖ ≤ r) (s : ℝ) :
    dir r (Complex.exp ((s * (2 * π) : ℝ) * Complex.I) * w) = dir r w + (s : AddCircle (1 : ℝ)) := by
  have hn : ‖Complex.exp ((s * (2 * π) : ℝ) * Complex.I) * w‖ ≤ r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact h
  rw [dir_of_small hr h, dir_of_small hr hn, ← AddCircle.coe_add]
  have hs : ((-w).arg / (2 * π) + s) = ((-w).arg + s * (2 * π)) / (2 * π) := by
    have := Real.pi_pos
    field_simp
  rw [hs]
  refine coe_arg_div _ _ ?_
  have h1 : Complex.exp ((s * (2 * π) : ℝ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  rw [← mul_neg, Complex.arg_mul_coe_angle h1 (neg_ne_zero.2 hw), Complex.arg_exp_mul_I,
    Real.Angle.coe_add, add_comm]
  congr 1
  exact Real.Angle.coe_toIocMod _ _

theorem contDiff_chi (r : ℝ) : ContDiff ℝ ∞ (chi r) := by
  have hn : ContDiff ℝ ∞ fun w : ℂ => Complex.normSq w := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hn).div_const _)

theorem contDiff_jay : ContDiff ℝ ∞ jay := by
  refine (contDiff_id.div_const _).mul (Real.smoothTransition.contDiff.comp ?_)
  exact ((contDiff_id.pow 2).sub contDiff_const).div_const _

theorem contDiffAt_arg {z : ℂ} (hz : z ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ Complex.arg z := by
  have e : Complex.arg = fun z => (Complex.log z).im := funext fun z => (Complex.log_im z).symm
  rw [e]
  exact Complex.imCLM.contDiff.contDiffAt.comp z
    ((Complex.contDiffAt_log hz).restrict_scalars ℝ)

/-- **The direction is smooth away from `0`**: near each point it has a smooth lift. -/
theorem dir_smooth (r : ℝ) {w₀ : ℂ} (hw : w₀ ≠ 0) :
    ∃ f : ℂ → ℝ, (∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ f w) ∧
      ∀ᶠ w in 𝓝 w₀, dir r w = (f w : AddCircle (1 : ℝ)) := by
  by_cases h : -w₀ ∈ Complex.slitPlane
  · refine ⟨fun w => dirVal r w (-w).arg, ?_, Eventually.of_forall fun _ => rfl⟩
    have ho : ∀ᶠ w in 𝓝 w₀, -w ∈ Complex.slitPlane :=
      (Complex.isOpen_slitPlane.preimage continuous_neg).mem_nhds h
    refine ho.mono fun w hw => ?_
    have ha : ContDiffAt ℝ ∞ (fun w : ℂ => (-w).arg) w :=
      (contDiffAt_arg hw).comp w contDiff_neg.contDiffAt
    have hc := (contDiff_chi r).contDiffAt (x := w)
    exact (hc.mul (ha.div_const _)).add
      ((contDiffAt_const.sub hc).mul (contDiff_jay.contDiffAt.comp w ha))
  · have hpos : w₀ ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at h ⊢
      rw [not_or, not_lt, Ne, not_not, Complex.neg_re, Complex.neg_im, neg_eq_zero] at h
      refine Or.inl (lt_of_le_of_ne (by linarith [h.1]) fun e => hw ?_)
      exact Complex.ext e.symm h.2
    have h0 : w₀.arg = 0 := by
      refine Complex.arg_eq_zero_iff.2 ?_
      rw [Complex.mem_slitPlane_iff] at h
      rw [not_or, not_lt, Ne, not_not, Complex.neg_re, Complex.neg_im, neg_eq_zero] at h
      exact ⟨by linarith [h.1], h.2⟩
    refine ⟨fun w => w.arg / (2 * π) + 1 / 2,
      (Complex.isOpen_slitPlane.eventually_mem hpos).mono fun w hw =>
        ((contDiffAt_arg hw).div_const _).add contDiffAt_const, ?_⟩
    have hsmall : ∀ᶠ w in 𝓝 w₀, |w.arg| < π / 4 := by
      have := (contDiffAt_arg hpos).continuousAt.abs
      refine this.tendsto.eventually_lt_const ?_
      rw [h0, abs_zero]
      positivity
    filter_upwards [hsmall, Complex.isOpen_slitPlane.mem_nhds hpos] with w h1 h2
    have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero h2
    have hang : (((-w).arg : ℝ) : Real.Angle) = ((w.arg + π : ℝ) : Real.Angle) := by
      rw [Complex.arg_neg_coe_angle hw0, Real.Angle.coe_add]
    have hbig : 3 * π / 4 ≤ |(-w).arg| := by
      have hp := Real.pi_pos
      have h3 := abs_lt.1 h1
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
      have h4 := Complex.neg_pi_lt_arg (-w)
      have h5 := Complex.arg_le_pi (-w)
      have h6 : k = 0 ∨ k = -1 := by
        have h7 : (k : ℝ) < 1 := by
          by_contra hc
          have : 2 * π * 1 ≤ 2 * π * (k : ℝ) :=
            mul_le_mul_of_nonneg_left (not_lt.1 hc) (by positivity)
          linarith
        have h8 : (-2 : ℝ) < k := by
          by_contra hc
          have : 2 * π * (k : ℝ) ≤ 2 * π * (-2) :=
            mul_le_mul_of_nonneg_left (not_lt.1 hc) (by positivity)
          linarith
        have h9 : k < 1 := by exact_mod_cast h7
        have h10 : -2 < k := by exact_mod_cast h8
        omega
      rcases h6 with rfl | rfl
      · rw [Int.cast_zero, mul_zero, sub_eq_zero] at hk
        rw [hk, abs_of_pos (by linarith)]
        linarith
      · push_cast at hk
        rw [abs_of_neg (by linarith)]
        linarith
    rw [dir, dirVal_of_big w hbig, coe_arg_div _ _ hang]
    congr 1
    have := Real.pi_pos
    field_simp

end SmoothAsphericalDimFour.Geometry
