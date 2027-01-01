/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Averages over long intervals do not see a shift

`unif` is the uniform distribution on `(0, 1]`, so `∫ r, u (T * r) ∂unif` is the average of `u` over
`(0, T]`.  If `u` and `v` are bounded and continuous and `u t - v (t + s)` tends to `0`, then the
averages of `u` and `v` over `(0, T]` come together as `T → ∞` (`tendsto_average_sub`).
-/

set_option autoImplicit false

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace QuaternionicCayleyMERigidity.Lib.Taut.Ergodic

/-- The uniform distribution on `(0, 1]`. -/
noncomputable def unif : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure unif :=
  ⟨by rw [unif, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩

theorem integral_unif (f : ℝ → ℝ) : ∫ r, f r ∂unif = ∫ r in (0 : ℝ)..1, f r := by
  rw [intervalIntegral.integral_of_le zero_le_one, unif]

theorem abs_integral_shift_le {v : ℝ → ℝ} (hv : Continuous v) {C : ℝ} (hC : ∀ t, |v t| ≤ C)
    (s : ℝ) {T : ℝ} (hT : 0 < T) :
    |(∫ r, v (T * r + s) ∂unif) - ∫ r, v (T * r) ∂unif| ≤ T⁻¹ * (2 * C * |s|) := by
  have h1 : ∫ r, v (T * r + s) ∂unif = T⁻¹ * ∫ t in s..T + s, v t := by
    rw [integral_unif fun r ↦ v (T * r + s), intervalIntegral.integral_comp_mul_add v hT.ne' s,
      mul_zero, zero_add, mul_one, smul_eq_mul]
  have h2 : ∫ r, v (T * r) ∂unif = T⁻¹ * ∫ t in (0 : ℝ)..T, v t := by
    rw [integral_unif fun r ↦ v (T * r), intervalIntegral.integral_comp_mul_left v hT.ne',
      mul_zero, mul_one, smul_eq_mul]
  have hi : ∀ a b : ℝ, IntervalIntegrable v volume a b := fun a b ↦ hv.intervalIntegrable a b
  have h3 : (∫ t in s..T + s, v t) - ∫ t in (0 : ℝ)..T, v t =
      (∫ t in s..(0 : ℝ), v t) - ∫ t in T + s..T, v t :=
    intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _)
  have h4 : ∀ a b : ℝ, |∫ t in a..b, v t| ≤ C * |b - a| := fun a b ↦ by
    rw [← Real.norm_eq_abs (∫ t in a..b, v t)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ ?_
    rw [Real.norm_eq_abs]
    exact hC t
  have h5 : |∫ t in s..(0 : ℝ), v t| ≤ C * |s| := by
    have h := h4 s 0
    rwa [zero_sub, abs_neg] at h
  have h6 : |∫ t in T + s..T, v t| ≤ C * |s| := by
    have h := h4 (T + s) T
    have h7 : T - (T + s) = -s := by ring
    rwa [h7, abs_neg] at h
  rw [h1, h2, ← mul_sub, h3, abs_mul, abs_of_pos (inv_pos.2 hT)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hT).le
  have h7 := abs_le.1 h5
  have h8 := abs_le.1 h6
  exact abs_le.2 ⟨by linarith [h7.1, h8.2], by linarith [h7.2, h8.1]⟩

/-- **Averages do not see a shift.** -/
theorem tendsto_average_sub {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) {C : ℝ}
    (huC : ∀ t, |u t| ≤ C) (hvC : ∀ t, |v t| ≤ C) {s : ℝ}
    (h : Tendsto (fun t ↦ u t - v (t + s)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∫ r, u ((n + 1) * r) ∂unif) - ∫ r, v ((n + 1) * r) ∂unif)
      atTop (𝓝 0) := by
  have hT : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hi1 : ∀ n : ℕ, Integrable (fun r : ℝ ↦ u ((n + 1) * r)) unif := fun n ↦
    Integrable.of_bound (hu.comp (continuous_const.mul continuous_id)).aestronglyMeasurable C
      (Eventually.of_forall fun _ ↦ huC _)
  have hi2 : ∀ n : ℕ, Integrable (fun r : ℝ ↦ v ((n + 1) * r + s)) unif := fun n ↦
    Integrable.of_bound (hv.comp ((continuous_const.mul continuous_id).add
      continuous_const)).aestronglyMeasurable C (Eventually.of_forall fun _ ↦ hvC _)
  have h1 : Tendsto (fun n : ℕ ↦ ∫ r, (u ((n + 1) * r) - v ((n + 1) * r + s)) ∂unif)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂unif := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C + C)
      (fun n ↦ ((hi1 n).sub (hi2 n)).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ Eventually.of_forall fun r ↦ (norm_sub_le _ _).trans (add_le_add (huC _) (hvC _))) ?_
    have hmem : ∀ᵐ r ∂unif, r ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hmem] with r hr
    exact h.comp (hT.atTop_mul_const hr.1)
  have h3 : Tendsto (fun n : ℕ ↦ (∫ r, v ((n + 1) * r + s) ∂unif) - ∫ r, v ((n + 1) * r) ∂unif)
      atTop (𝓝 0) := by
    have h4 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (2 * C * |s|)) atTop (𝓝 0) := by
      have h5 := (tendsto_inv_atTop_zero.comp hT).mul_const (2 * C * |s|)
      rw [zero_mul] at h5
      exact h5
    exact squeeze_zero_norm (fun n ↦ abs_integral_shift_le hv hvC s (by positivity)) h4
  have h6 := h1.add h3
  rw [add_zero] at h6
  refine h6.congr fun n ↦ ?_
  rw [integral_sub (hi1 n) (hi2 n)]
  exact sub_add_sub_cancel _ _ _

end QuaternionicCayleyMERigidity.Lib.Taut.Ergodic
