/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Bary.Statement
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Module

/-!
# Busemann functions of the ball: explicit formulas

The Busemann function along a line through the centre is half the logarithm of a sum of three
exponential functions with coefficients that are not negative. So it lies above its tangents
(`busemann_line`). The gradient and the second derivative are explicit (`grad`, `hessAt`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal

namespace HyperbolicLatticeCouplings.Lib.Taut.Bary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
theorem norm_bd (ξ : Boundary V) : ‖(ξ : V)‖ = 1 := norm_eq_of_mem_sphere ξ

omit [InnerProductSpace ℝ V] in
theorem one_sub_sq_pos {y : V} (hy : y ∈ ball (0 : V) 1) : 0 < 1 - ‖y‖ ^ 2 := by
  have h := mem_ball_zero_iff.1 hy
  nlinarith [norm_nonneg y]

omit [InnerProductSpace ℝ V] in
theorem zero_mem_ball : (0 : V) ∈ ball (0 : V) 1 := mem_ball_self one_pos

theorem tanh_smul_mem {v : V} (hv : ‖v‖ = 1) (s : ℝ) : Real.tanh s • v ∈ ball (0 : V) 1 := by
  rw [mem_ball_zero_iff, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_lt]
  exact ⟨Real.neg_one_lt_tanh s, Real.tanh_lt_one s⟩

/-- Every point of the ball except the centre is `tanh s • v` with `s > 0` and a unit vector `v`. -/
theorem exists_tanh_smul {y : V} (hy : y ∈ ball (0 : V) 1)
    (h0 : y ≠ 0) : ∃ (s : ℝ) (v : V), 0 < s ∧ ‖v‖ = 1 ∧ y = Real.tanh s • v := by
  have h1 := mem_ball_zero_iff.1 hy
  have h2 := norm_pos_iff.2 h0
  refine ⟨Real.artanh ‖y‖, ‖y‖⁻¹ • y, Real.artanh_pos ⟨h2, h1⟩, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h2.ne']
  · rw [Real.tanh_artanh ⟨by linarith, h1⟩, smul_smul, mul_inv_cancel₀ h2.ne', one_smul]

/-! ### Sums of three exponentials -/

theorem exp_line_le (a s₀ s m : ℝ) :
    Real.exp (a * s₀) * (Real.exp (m * (s - s₀)) * ((a - m) * (s - s₀) + 1)) ≤
      Real.exp (a * s) := by
  have h : Real.exp (a * s) =
      Real.exp (a * s₀) * (Real.exp (m * (s - s₀)) * Real.exp ((a - m) * (s - s₀))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [h]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
    (Real.exp_pos _).le) (Real.exp_pos _).le

theorem exp_line_lt {a s₀ s m : ℝ} (h0 : (a - m) * (s - s₀) ≠ 0) :
    Real.exp (a * s₀) * (Real.exp (m * (s - s₀)) * ((a - m) * (s - s₀) + 1)) <
      Real.exp (a * s) := by
  have h : Real.exp (a * s) =
      Real.exp (a * s₀) * (Real.exp (m * (s - s₀)) * Real.exp ((a - m) * (s - s₀))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [h]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (Real.add_one_lt_exp h0)
    (Real.exp_pos _)) (Real.exp_pos _)

/-- `A e^(2s) + B e^(-2s) + C` lies above the exponential function with the same value and the same
logarithmic derivative at `s₀`. -/
theorem expSum_le {A B C s₀ s m : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hm : 2 * (A * Real.exp (2 * s₀) - B * Real.exp (-2 * s₀)) =
      m * (A * Real.exp (2 * s₀) + B * Real.exp (-2 * s₀) + C)) :
    (A * Real.exp (2 * s₀) + B * Real.exp (-2 * s₀) + C) * Real.exp (m * (s - s₀)) ≤
      A * Real.exp (2 * s) + B * Real.exp (-2 * s) + C := by
  have h1 := mul_le_mul_of_nonneg_left (exp_line_le 2 s₀ s m) hA
  have h2 := mul_le_mul_of_nonneg_left (exp_line_le (-2) s₀ s m) hB
  have h3 := mul_le_mul_of_nonneg_left (exp_line_le 0 s₀ s m) hC
  simp only [zero_mul, Real.exp_zero] at h3
  have key : (A * Real.exp (2 * s₀) + B * Real.exp (-2 * s₀) + C) * Real.exp (m * (s - s₀)) =
      A * (Real.exp (2 * s₀) * (Real.exp (m * (s - s₀)) * ((2 - m) * (s - s₀) + 1))) +
      B * (Real.exp (-2 * s₀) * (Real.exp (m * (s - s₀)) * ((-2 - m) * (s - s₀) + 1))) +
      C * (1 * (Real.exp (m * (s - s₀)) * ((0 - m) * (s - s₀) + 1))) := by
    linear_combination (-(Real.exp (m * (s - s₀)) * (s - s₀))) * hm
  rw [key]
  linarith

theorem expSum_lt {A B C s₀ s m : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 ≤ C) (hs : s ≠ s₀)
    (hm : 2 * (A * Real.exp (2 * s₀) - B * Real.exp (-2 * s₀)) =
      m * (A * Real.exp (2 * s₀) + B * Real.exp (-2 * s₀) + C)) :
    (A * Real.exp (2 * s₀) + B * Real.exp (-2 * s₀) + C) * Real.exp (m * (s - s₀)) <
      A * Real.exp (2 * s) + B * Real.exp (-2 * s) + C := by
  have hs' : s - s₀ ≠ 0 := sub_ne_zero.2 hs
  have h1 := mul_le_mul_of_nonneg_left (exp_line_le 2 s₀ s m) hA.le
  have h2 := mul_le_mul_of_nonneg_left (exp_line_le (-2) s₀ s m) hB.le
  have h3 := mul_le_mul_of_nonneg_left (exp_line_le 0 s₀ s m) hC
  simp only [zero_mul, Real.exp_zero] at h3
  have key : (A * Real.exp (2 * s₀) + B * Real.exp (-2 * s₀) + C) * Real.exp (m * (s - s₀)) =
      A * (Real.exp (2 * s₀) * (Real.exp (m * (s - s₀)) * ((2 - m) * (s - s₀) + 1))) +
      B * (Real.exp (-2 * s₀) * (Real.exp (m * (s - s₀)) * ((-2 - m) * (s - s₀) + 1))) +
      C * (1 * (Real.exp (m * (s - s₀)) * ((0 - m) * (s - s₀) + 1))) := by
    linear_combination (-(Real.exp (m * (s - s₀)) * (s - s₀))) * hm
  rw [key]
  by_cases h : m = 2
  · have h4 : (-2 - m) * (s - s₀) ≠ 0 := mul_ne_zero (by rw [h]; norm_num) hs'
    have h5 := mul_lt_mul_of_pos_left (exp_line_lt h4) hB
    linarith
  · have h4 : (2 - m) * (s - s₀) ≠ 0 := mul_ne_zero (sub_ne_zero.2 (Ne.symm h)) hs'
    have h5 := mul_lt_mul_of_pos_left (exp_line_lt h4) hA
    linarith

namespace Lines

variable (L : Lines V) (ξ : Boundary V)

/-! ### The projections -/

theorem inner_proj_self (y : V) : ⟪L.proj ξ y, y⟫ = ‖L.proj ξ y‖ ^ 2 := by
  have h := L.symm ξ y (L.proj ξ y)
  rw [L.idem, real_inner_self_eq_norm_sq] at h
  rw [h, real_inner_comm]

theorem norm_proj_le (y : V) : ‖L.proj ξ y‖ ≤ ‖y‖ := by
  have h := real_inner_le_norm (L.proj ξ y) y
  rw [L.inner_proj_self] at h
  by_contra hlt'
  have hlt := not_le.1 hlt'
  nlinarith [norm_nonneg y, norm_nonneg (L.proj ξ y)]

theorem inner_proj_bd (y : V) : ⟪(ξ : V), L.proj ξ y⟫ = ⟪(ξ : V), y⟫ := by
  rw [← L.symm, L.self]

theorem abs_inner_le_norm_proj (y : V) : |⟪(ξ : V), y⟫| ≤ ‖L.proj ξ y‖ := by
  have h := abs_real_inner_le_norm (ξ : V) (L.proj ξ y)
  rwa [L.inner_proj_bd, norm_bd, one_mul] at h

theorem inner_sq_le_norm_proj_sq (y : V) : ⟪(ξ : V), y⟫ ^ 2 ≤ ‖L.proj ξ y‖ ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (L.abs_inner_le_norm_proj ξ y) 2

/-- The vector `ξ - P_ξ y`. -/
noncomputable def gap (y : V) : V := (ξ : V) - L.proj ξ y

theorem gap_zero : L.gap ξ 0 = ξ := by simp [gap]

theorem proj_gap (y : V) : L.proj ξ (L.gap ξ y) = L.gap ξ y := by
  simp only [gap, map_sub, L.self, L.idem]

theorem inner_gap_proj (y w : V) : ⟪L.gap ξ y, L.proj ξ w⟫ = ⟪L.gap ξ y, w⟫ := by
  rw [← L.symm, L.proj_gap]

theorem norm_gap_sq (y : V) :
    ‖L.gap ξ y‖ ^ 2 = 1 - 2 * ⟪(ξ : V), y⟫ + ‖L.proj ξ y‖ ^ 2 := by
  rw [gap, norm_sub_sq_real, L.inner_proj_bd, norm_bd, one_pow]

theorem one_sub_norm_le_gap (y : V) : 1 - ‖y‖ ≤ ‖L.gap ξ y‖ := by
  have h := norm_sub_norm_le (ξ : V) (L.proj ξ y)
  rw [norm_bd] at h
  have h' := L.norm_proj_le ξ y
  unfold gap
  linarith

theorem one_sub_inner_le_gap (y : V) : 1 - ⟪(ξ : V), y⟫ ≤ ‖L.gap ξ y‖ := by
  have h := real_inner_le_norm (ξ : V) (L.gap ξ y)
  rw [norm_bd, one_mul] at h
  have h' : ⟪(ξ : V), L.gap ξ y⟫ = 1 - ⟪(ξ : V), y⟫ := by
    rw [gap, inner_sub_right, L.inner_proj_bd, real_inner_self_eq_norm_sq, norm_bd, one_pow]
  linarith

variable {ξ} in
theorem gap_pos {y : V} (hy : y ∈ ball (0 : V) 1) : 0 < ‖L.gap ξ y‖ := by
  have h := L.one_sub_norm_le_gap ξ y
  have h' := mem_ball_zero_iff.1 hy
  linarith

theorem busemann_eq (y : V) :
    L.busemann ξ y = Real.log ‖L.gap ξ y‖ - Real.log (1 - ‖y‖ ^ 2) / 2 := rfl

theorem busemann_zero : L.busemann ξ 0 = 0 := by
  rw [busemann_eq, gap_zero, norm_bd]
  simp

/-! ### Busemann functions on lines through the centre -/

/-- The sum of three exponentials. -/
theorem lineSum_eq (v : V) (s : ℝ) :
    (1 - 2 * ⟪(ξ : V), v⟫ + ‖L.proj ξ v‖ ^ 2) / 4 * Real.exp (2 * s) +
        (1 + 2 * ⟪(ξ : V), v⟫ + ‖L.proj ξ v‖ ^ 2) / 4 * Real.exp (-2 * s) +
        (1 - ‖L.proj ξ v‖ ^ 2) / 2 =
      (Real.cosh s * ‖L.gap ξ (Real.tanh s • v)‖) ^ 2 := by
  have hc : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  have h1 : Real.cosh s ^ 2 * (1 - 2 * (Real.sinh s / Real.cosh s * ⟪(ξ : V), v⟫) +
        (Real.sinh s / Real.cosh s) ^ 2 * ‖L.proj ξ v‖ ^ 2) =
      Real.cosh s ^ 2 - 2 * ⟪(ξ : V), v⟫ * (Real.sinh s * Real.cosh s) +
        Real.sinh s ^ 2 * ‖L.proj ξ v‖ ^ 2 := by
    field_simp
  have h2 : Real.exp (2 * s) = Real.exp s ^ 2 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have h3 : Real.exp (-2 * s) = Real.exp (-s) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h4 : Real.exp s * Real.exp (-s) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [mul_pow, L.norm_gap_sq, real_inner_smul_right, map_smul, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, Real.tanh_eq_sinh_div_cosh, h1, Real.cosh_eq, Real.sinh_eq, h2, h3]
  linear_combination (-(1 - ‖L.proj ξ v‖ ^ 2) / 2) * h4

theorem busemann_tanh {v : V} (hv : ‖v‖ = 1) (s : ℝ) :
    L.busemann ξ (Real.tanh s • v) = Real.log
      ((1 - 2 * ⟪(ξ : V), v⟫ + ‖L.proj ξ v‖ ^ 2) / 4 * Real.exp (2 * s) +
        (1 + 2 * ⟪(ξ : V), v⟫ + ‖L.proj ξ v‖ ^ 2) / 4 * Real.exp (-2 * s) +
        (1 - ‖L.proj ξ v‖ ^ 2) / 2) / 2 := by
  have hc := Real.cosh_pos s
  have hg : 0 < ‖L.gap ξ (Real.tanh s • v)‖ := L.gap_pos (tanh_smul_mem hv s)
  have h1 : 1 - ‖Real.tanh s • v‖ ^ 2 = (Real.cosh s ^ 2)⁻¹ := by
    have h := Real.cosh_sq s
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs, Real.tanh_eq_sinh_div_cosh]
    field_simp
    linarith
  rw [L.lineSum_eq ξ v s, busemann_eq, h1, Real.log_inv, Real.log_pow, Real.log_pow,
    Real.log_mul hc.ne' hg.ne']
  push_cast
  ring

/-- On a line through the centre a Busemann function lies above its tangents, strictly so unless
the line ends in its boundary point. -/
theorem busemann_line {v : V} (hv : ‖v‖ = 1) (s₀ : ℝ) :
    ∃ m : ℝ, (s₀ = 0 → m = -⟪(ξ : V), v⟫) ∧
      (∀ s, L.busemann ξ (Real.tanh s₀ • v) + m * (s - s₀) ≤
        L.busemann ξ (Real.tanh s • v)) ∧
      ((ξ : V) ≠ v → (ξ : V) ≠ -v → ∀ s, s ≠ s₀ →
        L.busemann ξ (Real.tanh s₀ • v) + m * (s - s₀) < L.busemann ξ (Real.tanh s • v)) := by
  have hac := L.inner_sq_le_norm_proj_sq ξ v
  have hc1 : ‖L.proj ξ v‖ ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (L.norm_proj_le ξ v) 2
    rwa [hv, one_pow] at h
  have hS : ∀ s : ℝ, 0 < (1 - 2 * ⟪(ξ : V), v⟫ + ‖L.proj ξ v‖ ^ 2) / 4 * Real.exp (2 * s) +
      (1 + 2 * ⟪(ξ : V), v⟫ + ‖L.proj ξ v‖ ^ 2) / 4 * Real.exp (-2 * s) +
      (1 - ‖L.proj ξ v‖ ^ 2) / 2 := fun s => by
    rw [L.lineSum_eq ξ v s]
    exact pow_pos (mul_pos (Real.cosh_pos s) (L.gap_pos (tanh_smul_mem hv s))) 2
  have ha1 : (ξ : V) ≠ v → ⟪(ξ : V), v⟫ ≠ 1 := fun h h' =>
    h ((inner_eq_one_iff_of_norm_eq_one (norm_bd ξ) hv).1 h')
  have hv' : ‖-v‖ = 1 := by rw [norm_neg, hv]
  have ha2 : (ξ : V) ≠ -v → ⟪(ξ : V), v⟫ ≠ -1 := fun h h' => by
    have h3 : ⟪(ξ : V), -v⟫ = 1 := by rw [inner_neg_right, h', neg_neg]
    exact h ((inner_eq_one_iff_of_norm_eq_one (norm_bd ξ) hv').1 h3)
  simp only [L.busemann_tanh ξ hv]
  set a := ⟪(ξ : V), v⟫ with ha
  set c := ‖L.proj ξ v‖ ^ 2 with hc
  have hA : 0 ≤ (1 - 2 * a + c) / 4 := by nlinarith [sq_nonneg (1 - a)]
  have hB : 0 ≤ (1 + 2 * a + c) / 4 := by nlinarith [sq_nonneg (1 + a)]
  have hC : 0 ≤ (1 - c) / 2 := by linarith
  set S₀ := (1 - 2 * a + c) / 4 * Real.exp (2 * s₀) + (1 + 2 * a + c) / 4 * Real.exp (-2 * s₀) +
    (1 - c) / 2 with hS₀
  have hS₀pos : 0 < S₀ := hS s₀
  set m := 2 * ((1 - 2 * a + c) / 4 * Real.exp (2 * s₀) -
    (1 + 2 * a + c) / 4 * Real.exp (-2 * s₀)) / S₀ with hm
  have hm' : 2 * ((1 - 2 * a + c) / 4 * Real.exp (2 * s₀) -
      (1 + 2 * a + c) / 4 * Real.exp (-2 * s₀)) = m * S₀ := by
    rw [hm, div_mul_cancel₀ _ hS₀pos.ne']
  refine ⟨m / 2, fun h0 => ?_, fun s => ?_, fun h1 h2 s hs => ?_⟩
  · have hone : S₀ = 1 := by
      rw [hS₀, h0]
      simp only [mul_zero, Real.exp_zero]
      ring
    rw [hm, hone, h0]
    simp only [mul_zero, Real.exp_zero]
    ring
  · have h := Real.log_le_log (mul_pos hS₀pos (Real.exp_pos _)) (expSum_le (s := s) hA hB hC hm')
    rw [Real.log_mul hS₀pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    linarith
  · have hA' : 0 < (1 - 2 * a + c) / 4 := by
      have : 0 < (1 - a) ^ 2 := by
        have h3 : 1 - a ≠ 0 := fun h => ha1 h1 (by linarith)
        positivity
      nlinarith
    have hB' : 0 < (1 + 2 * a + c) / 4 := by
      have : 0 < (1 + a) ^ 2 := by
        have h3 : 1 + a ≠ 0 := fun h => ha2 h2 (by linarith)
        positivity
      nlinarith
    have h := Real.log_lt_log (mul_pos hS₀pos (Real.exp_pos _)) (expSum_lt hA' hB' hC hs hm')
    rw [Real.log_mul hS₀pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    linarith

/-! ### Gradient and second derivative -/

/-- The gradient of the Busemann function. -/
noncomputable def grad (y : V) : V :=
  (1 - ‖y‖ ^ 2)⁻¹ • y - (‖L.gap ξ y‖ ^ 2)⁻¹ • L.gap ξ y

theorem grad_zero : L.grad ξ 0 = -(ξ : V) := by
  rw [grad, gap_zero, norm_bd]
  simp

/-- The second derivative of the Busemann function in the ball. -/
noncomputable def hessAt (y : V) : V →L[ℝ] V :=
  (1 - ‖y‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ V + (2 * (1 - ‖y‖ ^ 2)⁻¹ ^ 2) • rankOne ℝ y y +
    (‖L.gap ξ y‖ ^ 2)⁻¹ • L.proj ξ -
      (2 * (‖L.gap ξ y‖ ^ 2)⁻¹ ^ 2) • rankOne ℝ (L.gap ξ y) (L.gap ξ y)

theorem hessAt_apply (y w : V) :
    L.hessAt ξ y w = (1 - ‖y‖ ^ 2)⁻¹ • w + (2 * (1 - ‖y‖ ^ 2)⁻¹ ^ 2) • ⟪y, w⟫ • y +
      (‖L.gap ξ y‖ ^ 2)⁻¹ • L.proj ξ w -
        (2 * (‖L.gap ξ y‖ ^ 2)⁻¹ ^ 2) • ⟪L.gap ξ y, w⟫ • L.gap ξ y := by
  simp only [hessAt, sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.id_apply, rankOne_apply]

theorem hessAt_zero :
    L.hessAt ξ 0 = ContinuousLinearMap.id ℝ V - (2 : ℝ) • rankOne ℝ (ξ : V) (ξ : V) + L.proj ξ := by
  ext w
  rw [hessAt_apply, gap_zero, norm_bd]
  simp only [sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.id_apply, rankOne_apply, norm_zero,
    inner_zero_left, smul_zero]
  module

theorem hasFDerivAt_gap (y : V) : HasFDerivAt (L.gap ξ) (-(L.proj ξ)) y :=
  (L.proj ξ).hasFDerivAt.const_sub (ξ : V)

theorem hasFDerivAt_busemann {y : V} (hy : y ∈ ball (0 : V) 1) :
    HasFDerivAt (L.busemann ξ) (innerSL ℝ (L.grad ξ y)) y := by
  have hg : 0 < ‖L.gap ξ y‖ := L.gap_pos hy
  have h1 := ((L.hasFDerivAt_gap ξ y).norm_sq.log (pow_pos hg 2).ne').const_mul (1 / 2 : ℝ)
  have h2 := (((hasFDerivAt_id y).norm_sq.const_sub (1 : ℝ)).log
    (one_sub_sq_pos hy).ne').const_mul (1 / 2 : ℝ)
  have hfun : L.busemann ξ = (fun z => 1 / 2 * Real.log (‖L.gap ξ z‖ ^ 2)) -
      fun z => 1 / 2 * Real.log (1 - ‖id z‖ ^ 2) := by
    funext z
    simp only [busemann_eq, Pi.sub_apply, Real.log_pow, id]
    push_cast
    ring
  rw [hfun]
  refine (h1.sub h2).congr_fderiv ?_
  ext w
  simp only [grad, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, neg_apply, innerSL_apply_apply,
    inner_sub_left, real_inner_smul_left, inner_neg_right, L.inner_gap_proj, smul_eq_mul,
    nsmul_eq_mul, ContinuousLinearMap.id_apply, id]
  push_cast
  ring

theorem hasFDerivAt_grad {y : V} (hy : y ∈ ball (0 : V) 1) :
    HasFDerivAt (L.grad ξ) (L.hessAt ξ y) y := by
  have hg : 0 < ‖L.gap ξ y‖ := L.gap_pos hy
  have h1 := (hasDerivAt_inv (pow_pos hg 2).ne').comp_hasFDerivAt y (L.hasFDerivAt_gap ξ y).norm_sq
  have h2 := (hasDerivAt_inv (one_sub_sq_pos hy).ne').comp_hasFDerivAt y
    ((hasFDerivAt_id y).norm_sq.const_sub (1 : ℝ))
  have h3 := (h2.smul (hasFDerivAt_id y)).sub (h1.smul (L.hasFDerivAt_gap ξ y))
  have h4 : HasFDerivAt (L.grad ξ) _ y := h3
  refine h4.congr_fderiv ?_
  ext w
  rw [hessAt_apply]
  simp only [sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_neg_right, L.inner_gap_proj,
    smul_eq_mul, nsmul_eq_mul, ContinuousLinearMap.id_apply, id, Function.comp_apply]
  push_cast
  simp only [← inv_pow]
  module

/-! ### Continuity in both variables -/

theorem continuous_gap : Continuous fun p : Boundary V × V => L.gap p.1 p.2 :=
  (continuous_subtypeVal.comp continuous_fst).sub
    ((L.continuous_proj.comp continuous_fst).clm_apply continuous_snd)

omit [InnerProductSpace ℝ V] in
theorem continuousOn_inv_one_sub :
    ContinuousOn (fun p : Boundary V × V => (1 - ‖p.2‖ ^ 2)⁻¹) (univ ×ˢ ball 0 1) := by
  have h : ContinuousOn (fun p : Boundary V × V => 1 - ‖p.2‖ ^ 2) (univ ×ˢ ball 0 1) := by
    fun_prop
  exact h.inv₀ fun _ hp => (one_sub_sq_pos hp.2).ne'

theorem continuousOn_inv_gap :
    ContinuousOn (fun p : Boundary V × V => (‖L.gap p.1 p.2‖ ^ 2)⁻¹) (univ ×ˢ ball 0 1) := by
  have h : ContinuousOn (fun p : Boundary V × V => ‖L.gap p.1 p.2‖ ^ 2) (univ ×ˢ ball 0 1) :=
    (L.continuous_gap.norm.pow 2).continuousOn
  exact h.inv₀ fun _ hp => (pow_pos (L.gap_pos hp.2) 2).ne'

theorem continuousOn_busemann :
    ContinuousOn (fun p : Boundary V × V => L.busemann p.1 p.2) (univ ×ˢ ball 0 1) := by
  have h1 : ContinuousOn (fun p : Boundary V × V => 1 - ‖p.2‖ ^ 2) (univ ×ˢ ball 0 1) := by
    fun_prop
  have h2 := h1.log fun _ hp => (one_sub_sq_pos hp.2).ne'
  have h3 := (L.continuous_gap.norm.continuousOn (s := univ ×ˢ ball 0 1)).log
    fun _ hp => (L.gap_pos hp.2).ne'
  exact h3.sub (h2.div_const 2)

theorem continuousOn_grad :
    ContinuousOn (fun p : Boundary V × V => L.grad p.1 p.2) (univ ×ˢ ball 0 1) := by
  have h := (continuousOn_inv_one_sub (V := V)).smul continuousOn_snd
  exact h.sub (L.continuousOn_inv_gap.smul L.continuous_gap.continuousOn)

theorem continuousOn_hessAt [FiniteDimensional ℝ V] :
    ContinuousOn (fun p : Boundary V × V => L.hessAt p.1 p.2) (univ ×ˢ ball 0 1) := by
  rw [continuousOn_clm_apply]
  intro w
  simp only [hessAt_apply]
  have h1 : ContinuousOn (fun p : Boundary V × V => (1 - ‖p.2‖ ^ 2)⁻¹) (univ ×ˢ ball 0 1) :=
    continuousOn_inv_one_sub
  have h2 := L.continuousOn_inv_gap
  have h3 := L.continuous_gap.continuousOn (s := univ ×ˢ ball 0 1)
  have h4 : ContinuousOn (fun p : Boundary V × V => L.proj p.1 w) (univ ×ˢ ball 0 1) :=
    ((L.continuous_proj.comp continuous_fst).clm_apply continuous_const).continuousOn
  have h5 : ContinuousOn (fun p : Boundary V × V => ⟪p.2, w⟫) (univ ×ˢ ball 0 1) := by
    fun_prop
  have h6 : ContinuousOn (fun p : Boundary V × V => ⟪L.gap p.1 p.2, w⟫) (univ ×ˢ ball 0 1) :=
    (continuous_inner.comp (L.continuous_gap.prodMk continuous_const)).continuousOn
  have h7 : ContinuousOn (fun p : Boundary V × V => p.2) (univ ×ˢ ball 0 1) := continuousOn_snd
  have h8 : ContinuousOn (fun _ : Boundary V × V => (2 : ℝ)) (univ ×ˢ ball 0 1) :=
    continuousOn_const
  have h9 : ContinuousOn (fun _ : Boundary V × V => w) (univ ×ˢ ball 0 1) := continuousOn_const
  exact (((h1.smul h9).add ((h8.mul (h1.pow 2)).smul (h5.smul h7))).add (h2.smul h4)).sub
    ((h8.mul (h2.pow 2)).smul (h6.smul h3))

end Lines

end HyperbolicLatticeCouplings.Lib.Taut.Bary
