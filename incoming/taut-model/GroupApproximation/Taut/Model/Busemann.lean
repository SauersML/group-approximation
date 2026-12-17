import GroupApproximation.Taut.Model.Metric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.Trace

/-!
# Busemann functions, their first two derivatives, and the trace of the Hessian

For `ξ` in the boundary the Busemann function with value `0` at the centre is
`buse ξ y = log ‖1 - hdot ξ y‖ - log (1 - ‖y‖ ^ 2) / 2`. The group changes it by a constant
(`buse_smul`). Its gradient in the chart is `gradV ξ y`, on the whole ball. At the centre the second
derivative is the operator `hessOp ξ = 1 + P - 2 ξ ξᵀ`, where `P` is the orthogonal projection to the
`K`-line through `ξ`. The central symmetry `y ↦ -y` is an isometry and linear in the chart, so this is
the Riemannian Hessian at the centre; at the other points one uses the group.

This is formula (0.1) of the natural maps of G. Besson, G. Courtois and S. Gallot,
`Hess β = (I - u uᵀ) + (P - u uᵀ)` with `u = -ξ`, for the hyperbolic spaces over the real numbers, the
complex numbers and the quaternions.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace

namespace GroupApproximation.Taut

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

/-! ## The product as a continuous bilinear map -/

/-- `hdot` as a continuous bilinear map over the real numbers. -/
noncomputable def hdotL : V K n →L[ℝ] V K n →L[ℝ] K :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (hdot : V K n → V K n → K) hdot_add_left hdot_smul_left hdot_add_right
      hdot_smul_right) 1 fun x y => by
        rw [LinearMap.mk₂_apply, one_mul]
        exact norm_hdot_le x y

@[simp] theorem hdotL_apply (x y : V K n) : hdotL x y = hdot x y := by
  rw [hdotL, LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply]

/-- Multiplication `c ↦ x * c` from the right, as a continuous linear map. -/
noncomputable def rmulL (x : V K n) : K →L[ℝ] V K n :=
  LinearMap.mkContinuous
    { toFun := rmul x
      map_add' := fun c d => by
        ext i
        simp [mul_add]
      map_smul' := fun r c => by
        ext i
        simp } ‖x‖ fun c => (norm_rmul x c).le

@[simp] theorem rmulL_apply (x : V K n) (c : K) : rmulL x c = rmul x c := rfl

/-- For a unit vector `ξ`: the orthogonal projection `v ↦ ξ * hdot ξ v` to its `K`-line. -/
noncomputable def lineProj (ξ : V K n) : V K n →L[ℝ] V K n := (rmulL ξ).comp (hdotL ξ)

theorem lineProj_apply (ξ v : V K n) : lineProj ξ v = rmul ξ (hdot ξ v) := by
  rw [lineProj, ContinuousLinearMap.comp_apply, hdotL_apply, rmulL_apply]

theorem inner_lineProj (ξ v w : V K n) : ⟪lineProj ξ v, w⟫ = ⟪hdot ξ v, hdot ξ w⟫ := by
  rw [lineProj_apply, inner_rmul_left]

/-- `dβ ⊗ dβ` at the centre, as an operator: `v ↦ ⟪ξ, v⟫ ξ`. -/
noncomputable def rankOne (ξ : V K n) : V K n →L[ℝ] V K n := (innerSL ℝ ξ).smulRight ξ

theorem rankOne_apply (ξ v : V K n) : rankOne ξ v = ⟪ξ, v⟫ • ξ := by
  rw [rankOne, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

/-- The Hessian of the Busemann function of `ξ` at the centre, as an operator. -/
noncomputable def hessOp (ξ : V K n) : V K n →L[ℝ] V K n :=
  ContinuousLinearMap.id ℝ (V K n) + lineProj ξ - (2 : ℝ) • rankOne ξ

theorem hessOp_apply (ξ v : V K n) :
    hessOp ξ v = v + rmul ξ (hdot ξ v) - (2 * ⟪ξ, v⟫) • ξ := by
  simp only [hessOp, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, lineProj_apply, rankOne_apply,
    smul_smul]

theorem inner_hessOp (ξ v w : V K n) :
    ⟪hessOp ξ v, w⟫ = ⟪v, w⟫ + ⟪hdot ξ v, hdot ξ w⟫ - 2 * (⟪ξ, v⟫ * ⟪ξ, w⟫) := by
  rw [hessOp_apply, inner_sub_left, inner_add_left, inner_rmul_left, real_inner_smul_left,
    mul_assoc]

theorem inner_hessOp_comm (ξ v w : V K n) : ⟪hessOp ξ v, w⟫ = ⟪v, hessOp ξ w⟫ := by
  rw [real_inner_comm (hessOp ξ w) v, inner_hessOp, inner_hessOp, real_inner_comm v w,
    real_inner_comm (hdot ξ v), mul_comm ⟪ξ, v⟫]

/-- (0.1), first part: `Hess β ≥ I - dβ ⊗ dβ`. -/
theorem le_inner_hessOp (ξ v : V K n) : ‖v‖ ^ 2 - ⟪ξ, v⟫ ^ 2 ≤ ⟪hessOp ξ v, v⟫ := by
  have h : ⟪ξ, v⟫ ^ 2 ≤ ‖hdot ξ v‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_inner_le_norm_hdot ξ v) 2
  rw [inner_hessOp, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  nlinarith

theorem inner_hessOp_le {ξ : V K n} (hξ : ‖ξ‖ = 1) (v : V K n) :
    ⟪hessOp ξ v, v⟫ ≤ 2 * ‖v‖ ^ 2 := by
  have h : ‖hdot ξ v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simpa [hξ] using norm_hdot_le ξ v
  rw [inner_hessOp, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ⟪ξ, v⟫]

/-! ## The trace -/

theorem trace_lineProj {ξ : V K n} (hξ : ‖ξ‖ = 1) :
    LinearMap.trace ℝ (V K n) (lineProj ξ : V K n →ₗ[ℝ] V K n) = Module.finrank ℝ K := by
  have h1 : (lineProj ξ : V K n →ₗ[ℝ] V K n) =
      (rmulL ξ : K →ₗ[ℝ] V K n) ∘ₗ (hdotL ξ : V K n →ₗ[ℝ] K) := rfl
  have h2 : (hdotL ξ : V K n →ₗ[ℝ] K) ∘ₗ (rmulL ξ : K →ₗ[ℝ] V K n) = LinearMap.id := by
    ext c
    change hdotL ξ (rmulL ξ c) = c
    rw [rmulL_apply, hdotL_apply, hdot_rmul_right, hdot_self, hξ, one_pow, one_smul, one_mul]
  rw [h1, LinearMap.trace_comp_comm', h2, LinearMap.trace_id]

theorem trace_rankOne {ξ : V K n} (hξ : ‖ξ‖ = 1) :
    LinearMap.trace ℝ (V K n) (rankOne ξ : V K n →ₗ[ℝ] V K n) = 1 := by
  have h1 : (rankOne ξ : V K n →ₗ[ℝ] V K n) =
      (innerSL ℝ ξ : V K n →ₗ[ℝ] ℝ).smulRight ξ := rfl
  rw [h1, LinearMap.trace_smulRight]
  change innerSL ℝ ξ ξ = 1
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hξ, one_pow]

/-- The trace of the Hessian is the volume entropy `N + δ - 2`. -/
theorem trace_hessOp {ξ : V K n} (hξ : ‖ξ‖ = 1) :
    LinearMap.trace ℝ (V K n) (hessOp ξ : V K n →ₗ[ℝ] V K n) =
      n * Module.finrank ℝ K + Module.finrank ℝ K - 2 := by
  have h1 : (hessOp ξ : V K n →ₗ[ℝ] V K n) = LinearMap.id + (lineProj ξ : V K n →ₗ[ℝ] V K n) -
      (2 : ℝ) • (rankOne ξ : V K n →ₗ[ℝ] V K n) := rfl
  rw [h1, map_sub, map_add, map_smul, LinearMap.trace_id, trace_lineProj hξ, trace_rankOne hξ,
    finrank_V]
  push_cast
  rw [smul_eq_mul, mul_one]

/-! ## Busemann functions -/

/-- The Busemann function in the chart. -/
noncomputable def buseV (ξ y : V K n) : ℝ :=
  Real.log ‖1 - hdot ξ y‖ - Real.log (1 - ‖y‖ ^ 2) / 2

/-- The Busemann function of the boundary point `ξ` with value `0` at the centre. -/
noncomputable def buse (ξ : Bdry K n) (y : Hyp K n) : ℝ := buseV (ξ : V K n) y

@[simp] theorem buse_zero (ξ : Bdry K n) : buse ξ (0 : Hyp K n) = 0 := by
  simp [buse, buseV]

theorem norm_hdot_lt_one {ξ y : V K n} (h : ‖ξ‖ * ‖y‖ < 1) : ‖hdot ξ y‖ < 1 :=
  (norm_hdot_le ξ y).trans_lt h

theorem Bdry.norm_mul_lt (ξ : Bdry K n) (y : Hyp K n) : ‖(ξ : V K n)‖ * ‖(y : V K n)‖ < 1 := by
  rw [ξ.norm_eq, one_mul]
  exact y.norm_lt

theorem norm_one_sub_hdot_pos {ξ y : V K n} (h : ‖ξ‖ * ‖y‖ < 1) : 0 < ‖1 - hdot ξ y‖ :=
  norm_pos_iff.2 (one_sub_ne_zero (norm_hdot_lt_one h))

/-- `exp (buse ξ y) = ‖1 - hdot ξ y‖ / √(1 - ‖y‖ ^ 2)`. -/
theorem exp_buse (ξ : Bdry K n) (y : Hyp K n) :
    Real.exp (buse ξ y) = ‖1 - hdot (ξ : V K n) y‖ * ch (y : V K n) := by
  have h1 := norm_one_sub_hdot_pos (ξ.norm_mul_lt y)
  have h2 := one_sub_norm_sq_pos y.norm_lt
  rw [buse, buseV, Real.exp_sub, Real.exp_log h1, ← Real.log_sqrt h2.le,
    Real.exp_log (Real.sqrt_pos.2 h2), ch, div_eq_mul_inv]

theorem buse_eq_log (ξ : Bdry K n) (y : Hyp K n) :
    buse ξ y = Real.log (‖1 - hdot (ξ : V K n) y‖ * ch (y : V K n)) := by
  rw [← exp_buse, Real.log_exp]

theorem buse_smul_eq (g : hypGroup K n) (ξ : Bdry K n) (y : Hyp K n) :
    buse (g • ξ) (g • y) = buse ξ y - Real.log ‖den g (ξ : V K n)‖ := by
  have h := norm_one_sub_hdot_frac g ξ.norm_eq.le y.norm_lt.le
  have h1 := norm_one_sub_hdot_pos (ξ.norm_mul_lt y)
  have h2 : 0 < ‖den g (ξ : V K n)‖ := norm_pos_iff.2 (den_ne_zero g ξ.norm_eq.le)
  have h3 := ch_pos y.norm_lt
  rw [buse_eq_log, buse_eq_log, Bdry.val_smul, Hyp.val_smul, ch_frac g y.norm_lt,
    ← Real.log_div (mul_pos h1 h3).ne' h2.ne', ← h]
  congr 1
  field_simp

theorem buse_smul_zero (g : hypGroup K n) (ξ : Bdry K n) :
    buse (g • ξ) (g • (0 : Hyp K n)) = -Real.log ‖den g (ξ : V K n)‖ := by
  rw [buse_smul_eq, buse_zero, zero_sub]

/-- The group changes a Busemann function by a constant. -/
theorem buse_smul (g : hypGroup K n) (ξ : Bdry K n) (y : Hyp K n) :
    buse (g • ξ) (g • y) = buse ξ y + buse (g • ξ) (g • (0 : Hyp K n)) := by
  rw [buse_smul_zero, buse_smul_eq, sub_eq_add_neg]

theorem abs_buse_le (ξ : Bdry K n) (y : Hyp K n) : |buse ξ y| ≤ dist 0 y := by
  have hc := ch_pos y.norm_lt
  have h1 : ‖hdot (ξ : V K n) y‖ ≤ ‖(y : V K n)‖ := by
    simpa [ξ.norm_eq] using norm_hdot_le (ξ : V K n) y
  have h2 := one_sub_norm_le (hdot (ξ : V K n) y)
  have h3 := norm_one_sub_le (hdot (ξ : V K n) y)
  have h4 := Hyp.cosh_dist_zero y
  have h5 := Hyp.sinh_dist_zero y
  rw [abs_le]
  constructor
  · rw [← Real.exp_le_exp, exp_buse, ← Real.cosh_sub_sinh, h4, h5]
    nlinarith
  · rw [← Real.exp_le_exp, exp_buse, ← Real.cosh_add_sinh, h4, h5]
    nlinarith

/-- A Busemann function is Lipschitz with constant `1`. -/
theorem abs_buse_sub_le (ξ : Bdry K n) (x y : Hyp K n) :
    |buse ξ x - buse ξ y| ≤ dist x y := by
  have h1 := buse_smul (boost y)⁻¹ ξ x
  have h2 := buse_smul (boost y)⁻¹ ξ y
  rw [boost_inv_smul, buse_zero] at h2
  have h3 : buse ξ x - buse ξ y = buse ((boost y)⁻¹ • ξ) ((boost y)⁻¹ • x) := by linarith
  have h4 : dist (0 : Hyp K n) ((boost y)⁻¹ • x) = dist x y := by
    rw [← boost_inv_smul y, dist_smul, dist_comm]
  rw [h3, ← h4]
  exact abs_buse_le _ _

theorem norm_sub_sq_le (ξ : Bdry K n) (y : Hyp K n) :
    ‖(ξ : V K n) - y‖ ^ 2 / 2 ≤ ‖1 - hdot (ξ : V K n) y‖ := by
  have h1 : 1 - ⟪(ξ : V K n), y⟫ ≤ ‖1 - hdot (ξ : V K n) y‖ := by
    have h := abs_inner_one_le (1 - hdot (ξ : V K n) y)
    rw [inner_sub_right, inner_one_hdot, real_inner_self_eq_norm_sq, norm_one, one_pow] at h
    exact (le_abs_self _).trans h
  have h2 := norm_sub_sq_real (ξ : V K n) y
  rw [ξ.norm_eq] at h2
  nlinarith [y.norm_lt, norm_nonneg (y : V K n)]

/-- Away from `ξ` the Busemann function grows like the distance from the centre. -/
theorem le_buse (ξ : Bdry K n) (y : Hyp K n) :
    dist 0 y + Real.log (‖(ξ : V K n) - y‖ ^ 2 / 4) ≤ buse ξ y := by
  have hne : (ξ : V K n) - y ≠ 0 := fun h => by
    have h1 := congrArg norm (sub_eq_zero.1 h)
    rw [ξ.norm_eq] at h1
    exact y.norm_lt.ne h1.symm
  have h0 : 0 < ‖(ξ : V K n) - y‖ ^ 2 / 4 := by
    have := norm_pos_iff.2 hne
    positivity
  have h1 := norm_sub_sq_le ξ y
  have h2 : Real.exp (dist 0 y) ≤ 2 * ch (y : V K n) := by
    rw [← Hyp.cosh_dist_zero, Real.cosh_eq]
    have := Real.exp_pos (-dist 0 y)
    linarith
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log h0, exp_buse]
  calc _ ≤ 2 * ch (y : V K n) * (‖(ξ : V K n) - y‖ ^ 2 / 4) :=
        mul_le_mul_of_nonneg_right h2 h0.le
    _ = ‖(ξ : V K n) - y‖ ^ 2 / 2 * ch (y : V K n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (ch_pos y.norm_lt).le

/-! ## Smoothness -/

theorem buseV_eq (ξ y : V K n) :
    buseV ξ y = Real.log (‖1 - hdot ξ y‖ ^ 2) / 2 - Real.log (1 - ‖y‖ ^ 2) / 2 := by
  rw [buseV, Real.log_pow]
  push_cast
  ring

/-- The Busemann function is smooth, even analytic, in both variables together. -/
theorem contDiffOn_buseV {m : WithTop ℕ∞} :
    ContDiffOn ℝ m (fun p : V K n × V K n => buseV p.1 p.2)
      {p | ‖p.1‖ * ‖p.2‖ < 1 ∧ ‖p.2‖ < 1} := by
  have h1 : ContDiff ℝ m fun p : V K n × V K n => ‖1 - hdotL p.1 p.2‖ ^ 2 :=
    (contDiff_const.sub (hdotL (K := K) (n := n)).isBoundedBilinearMap.contDiff).norm_sq ℝ
  have h2 : ContDiff ℝ m fun p : V K n × V K n => 1 - ‖p.2‖ ^ 2 :=
    contDiff_const.sub (contDiff_snd.norm_sq ℝ)
  have h3 : ContDiffOn ℝ m (fun p : V K n × V K n =>
      Real.log (‖1 - hdotL p.1 p.2‖ ^ 2) / 2 - Real.log (1 - ‖p.2‖ ^ 2) / 2)
      {p | ‖p.1‖ * ‖p.2‖ < 1 ∧ ‖p.2‖ < 1} := by
    refine ((h1.contDiffOn.log fun p hp => ?_).div_const 2).sub
      ((h2.contDiffOn.log fun p hp => ?_).div_const 2)
    · rw [hdotL_apply]
      exact pow_ne_zero 2 (norm_one_sub_hdot_pos hp.1).ne'
    · exact (one_sub_norm_sq_pos hp.2).ne'
  refine h3.congr fun p _ => ?_
  rw [buseV_eq, hdotL_apply]

theorem continuous_buse : Continuous fun p : Bdry K n × Hyp K n => buse p.1 p.2 := by
  have h := (contDiffOn_buseV (K := K) (n := n) (m := 0)).continuousOn
  exact h.comp_continuous
    ((Bdry.continuous_val.comp continuous_fst).prodMk (Hyp.continuous_val.comp continuous_snd))
    fun p => ⟨p.1.norm_mul_lt p.2, p.2.norm_lt⟩

/-- The gradient of the Busemann function in the chart, for the Euclidean inner product. -/
noncomputable def gradV (ξ y : V K n) : V K n :=
  (‖1 - hdot ξ y‖ ^ 2)⁻¹ • (lineProj ξ y - ξ) + (1 - ‖y‖ ^ 2)⁻¹ • y

@[simp] theorem gradV_zero (ξ : V K n) : gradV ξ 0 = -ξ := by
  simp [gradV]

theorem hasFDerivAt_norm_sq_one_sub (ξ y : V K n) :
    HasFDerivAt (fun y : V K n => ‖1 - hdot ξ y‖ ^ 2) ((2 : ℝ) • innerSL ℝ (lineProj ξ y - ξ)) y := by
  have h := (((hdotL ξ).hasFDerivAt (x := y)).const_sub 1).norm_sq
  simp only [hdotL_apply] at h
  refine h.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.neg_apply, innerSL_apply_apply, hdotL_apply, inner_neg_right,
    inner_sub_left, inner_one_hdot, inner_lineProj, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

theorem hasFDerivAt_one_sub_norm_sq (y : V K n) :
    HasFDerivAt (fun y : V K n => 1 - ‖y‖ ^ 2) ((-2 : ℝ) • innerSL ℝ y) y := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) y).norm_sq).const_sub 1
  refine h.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.neg_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply, id_eq,
    nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- The first derivative, at every point of the ball. -/
theorem hasFDerivAt_buseV {ξ y : V K n} (h : ‖ξ‖ * ‖y‖ < 1) (hy : ‖y‖ < 1) :
    HasFDerivAt (buseV ξ) (innerSL ℝ (gradV ξ y)) y := by
  have h1 := (hasFDerivAt_norm_sq_one_sub ξ y).log (pow_ne_zero 2 (norm_one_sub_hdot_pos h).ne')
  have h2 := (hasFDerivAt_one_sub_norm_sq y).log (one_sub_norm_sq_pos hy).ne'
  have h3 := (h1.const_mul (1 / 2 : ℝ)).sub (h2.const_mul (1 / 2 : ℝ))
  have h4 : buseV ξ = fun y => 1 / 2 * Real.log (‖1 - hdot ξ y‖ ^ 2) -
      1 / 2 * Real.log (1 - ‖y‖ ^ 2) := by
    funext z
    rw [buseV_eq]
    ring
  rw [h4]
  refine h3.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply,
    smul_eq_mul, gradV, inner_add_left, real_inner_smul_left]
  ring

/-- The first derivative at the centre. -/
theorem hasFDerivAt_buseV_zero (ξ : V K n) :
    HasFDerivAt (buseV ξ) (-innerSL ℝ ξ : V K n →L[ℝ] ℝ) 0 := by
  have h := hasFDerivAt_buseV (ξ := ξ) (y := 0) (by simp) (by simp)
  rwa [gradV_zero, map_neg] at h

/-- The second derivative at the centre: the derivative of the gradient. -/
theorem hasFDerivAt_gradV_zero (ξ : V K n) : HasFDerivAt (gradV ξ) (hessOp ξ) 0 := by
  have h1 := (hasDerivAt_inv (x := ‖1 - hdot ξ (0 : V K n)‖ ^ 2) (by simp)).comp_hasFDerivAt 0
    (hasFDerivAt_norm_sq_one_sub ξ 0)
  have h2 := (hasDerivAt_inv (x := 1 - ‖(0 : V K n)‖ ^ 2) (by simp)).comp_hasFDerivAt 0
    (hasFDerivAt_one_sub_norm_sq (0 : V K n))
  have h3 := ((lineProj ξ).hasFDerivAt (x := 0)).sub_const ξ
  have h4 := (h1.smul h3).add (h2.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : V K n)))
  refine h4.congr_fderiv ?_
  ext1 v
  rw [hessOp_apply]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, Function.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, hdot_zero_right, sub_zero, norm_one, norm_zero, one_pow, inv_one,
    one_smul, map_zero, zero_sub, inner_neg_left, inner_zero_left, smul_eq_mul, mul_zero, zero_smul,
    lineProj_apply, id_eq, smul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  module

/-- The second derivative at the centre, as a bilinear form. -/
theorem fderiv_fderiv_buseV_zero (ξ v w : V K n) :
    fderiv ℝ (fderiv ℝ (buseV ξ)) 0 v w = ⟪hessOp ξ v, w⟫ := by
  have h1 : fderiv ℝ (buseV ξ) =ᶠ[nhds 0] fun y => innerSL ℝ (gradV ξ y) := by
    have h2 : ∀ᶠ y : V K n in nhds 0, ‖ξ‖ * ‖y‖ < 1 ∧ ‖y‖ < 1 := by
      refine Filter.Eventually.and ?_ ?_
      · have hc : Continuous fun y : V K n => ‖ξ‖ * ‖y‖ := by fun_prop
        exact hc.continuousAt.eventually_lt continuousAt_const (by simp)
      · exact continuous_norm.continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [h2] with y hy
    exact (hasFDerivAt_buseV hy.1 hy.2).fderiv
  have h3 : HasFDerivAt (fun y => innerSL ℝ (gradV ξ y))
      ((innerSL ℝ : V K n →L[ℝ] V K n →L[ℝ] ℝ).comp (hessOp ξ)) 0 :=
    (innerSL ℝ : V K n →L[ℝ] V K n →L[ℝ] ℝ).hasFDerivAt.comp 0 (hasFDerivAt_gradV_zero ξ)
  rw [h1.fderiv_eq, h3.fderiv, ContinuousLinearMap.comp_apply, innerSL_apply_apply]

end GroupApproximation.Taut
