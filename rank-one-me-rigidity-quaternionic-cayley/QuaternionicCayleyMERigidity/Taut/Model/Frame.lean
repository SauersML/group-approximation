/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Frame.Chart
public import QuaternionicCayleyMERigidity.Taut.Model.Action
public import QuaternionicCayleyMERigidity.Taut.Model.Busemann
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The orthonormal frame in closed form

With `s = √(1 + ‖y‖ ^ 2)` the frame at the point `chart y` is
`frame y v = v + (1 + s)⁻¹ y (y* v) - s⁻¹ ⟪y, v⟫ y` (`frame_apply`). It is a symmetric and positive
operator (`le_inner_frame`), so it is invertible with positive determinant, and it is continuous in
`y`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut

section Positive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem det_ne_zero_of_inner_pos {A : E →L[ℝ] E} (h : ∀ v ≠ 0, 0 < ⟪A v, v⟫) : A.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
  have h1 := h v hv0
  have h2 : A v = 0 := LinearMap.mem_ker.1 hv
  rw [h2, inner_zero_left] at h1
  exact lt_irrefl _ h1

/-- An operator with `⟪A v, v⟫ > 0` for all `v ≠ 0` has positive determinant. -/
theorem det_pos_of_inner_pos {A : E →L[ℝ] E} (h : ∀ v ≠ 0, 0 < ⟪A v, v⟫) : 0 < A.det := by
  have hc : Continuous fun t : ℝ => ((1 - t) • ContinuousLinearMap.id ℝ E + t • A).det :=
    ContinuousLinearMap.continuous_det.comp (by fun_prop)
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t) • ContinuousLinearMap.id ℝ E + t • A).det ≠ 0 := by
    intro t ht
    refine det_ne_zero_of_inner_pos fun v hv => ?_
    have h2 := h v hv
    have h3 : 0 < ⟪v, v⟫ := real_inner_self_pos.2 hv
    rw [add_apply, smul_apply,
      smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      real_inner_smul_left, real_inner_smul_left]
    rcases eq_or_lt_of_le ht.1 with h4 | h4
    · rw [← h4, sub_zero, one_mul, zero_mul, add_zero]
      exact h3
    · have h5 := mul_pos h4 h2
      have h6 := mul_nonneg (sub_nonneg.2 ht.2) h3.le
      linarith
  have h2 : ((1 - (1 : ℝ)) • ContinuousLinearMap.id ℝ E + (1 : ℝ) • A).det = A.det := by
    rw [sub_self, zero_smul, one_smul, zero_add]
  have h3 : ((1 - (0 : ℝ)) • ContinuousLinearMap.id ℝ E + (0 : ℝ) • A).det = 1 := by
    rw [sub_zero, zero_smul, one_smul, add_zero]
    exact LinearMap.det_id
  by_contra hn
  obtain ⟨t, ht, h5⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hc.continuousOn
    ⟨h2.le.trans (not_lt.1 hn), zero_le_one.trans h3.ge⟩
  exact h1 t ht h5

end Positive

section Bilinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- If the product of `f` and `u` is near `x` the affine map `y ↦ y + k A y - w` and `f x = 0`, then
the product of the derivative of `f` with `u x` is the linear part of this map. -/
theorem bilinear_fderiv_apply (B : E →L[ℝ] F →L[ℝ] E) {f : E → E} {u : E → F} {f' : E →L[ℝ] E}
    {u' : E →L[ℝ] F} {A : E →L[ℝ] E} {x w : E} {k : ℝ} (hf : HasFDerivAt f f' x)
    (hu : HasFDerivAt u u' x)
    (h : (fun y => B (f y) (u y)) =ᶠ[nhds x] fun y => y + k • A y - w) (h0 : f x = 0) (v : E) :
    B (f' v) (u x) = v + k • A v := by
  have h1 := B.hasFDerivAt_of_bilinear hf hu
  have h2 : HasFDerivAt (fun y => y + k • A y - w) (ContinuousLinearMap.id ℝ E + k • A) x :=
    ((hasFDerivAt_id x).add (A.hasFDerivAt.const_smul k)).sub_const w
  have h3 := h1.unique (h2.congr_of_eventuallyEq h)
  have h4 : B (f x) (u' v) + B (f' v) (u x) = v + k • A v := DFunLike.congr_fun h3 v
  rwa [h0, map_zero, zero_apply, zero_add] at h4

end Bilinear

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

theorem lineProj_smul (r : ℝ) (x v : V K n) : lineProj (r • x) v = (r ^ 2) • lineProj x v := by
  have h : ∀ c : K, rmul (r • x) c = r • rmul x c := fun c => by
    ext i
    simp [smul_mul_assoc]
  rw [lineProj_apply, lineProj_apply, hdot_smul_left, h, ← rmulL_apply x (r • _), map_smul,
    rmulL_apply, smul_smul, sq]

theorem lineProj_self (x : V K n) : lineProj x x = (‖x‖ ^ 2) • x := by
  rw [lineProj_apply, hdot_self, ← rmulL_apply, map_smul, rmulL_apply, rmul_one]

/-! ## The derivative of the inverse boost at its point -/

theorem rmul_frac (g : hypGroup K n) {x : V K n} (hx : den g x ≠ 0) :
    rmul (frac g x) (den g x) = tl (g.1.1.mulVec (lift x)) := by
  ext i
  change (g.1.1.mulVec (lift x)) i.succ * ((g.1.1.mulVec (lift x)) 0)⁻¹ *
    (g.1.1.mulVec (lift x)) 0 = (g.1.1.mulVec (lift x)) i.succ
  exact inv_mul_cancel_right₀ hx _

theorem tl_boost_inv (p : Hyp K n) (x : V K n) :
    tl ((boost p)⁻¹.1.1.mulVec (lift x)) =
      x + (ch (p : V K n) ^ 2 / (1 + ch (p : V K n))) • lineProj (p : V K n) x -
        ch (p : V K n) • (p : V K n) := by
  rw [boost_inv_mulVec, tl_boostCol, tl_lift, lift_zero, ch_neg, hdot_neg_left, lineProj_apply]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, rmul_apply, mul_add,
    mul_smul_comm, mul_neg, smul_neg, neg_mul, mul_one]
  module

theorem hasFDerivAt_den_boost_inv (p : Hyp K n) :
    HasFDerivAt (den (boost p)⁻¹) (ch (p : V K n) • -hdotL (p : V K n)) (p : V K n) := by
  have h : den (boost p)⁻¹ = fun x => ch (p : V K n) • (1 - hdotL (p : V K n) x) := by
    funext x
    rw [den_boost_inv, hdotL_apply]
  rw [h]
  exact (((hdotL (p : V K n)).hasFDerivAt).const_sub 1).const_smul _

theorem den_boost_inv_self (p : Hyp K n) :
    den (boost p)⁻¹ (p : V K n) = (ch (p : V K n))⁻¹ • (1 : K) := by
  have hc := (ch_pos p.norm_lt).ne'
  rw [den_boost_inv, hdot_self, norm_sq_eq_ch p.norm_lt]
  generalize ch (p : V K n) = c at hc ⊢
  have h : c • ((1 : K) - (1 - c⁻¹ ^ 2) • (1 : K)) = (c * c⁻¹ * c⁻¹) • (1 : K) := by module
  rw [h, mul_inv_cancel₀ hc, one_mul]

theorem rmulB_frac_boost_inv (p : Hyp K n) :
    (fun x => rmulB (frac (boost p)⁻¹ x) (den (boost p)⁻¹ x)) =ᶠ[nhds (p : V K n)]
      fun x : V K n => x + (ch (p : V K n) ^ 2 / (1 + ch (p : V K n))) • lineProj (p : V K n) x -
        ch (p : V K n) • (p : V K n) := by
  have ho : ∀ᶠ y in nhds (p : V K n), den (boost p)⁻¹ y ≠ 0 :=
    (hasFDerivAt_den_boost_inv p).continuousAt.eventually_ne (den_ne_zero _ p.norm_lt.le)
  filter_upwards [ho] with y hy
  rw [rmulB_apply, rmul_frac _ hy, tl_boost_inv]

/-- The derivative at `p` of the motion that takes `p` to the centre. -/
theorem hasFDerivAt_frac_boost_inv (p : Hyp K n) :
    HasFDerivAt (frac (boost p)⁻¹)
      (ch (p : V K n) • (ContinuousLinearMap.id ℝ (V K n) +
        (ch (p : V K n) ^ 2 / (1 + ch (p : V K n))) • lineProj (p : V K n))) (p : V K n) := by
  have hc := (ch_pos p.norm_lt).ne'
  have h0 : frac (boost p)⁻¹ (p : V K n) = 0 := congrArg Hyp.val (boost_inv_smul p)
  have hF := (differentiableAt_frac (boost p)⁻¹ p.norm_lt.le).hasFDerivAt
  refine hF.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have h : rmulB (fderiv ℝ (frac (boost p)⁻¹) (p : V K n) v) (den (boost p)⁻¹ (p : V K n)) =
      v + (ch (p : V K n) ^ 2 / (1 + ch (p : V K n))) • lineProj (p : V K n) v :=
    bilinear_fderiv_apply (rmulB (K := K) (n := n)) (A := lineProj (p : V K n)) hF
      (hasFDerivAt_den_boost_inv p) (rmulB_frac_boost_inv p) h0 v
  rw [den_boost_inv_self, map_smul, rmulB_apply, rmul_one] at h
  calc fderiv ℝ (frac (boost p)⁻¹) (p : V K n) v
      = ch (p : V K n) • (ch (p : V K n))⁻¹ • fderiv ℝ (frac (boost p)⁻¹) (p : V K n) v := by
        rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    _ = ch (p : V K n) •
        (v + (ch (p : V K n) ^ 2 / (1 + ch (p : V K n))) • lineProj (p : V K n) v) :=
      congrArg (fun w => ch (p : V K n) • w) h
    _ = _ := by rw [smul_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply]

/-! ## The chart -/

theorem ch_chart (y : V K n) : ch (chart y : V K n) = √(1 + ‖y‖ ^ 2) := by
  have h0 : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have h1 : 1 - ‖(chart y : V K n)‖ ^ 2 = (1 + ‖y‖ ^ 2)⁻¹ := by
    rw [val_chart, norm_smul, mul_pow, norm_inv, inv_pow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h0.le]
    linear_combination (-1 : ℝ) * mul_inv_cancel₀ h0.ne'
  rw [ch, h1, Real.sqrt_inv, inv_inv]

theorem chart_symm_apply (x : Hyp K n) : chart.symm x = ch (x : V K n) • (x : V K n) := by
  obtain ⟨y, rfl⟩ := chart.surjective x
  have h0 : √(1 + ‖y‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [Homeomorph.symm_apply_apply, ch_chart, val_chart, smul_smul, mul_inv_cancel₀ h0, one_smul]

theorem hasFDerivAt_val_chart (y : V K n) {s : ℝ} (hs : s = √(1 + ‖y‖ ^ 2)) :
    HasFDerivAt (fun z : V K n => (chart z : V K n))
      (s⁻¹ • ContinuousLinearMap.id ℝ (V K n) - (s⁻¹ ^ 3) • rankOne y) y := by
  have h0 : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have h1 : HasFDerivAt (fun z : V K n => 1 + ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
    have h : HasFDerivAt (fun z : V K n => 2 - (1 - ‖z‖ ^ 2)) (-((-2 : ℝ) • innerSL ℝ y)) y :=
      (hasFDerivAt_one_sub_norm_sq y).const_sub 2
    have h' : (fun z : V K n => 2 - (1 - ‖z‖ ^ 2)) = fun z => 1 + ‖z‖ ^ 2 := by
      funext z
      ring
    rwa [h', neg_smul, neg_neg] at h
  have h2 := h1.sqrt h0.ne'
  have h3 := (hasDerivAt_inv (Real.sqrt_pos.2 h0).ne').comp_hasFDerivAt y h2
  have h4 := h3.smul (hasFDerivAt_id (𝕜 := ℝ) y)
  have h5 : HasFDerivAt (fun z : V K n => (chart z : V K n)) _ y :=
    h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => val_chart z)
  refine h5.congr_fderiv ?_
  ext1 v
  simp only [add_apply, sub_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, rankOne_apply, Function.comp_apply, innerSL_apply_apply, id_eq,
    ← hs, smul_eq_mul]
  module

/-! ## The frame -/

theorem hasFDerivAt_boost_inv_chart (y : V K n) :
    HasFDerivAt (fun z : V K n => (((boost (chart y))⁻¹ • chart z : Hyp K n) : V K n))
      (ContinuousLinearMap.id ℝ (V K n) + (1 + √(1 + ‖y‖ ^ 2))⁻¹ • lineProj y -
        (√(1 + ‖y‖ ^ 2))⁻¹ • rankOne y) y := by
  have h0 : 0 < 1 + ‖y‖ ^ 2 := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = √(1 + ‖y‖ ^ 2) := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hs]
    exact Real.sqrt_pos.2 h0
  have hs2 : ‖y‖ ^ 2 = s ^ 2 - 1 := by
    rw [hs, Real.sq_sqrt h0.le]
    ring
  have h1 := (hasFDerivAt_frac_boost_inv (chart y)).comp y (hasFDerivAt_val_chart y hs)
  refine h1.congr_fderiv ?_
  ext1 v
  rw [ch_chart]
  simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, val_chart, lineProj_smul, map_sub, map_smul, rankOne_apply,
    lineProj_self, ← hs]
  rw [hs2]
  have hi : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0.ne'
  have hj : (1 + s) * (1 + s)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have c2 : s * (s ^ 2 / (1 + s) * (s⁻¹ ^ 2 * s⁻¹)) = (1 + s)⁻¹ := by
    linear_combination ((1 + s)⁻¹ * ((s * s⁻¹) ^ 2 + s * s⁻¹ + 1)) * hi
  have c3 : s * (s⁻¹ ^ 3 * ⟪y, v⟫) +
      s * (s ^ 2 / (1 + s) * (s⁻¹ ^ 2 * (s⁻¹ ^ 3 * (⟪y, v⟫ * (s ^ 2 - 1))))) = s⁻¹ * ⟪y, v⟫ := by
    linear_combination (⟪y, v⟫ * (s⁻¹ + s⁻¹ ^ 2 + (s ^ 2 - 1) * (1 + s)⁻¹ * s⁻¹ ^ 2 *
      ((s * s⁻¹) ^ 2 + s * s⁻¹ + 1))) * hi + (⟪y, v⟫ * (s - 1) * s⁻¹ ^ 2) * hj
  calc _ = (s * s⁻¹) • v + (s * (s ^ 2 / (1 + s) * (s⁻¹ ^ 2 * s⁻¹))) • lineProj y v -
        (s * (s⁻¹ ^ 3 * ⟪y, v⟫) +
          s * (s ^ 2 / (1 + s) * (s⁻¹ ^ 2 * (s⁻¹ ^ 3 * (⟪y, v⟫ * (s ^ 2 - 1)))))) • y := by module
    _ = _ := by rw [hi, c2, c3, one_smul, mul_smul]

theorem frame_eq (y : V K n) :
    frame y = ContinuousLinearMap.id ℝ (V K n) + (1 + √(1 + ‖y‖ ^ 2))⁻¹ • lineProj y -
      (√(1 + ‖y‖ ^ 2))⁻¹ • rankOne y :=
  (hasFDerivAt_boost_inv_chart y).fderiv

/-- The frame is the derivative of the motion that takes `chart y` to the centre. -/
theorem hasFDerivAt_frame (y : V K n) :
    HasFDerivAt (fun z : V K n => (((boost (chart y))⁻¹ • chart z : Hyp K n) : V K n))
      (frame y) y := by
  rw [frame_eq]
  exact hasFDerivAt_boost_inv_chart y

/-- The frame in closed form. -/
theorem frame_apply (y v : V K n) :
    frame y v = v + (1 + √(1 + ‖y‖ ^ 2))⁻¹ • rmul y (hdot y v) -
      ((√(1 + ‖y‖ ^ 2))⁻¹ * ⟪y, v⟫) • y := by
  rw [frame_eq, sub_apply, add_apply,
    smul_apply, smul_apply, ContinuousLinearMap.id_apply,
    lineProj_apply, rankOne_apply, smul_smul]

/-- The length of a tangent vector is at least `(1 + ‖y‖ ^ 2) ^ (-1/2)` times its Euclidean
length. -/
theorem le_inner_frame (y v : V K n) :
    (√(1 + ‖y‖ ^ 2))⁻¹ * ‖v‖ ^ 2 ≤ ⟪frame y v, v⟫ := by
  have h0 : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have h1 : ⟪y, v⟫ ^ 2 ≤ ‖hdot y v‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_inner_le_norm_hdot y v) 2
  have h2 : ⟪y, v⟫ ^ 2 ≤ ‖y‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y v) 2
  have h3 : ⟪frame y v, v⟫ = ‖v‖ ^ 2 + (1 + √(1 + ‖y‖ ^ 2))⁻¹ * ‖hdot y v‖ ^ 2 -
      (√(1 + ‖y‖ ^ 2))⁻¹ * ⟪y, v⟫ ^ 2 := by
    rw [frame_apply, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_rmul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  rw [h3]
  have hs0 : 0 < √(1 + ‖y‖ ^ 2) := Real.sqrt_pos.2 h0
  have hs2 : ‖y‖ ^ 2 = √(1 + ‖y‖ ^ 2) ^ 2 - 1 := by
    rw [Real.sq_sqrt h0.le]
    ring
  rw [hs2] at h2
  generalize √(1 + ‖y‖ ^ 2) = s at hs0 h2 ⊢
  generalize ‖v‖ ^ 2 = q at h2 ⊢
  generalize ⟪y, v⟫ ^ 2 = a at h1 h2 ⊢
  generalize ‖hdot y v‖ ^ 2 = b at h1 ⊢
  have hi : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0.ne'
  have hj : (1 + s) * (1 + s)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have key : (1 + s) * q ≤ s * (1 + s) * q + s * b - (1 + s) * a := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hs0.le]
  have e1 : s⁻¹ * q * (s * (1 + s)) = (1 + s) * q := by
    linear_combination ((1 + s) * q) * hi
  have e2 : (q + (1 + s)⁻¹ * b - s⁻¹ * a) * (s * (1 + s)) =
      s * (1 + s) * q + s * b - (1 + s) * a := by
    linear_combination (s * b) * hj - ((1 + s) * a) * hi
  refine le_of_mul_le_mul_right ?_ (show 0 < s * (1 + s) by positivity)
  rw [e1, e2]
  exact key

theorem det_frame_pos (y : V K n) : 0 < (frame y).det := by
  refine det_pos_of_inner_pos fun v hv => lt_of_lt_of_le ?_ (le_inner_frame y v)
  exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) (pow_pos (norm_pos_iff.2 hv) 2)

/-- The frame as an invertible operator. -/
noncomputable def frameEquiv (y : V K n) : V K n ≃L[ℝ] V K n :=
  (frame y).toContinuousLinearEquivOfDetNeZero (det_frame_pos y).ne'

@[simp] theorem coe_frameEquiv (y : V K n) :
    (frameEquiv y : V K n →L[ℝ] V K n) = frame y :=
  ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _

@[simp] theorem frameEquiv_apply (y v : V K n) : frameEquiv y v = frame y v := by
  rw [← coe_frameEquiv, ContinuousLinearEquiv.coe_coe]

theorem continuous_frame : Continuous (frame : V K n → V K n →L[ℝ] V K n) := by
  have h1 : Continuous fun y : V K n => √(1 + ‖y‖ ^ 2) := by fun_prop
  have h2 : ∀ y : V K n, √(1 + ‖y‖ ^ 2) ≠ 0 := fun y => (Real.sqrt_pos.2 (by positivity)).ne'
  refine continuous_clm_apply.2 fun v => ?_
  have h3 : Continuous fun y : V K n => rmulB y (hdotL y v) :=
    (rmulB (K := K) (n := n)).continuous.clm_apply
      ((hdotL (K := K) (n := n)).continuous.clm_apply continuous_const)
  simp only [rmulB_apply, hdotL_apply] at h3
  simp only [frame_apply]
  have h4 : ∀ y : V K n, 1 + √(1 + ‖y‖ ^ 2) ≠ 0 := fun y => by positivity
  have h5 : Continuous fun y : V K n => ⟪y, v⟫ := by fun_prop
  exact (continuous_const.add (((continuous_const.add h1).inv₀ h4).smul h3)).sub
    (((h1.inv₀ h2).mul h5).smul continuous_id)

end QuaternionicCayleyMERigidity.Lib.Taut
