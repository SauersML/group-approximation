/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Model.Boost
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The hyperbolic distance

`cosh d(x,y) = ‖1 - hdot x y‖ / (√(1 - ‖x‖ ^ 2) * √(1 - ‖y‖ ^ 2))`. The right side is invariant under
the group (`one_sub_hdot_frac`), and for the triangle inequality one may move the middle point to the
centre, where it is the inequality of Cauchy and Schwarz. The topology is that of the ball, and closed
balls are compact.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

/-- The hyperbolic cosine of the distance. -/
noncomputable def coshD (x y : Hyp K n) : ℝ :=
  ‖1 - hdot (x : V K n) y‖ * (ch (x : V K n) * ch (y : V K n))

theorem ch_frac (g : hypGroup K n) {x : V K n} (hx : ‖x‖ < 1) :
    ch (frac g x) = ‖den g x‖ * ch x := by
  have h := one_sub_norm_sq_frac g hx.le
  have h1 : 0 < ‖den g x‖ := norm_pos_iff.2 (den_ne_zero g hx.le)
  have h2 : √(1 - ‖x‖ ^ 2) = ‖den g x‖ * √(1 - ‖frac g x‖ ^ 2) := by
    rw [← h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1.le]
  rw [ch, ch, h2, mul_inv, ← mul_assoc, mul_inv_cancel₀ h1.ne', one_mul]

theorem coshD_smul (g : hypGroup K n) (x y : Hyp K n) : coshD (g • x) (g • y) = coshD x y := by
  have h := norm_one_sub_hdot_frac g x.norm_lt.le y.norm_lt.le
  rw [coshD, coshD, Hyp.val_smul, Hyp.val_smul, ch_frac g x.norm_lt, ch_frac g y.norm_lt, ← h]
  ring

theorem coshD_comm (x y : Hyp K n) : coshD x y = coshD y x := by
  have h : ‖1 - hdot (x : V K n) y‖ = ‖1 - hdot (y : V K n) x‖ := by
    rw [← norm_star_eq, star_sub, star_one, star_hdot]
  rw [coshD, coshD, h, mul_comm (ch _)]

theorem coshD_zero_left (x : Hyp K n) : coshD 0 x = ch (x : V K n) := by
  simp [coshD]

/-- The Euclidean distance is bounded by the hyperbolic one. -/
theorem one_add_le_coshD (x y : Hyp K n) :
    1 + ‖(x : V K n) - y‖ ^ 2 / 2 ≤ coshD x y := by
  have hx := one_sub_norm_sq_pos x.norm_lt
  have hy := one_sub_norm_sq_pos y.norm_lt
  set a := √(1 - ‖(x : V K n)‖ ^ 2) with ha
  set b := √(1 - ‖(y : V K n)‖ ^ 2) with hb
  have ha0 : 0 < a := Real.sqrt_pos.2 hx
  have hb0 : 0 < b := Real.sqrt_pos.2 hy
  have ha2 : a ^ 2 = 1 - ‖(x : V K n)‖ ^ 2 := Real.sq_sqrt hx.le
  have hb2 : b ^ 2 = 1 - ‖(y : V K n)‖ ^ 2 := Real.sq_sqrt hy.le
  have ha1 : a ≤ 1 := by nlinarith [norm_nonneg (x : V K n)]
  have hb1 : b ≤ 1 := by nlinarith [norm_nonneg (y : V K n)]
  have h1 : 1 - ⟪(x : V K n), y⟫ ≤ ‖1 - hdot (x : V K n) y‖ := by
    have h := abs_inner_one_le (1 - hdot (x : V K n) y)
    rw [inner_sub_right, inner_one_hdot, real_inner_self_eq_norm_sq, norm_one, one_pow] at h
    exact (le_abs_self _).trans h
  have h2 := norm_sub_sq_real (x : V K n) y
  have h3 : coshD x y = ‖1 - hdot (x : V K n) y‖ / (a * b) := by
    rw [coshD, ch, ch, ← mul_inv, div_eq_mul_inv]
  have hab : a * b ≤ 1 := mul_le_one₀ ha1 hb0.le hb1
  have h4 : a * b * (1 + ‖(x : V K n) - y‖ ^ 2 / 2) ≤ 1 - ⟪(x : V K n), y⟫ := by
    nlinarith [sq_nonneg (a - b), sq_nonneg ‖(x : V K n) - y‖]
  rw [h3, le_div_iff₀ (mul_pos ha0 hb0), mul_comm]
  exact h4.trans h1

theorem one_le_coshD (x y : Hyp K n) : 1 ≤ coshD x y := by
  have h := one_add_le_coshD x y
  nlinarith [sq_nonneg ‖(x : V K n) - y‖]

/-- The hyperbolic distance, as a function. -/
noncomputable def hdist (x y : Hyp K n) : ℝ := Real.arcosh (coshD x y)

theorem cosh_hdist (x y : Hyp K n) : Real.cosh (hdist x y) = coshD x y :=
  Real.cosh_arcosh (one_le_coshD x y)

theorem hdist_nonneg (x y : Hyp K n) : 0 ≤ hdist x y := Real.arcosh_nonneg (one_le_coshD x y)

theorem hdist_smul (g : hypGroup K n) (x y : Hyp K n) : hdist (g • x) (g • y) = hdist x y := by
  rw [hdist, coshD_smul, hdist]

theorem hdist_comm (x y : Hyp K n) : hdist x y = hdist y x := by
  rw [hdist, coshD_comm, hdist]

theorem coshD_self (x : Hyp K n) : coshD x x = 1 := by
  rw [← boost_smul_zero x, coshD_smul, coshD_zero_left, Hyp.val_zero, ch_zero]

theorem hdist_self (x : Hyp K n) : hdist x x = 0 := by
  rw [hdist, Real.arcosh_eq_zero_iff (one_le_coshD x x), coshD_self]

theorem sinh_hdist_zero (x : Hyp K n) :
    Real.sinh (hdist 0 x) = ch (x : V K n) * ‖(x : V K n)‖ := by
  have h1 := Real.sinh_nonneg_iff.2 (hdist_nonneg 0 x)
  have hc := ch_pos x.norm_lt
  have h2 : 0 ≤ ch (x : V K n) * ‖(x : V K n)‖ := by positivity
  refine (sq_eq_sq₀ h1 h2).1 ?_
  rw [Real.sinh_sq, cosh_hdist, coshD_zero_left, mul_pow, norm_sq_eq_ch x.norm_lt]
  field_simp

theorem coshD_le_cosh_add (x y : Hyp K n) :
    coshD x y ≤ Real.cosh (hdist 0 x + hdist 0 y) := by
  have hx := ch_pos x.norm_lt
  have hy := ch_pos y.norm_lt
  rw [Real.cosh_add, cosh_hdist, cosh_hdist, coshD_zero_left, coshD_zero_left, sinh_hdist_zero,
    sinh_hdist_zero, coshD]
  have h : ‖1 - hdot (x : V K n) y‖ ≤ 1 + ‖(x : V K n)‖ * ‖(y : V K n)‖ :=
    (norm_one_sub_le _).trans (by linarith [norm_hdot_le (x : V K n) y])
  calc _ ≤ (1 + ‖(x : V K n)‖ * ‖(y : V K n)‖) * (ch (x : V K n) * ch (y : V K n)) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

theorem hdist_triangle (x y z : Hyp K n) : hdist x z ≤ hdist x y + hdist y z := by
  have h0 : ∀ a b : Hyp K n, hdist a b ≤ hdist 0 a + hdist 0 b := fun a b => by
    have h := coshD_le_cosh_add a b
    rw [← cosh_hdist, Real.cosh_le_cosh, abs_of_nonneg (hdist_nonneg a b),
      abs_of_nonneg (add_nonneg (hdist_nonneg _ _) (hdist_nonneg _ _))] at h
    exact h
  have h := h0 ((boost y)⁻¹ • x) ((boost y)⁻¹ • z)
  have h1 : ∀ a : Hyp K n, hdist 0 ((boost y)⁻¹ • a) = hdist y a := fun a => by
    rw [← hdist_smul (boost y), smul_inv_smul, boost_smul_zero]
  rwa [hdist_smul, h1, h1, hdist_comm y x] at h

theorem continuous_hdist : Continuous fun p : Hyp K n × Hyp K n => hdist p.1 p.2 := by
  have h1 : Continuous fun p : Hyp K n × Hyp K n => coshD p.1 p.2 := by
    have hd : Continuous fun p : Hyp K n × Hyp K n => hdot (p.1 : V K n) p.2 := by
      unfold hdot
      refine continuous_finsetSum _ fun i _ => ?_
      exact (continuous_star.comp ((PiLp.continuous_apply 2 _ i).comp
        (Hyp.continuous_val.comp continuous_fst))).mul ((PiLp.continuous_apply 2 _ i).comp
        (Hyp.continuous_val.comp continuous_snd))
    exact (continuous_const.sub hd).norm.mul
      ((continuous_ch.comp continuous_fst).mul (continuous_ch.comp continuous_snd))
  exact Real.continuousOn_arcosh.comp_continuous h1 fun p => one_le_coshD p.1 p.2

theorem isOpen_iff_hdist (s : Set (Hyp K n)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, hdist x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    obtain ⟨U, hU, rfl⟩ := Hyp.isOpenEmbedding_val.isInducing.isOpen_iff.1 hs
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
    have h1 : 1 < 1 + r ^ 2 / 2 := by
      have : 0 < r ^ 2 / 2 := by positivity
      linarith
    refine ⟨Real.arcosh (1 + r ^ 2 / 2), Real.arcosh_pos h1, fun y hy => hrU ?_⟩
    have h2 : coshD x y < 1 + r ^ 2 / 2 :=
      (Real.arcosh_lt_arcosh (by linarith [one_le_coshD x y]) (by linarith)).1 hy
    have h3 : ‖(x : V K n) - y‖ ^ 2 < r ^ 2 := by linarith [one_add_le_coshD x y]
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hr.le h3
  · intro h
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨ε, hε, hs⟩ := h x hx
    have hc : Continuous fun y : Hyp K n => hdist x y :=
      (continuous_hdist (K := K) (n := n)).comp' (f := fun y => (x, y))
        (continuous_const.prodMk continuous_id)
    have ho : {y | hdist x y < ε} ∈ nhds x :=
      (isOpen_lt hc continuous_const).mem_nhds (by simpa [hdist_self] using hε)
    exact Filter.mem_of_superset ho fun y hy => hs y hy

/-- The hyperbolic distance. The topology is, by definition, that of the ball. -/
noncomputable instance : MetricSpace (Hyp K n) :=
  MetricSpace.ofDistTopology hdist hdist_self hdist_comm hdist_triangle isOpen_iff_hdist
    fun x y h => by
      have h1 := (Real.arcosh_eq_zero_iff (one_le_coshD x y)).1 h
      have h2 := one_add_le_coshD x y
      have h3 : ‖(x : V K n) - y‖ ^ 2 = 0 :=
        le_antisymm (by linarith) (sq_nonneg _)
      exact Hyp.ext (sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3)))

theorem Hyp.dist_eq (x y : Hyp K n) : dist x y = hdist x y := rfl

theorem Hyp.cosh_dist_eq (x y : Hyp K n) : Real.cosh (dist x y) = coshD x y := cosh_hdist x y

theorem Hyp.cosh_dist (x y : Hyp K n) : Real.cosh (dist x y) =
    ‖1 - hdot (x : V K n) y‖ / (√(1 - ‖(x : V K n)‖ ^ 2) * √(1 - ‖(y : V K n)‖ ^ 2)) := by
  rw [Hyp.cosh_dist_eq, coshD, ch, ch, ← mul_inv, div_eq_mul_inv]

theorem Hyp.cosh_dist_zero (x : Hyp K n) : Real.cosh (dist 0 x) = ch (x : V K n) := by
  rw [Hyp.cosh_dist_eq, coshD_zero_left]

theorem Hyp.sinh_dist_zero (x : Hyp K n) :
    Real.sinh (dist 0 x) = ch (x : V K n) * ‖(x : V K n)‖ := sinh_hdist_zero x

theorem Hyp.tanh_dist_zero (x : Hyp K n) : Real.tanh (dist 0 x) = ‖(x : V K n)‖ := by
  rw [Real.tanh_eq_sinh_div_cosh, Hyp.sinh_dist_zero, Hyp.cosh_dist_zero,
    mul_div_cancel_left₀ _ (ch_pos x.norm_lt).ne']

instance : IsIsometricSMul (hypGroup K n) (Hyp K n) :=
  ⟨fun g => isometry_iff_dist_eq.2 fun x y => hdist_smul g x y⟩

theorem Hyp.isCompact_closedBall_zero (r : ℝ) : IsCompact (Metric.closedBall (0 : Hyp K n) r) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [Metric.closedBall_eq_empty.2 hr]
    exact isCompact_empty
  rw [Hyp.isOpenEmbedding_val.isInducing.isCompact_iff]
  have h : Hyp.val '' Metric.closedBall (0 : Hyp K n) r =
      {x : V K n | ‖x‖ < 1 ∧ ch x ≤ Real.cosh r} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.norm_lt, ?_⟩
      rw [Metric.mem_closedBall, dist_comm] at hy
      rw [← Hyp.cosh_dist_zero, Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg hr]
      exact hy
    · rintro ⟨hx, hc⟩
      refine ⟨Hyp.mk x hx, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_comm]
      have h1 := Hyp.cosh_dist_zero (Hyp.mk x hx)
      rw [Hyp.val_mk] at h1
      rw [← h1, Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg hr] at hc
      exact hc
  have hcr := Real.cosh_pos r
  have h' : {x : V K n | ‖x‖ < 1 ∧ ch x ≤ Real.cosh r} =
      Metric.closedBall 0 (√(1 - (Real.cosh r)⁻¹ ^ 2)) := by
    have h1 : (Real.cosh r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh r)
    have h2 : 0 < (Real.cosh r)⁻¹ := inv_pos.2 hcr
    have h3 : 0 ≤ 1 - (Real.cosh r)⁻¹ ^ 2 := by nlinarith
    ext x
    rw [mem_closedBall_zero_iff, Real.le_sqrt (norm_nonneg x) h3]
    constructor
    · rintro ⟨hx, hc⟩
      have h4 : (Real.cosh r)⁻¹ ≤ (ch x)⁻¹ := inv_anti₀ (ch_pos hx) hc
      have h5 := norm_sq_eq_ch hx
      nlinarith
    · intro hx
      have h6 : ‖x‖ < 1 := by nlinarith [norm_nonneg x, pow_pos h2 2]
      refine ⟨h6, ?_⟩
      have h5 := norm_sq_eq_ch h6
      have h7 : (Real.cosh r)⁻¹ ^ 2 ≤ (ch x)⁻¹ ^ 2 := by linarith
      have h8 : (Real.cosh r)⁻¹ ≤ (ch x)⁻¹ :=
        le_of_sq_le_sq h7 (inv_pos.2 (ch_pos h6)).le
      exact (inv_le_inv₀ hcr (ch_pos h6)).1 h8
  rw [h, h']
  exact isCompact_closedBall _ _

/-- Closed balls are compact. In particular hyperbolic space is complete. -/
instance : ProperSpace (Hyp K n) :=
  ⟨fun x r => (Hyp.isCompact_closedBall_zero (r + dist x 0)).of_isClosed_subset
    Metric.isClosed_closedBall (Metric.closedBall_subset_closedBall' le_rfl)⟩

end QuaternionicCayleyMERigidity.Lib.Taut
