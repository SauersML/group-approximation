/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Deform.Statement
public import QuaternionicCayleyMERigidity.Taut.Model.Frame
public import QuaternionicCayleyMERigidity.Taut.Model.Geodesic
public import QuaternionicCayleyMERigidity.Taut.Model.Visual

/-!
# Hyperbolic space over `ℝ`, `ℂ` and the quaternions has all the properties that the proof uses

`hypSpace` puts together what the other files prove for the ball model, read in the chart
`y ↦ y / √(1 + ‖y‖ ^ 2)` of all of `K ^ n`: the distance, the orthonormal frame, the Busemann functions
with their gradients, the visual measures with the second half of formula (0.1) of G. Besson,
G. Courtois and S. Gallot, and the volume entropy.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

/-- The gradient of the Busemann function of `ξ` at `chart y`, in the frame. -/
noncomputable def gradFrame (ξ : Bdry K n) (y : V K n) : V K n :=
  -(((boost (chart y))⁻¹ • ξ : Bdry K n) : V K n)

theorem norm_gradFrame (ξ : Bdry K n) (y : V K n) : ‖gradFrame ξ y‖ = 1 := by
  rw [gradFrame, norm_neg, Bdry.norm_eq]

theorem continuous_gradFrame (ξ : Bdry K n) : Continuous (gradFrame ξ) := by
  have h1 : Continuous fun y : V K n => boost (chart y) :=
    (continuous_boost (K := K) (n := n)).comp' (chart (K := K) (n := n)).continuous
  have h : Continuous fun y : V K n => (boost (chart y))⁻¹ • ξ := h1.inv.smul continuous_const
  exact (Bdry.continuous_val.comp h).neg

theorem continuous_gradFrame_left (y : V K n) :
    Continuous fun ξ : Bdry K n => gradFrame ξ y :=
  (Bdry.continuous_val.comp (continuous_const_smul (boost (chart y))⁻¹)).neg

/-- The derivative of a Busemann function, in the chart and the frame. -/
theorem hasFDerivAt_buse_chart (ξ : Bdry K n) (y : V K n) :
    HasFDerivAt (fun z : V K n => buse ξ (chart z))
      ((innerSL ℝ (gradFrame ξ y)).comp (frame y)) y := by
  have h0 : (((boost (chart y))⁻¹ • chart y : Hyp K n) : V K n) = 0 := by
    rw [boost_inv_smul, Hyp.val_zero]
  have h1 := hasFDerivAt_buseV_zero (((boost (chart y))⁻¹ • ξ : Bdry K n) : V K n)
  rw [← h0] at h1
  have h2 := (HasFDerivAt.comp
    (f := fun z : V K n => (((boost (chart y))⁻¹ • chart z : Hyp K n) : V K n)) y h1
    (hasFDerivAt_frame y)).sub_const
    (buse ((boost (chart y))⁻¹ • ξ) ((boost (chart y))⁻¹ • (0 : Hyp K n)))
  have h3 : (-innerSL ℝ (((boost (chart y))⁻¹ • ξ : Bdry K n) : V K n) : V K n →L[ℝ] ℝ) =
      innerSL ℝ (gradFrame ξ y) := by
    rw [gradFrame, map_neg]
  rw [h3] at h2
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
  have h4 := buse_smul (boost (chart y))⁻¹ ξ (chart z)
  change buse ξ (chart z) = buse ((boost (chart y))⁻¹ • ξ) ((boost (chart y))⁻¹ • chart z) - _
  rw [h4, add_sub_cancel_right]

theorem differentiableAt_ch {x : V K n} (hx : ‖x‖ < 1) :
    DifferentiableAt ℝ (ch : V K n → ℝ) x := by
  have h := one_sub_norm_sq_pos hx
  have h1 : DifferentiableAt ℝ (fun x : V K n => 1 - ‖x‖ ^ 2) x :=
    (hasFDerivAt_one_sub_norm_sq x).differentiableAt
  exact (h1.sqrt h.ne').inv (Real.sqrt_pos.2 h).ne'

/-- Two points are joined by a path whose speed is at most their distance. -/
theorem exists_path [Nontrivial (V K n)] (y z : V K n) :
    ∃ c c' : ℝ → V K n, c 0 = y ∧ c 1 = z ∧
      ∀ t, HasDerivAt c (c' t) t ∧ ‖frame (c t) (c' t)‖ ≤ dist (chart y) (chart z) := by
  obtain ⟨d, hd⟩ : ∃ d, d = dist (chart y) (chart z) := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := hd ▸ dist_nonneg
  rw [← hd]
  obtain ⟨g, hg⟩ : ∃ g, g = boost (chart y) := ⟨_, rfl⟩
  have hg0 : g • (0 : Hyp K n) = chart y := by rw [hg, boost_smul_zero]
  obtain ⟨ξ, hξ⟩ := exists_geo (g⁻¹ • chart z)
  have h1 : dist 0 (g⁻¹ • chart z) = d := by
    rw [← dist_smul g, hg0, smul_inv_smul, hd]
  rw [h1] at hξ
  have hdiff : ∀ t : ℝ, DifferentiableAt ℝ
      (fun t : ℝ => chart.symm (g • geo ξ (t * d))) t := by
    intro t
    have h2 : DifferentiableAt ℝ (fun t : ℝ => (geo ξ (t * d) : V K n)) t := by
      simp only [val_geo, Real.tanh_eq_sinh_div_cosh]
      have h3 : DifferentiableAt ℝ (fun t : ℝ => t * d) t := differentiableAt_id.mul_const d
      exact (h3.sinh.div h3.cosh (Real.cosh_pos _).ne').smul_const _
    have h3 : DifferentiableAt ℝ (fun t : ℝ => ((g • geo ξ (t * d) : Hyp K n) : V K n)) t :=
      DifferentiableAt.comp (g := frac g) (f := fun t : ℝ => (geo ξ (t * d) : V K n)) t
        (differentiableAt_frac g (geo ξ (t * d)).norm_lt.le) h2
    have h4 : DifferentiableAt ℝ (fun t : ℝ => ch ((g • geo ξ (t * d) : Hyp K n) : V K n)) t :=
      DifferentiableAt.comp (g := (ch : V K n → ℝ))
        (f := fun t : ℝ => ((g • geo ξ (t * d) : Hyp K n) : V K n)) t
        (differentiableAt_ch (g • geo ξ (t * d) : Hyp K n).norm_lt) h3
    simp only [chart_symm_apply]
    exact h4.smul h3
  refine ⟨fun t => chart.symm (g • geo ξ (t * d)),
    deriv fun t => chart.symm (g • geo ξ (t * d)), ?_, ?_, fun t => ⟨(hdiff t).hasDerivAt, ?_⟩⟩
  · change chart.symm (g • geo ξ (0 * d)) = y
    rw [zero_mul, geo_zero, hg0, Homeomorph.symm_apply_apply]
  · change chart.symm (g • geo ξ (1 * d)) = z
    rw [one_mul, hξ, smul_inv_smul, Homeomorph.symm_apply_apply]
  · have h2 := (hasFDerivAt_frame (chart.symm (g • geo ξ (t * d)))).comp_hasDerivAt t
      (hdiff t).hasDerivAt
    refine h2.le_of_lip' hd0 (Filter.Eventually.of_forall fun s => ?_)
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply, boost_inv_smul, Hyp.val_zero,
      sub_zero]
    rw [← Hyp.tanh_dist_zero, ← boost_inv_smul (g • geo ξ (t * d)), dist_smul, dist_smul,
      dist_geo]
    refine (tanh_le_self (abs_nonneg _)).trans (le_of_eq ?_)
    rw [← sub_mul, abs_mul, abs_of_nonneg hd0, Real.norm_eq_abs, abs_sub_comm, mul_comm]

variable [MeasurableSpace K] [BorelSpace K]

theorem two_le_mul_finrank (hn : 2 ≤ n) : 2 ≤ n * Module.finrank ℝ K :=
  hn.trans (Nat.le_mul_of_pos_right n Module.finrank_pos)

theorem entropy_pos (hn : 2 ≤ n) : (0 : ℝ) < entropy K n := by
  have h1 := two_le_mul_finrank (K := K) hn
  have h2 : 0 < Module.finrank ℝ K := Module.finrank_pos
  have h3 : 0 < entropy K n := by
    rw [entropy]
    omega
  exact_mod_cast h3

/-- **Hyperbolic space of dimension `n ≥ 2` over `K`, read in the chart.** -/
noncomputable def hypSpace (hn : 2 ≤ n) : Deform.Space (V K n) (Bdry K n) where
  dist y z := dist (chart y : Hyp K n) (chart z)
  L := frameEquiv
  β ξ y := buse ξ (chart y)
  u := gradFrame
  ν y := visual (chart y)
  h := entropy K n
  h_pos := entropy_pos hn
  prob _ := isProbabilityMeasure_visual (two_le_mul_finrank hn) _
  noAtoms _ := noAtoms_visual (two_le_mul_finrank hn) _
  ac _ _ := visual_absolutelyContinuous _ _
  L_cont := by
    simp only [coe_frameEquiv]
    exact continuous_frame
  L_det y := by
    rw [coe_frameEquiv]
    exact det_frame_pos y
  norm_u := norm_gradFrame
  u_cont := continuous_gradFrame
  u_meas y := (continuous_gradFrame_left y).measurable
  deriv_β ξ y := by
    rw [coe_frameEquiv]
    exact hasFDerivAt_buse_chart ξ y
  second_moment y v := by
    have h := integral_inner_sq_visual (two_le_mul_finrank hn) (boost (chart y))⁻¹
      (boost_inv_smul (chart y)) v
    simp only [gradFrame, inner_neg_left, neg_sq]
    exact h
  β_le ξ y z := (le_abs_self _).trans (abs_buse_sub_le ξ _ _)
  le_β y z ε hε := by
    haveI : Nontrivial (V K n) := Module.nontrivial_of_finrank_pos (R := ℝ)
      (by have := two_le_finrank_V (two_le_mul_finrank (K := K) hn); omega)
    obtain ⟨ξ, hξ⟩ := exists_buse_sub_eq (chart y : Hyp K n) (chart z)
    refine visual_ne_zero_of_isOpen _ (isOpen_lt continuous_const
      ((continuous_buse_left _).sub (continuous_buse_left _))) ⟨ξ, ?_⟩
    change dist (chart y : Hyp K n) (chart z) - ε < buse ξ (chart y) - buse ξ (chart z)
    rw [hξ]
    linarith
  path y z := by
    haveI : Nontrivial (V K n) := Module.nontrivial_of_finrank_pos (R := ℝ)
      (by have := two_le_finrank_V (two_le_mul_finrank (K := K) hn); omega)
    obtain ⟨c, c', h0, h1, h⟩ := exists_path y z
    refine ⟨c, c', h0, h1, fun t _ => ⟨(h t).1, ?_⟩⟩
    rw [frameEquiv_apply]
    exact (h t).2
  proper y r := by
    have h1 : IsCompact ((chart : V K n → Hyp K n) ⁻¹' Metric.closedBall (chart y) r) :=
      (Homeomorph.isCompact_preimage chart).2 (isCompact_closedBall _ _)
    have h2 : (chart : V K n → Hyp K n) ⁻¹' Metric.closedBall (chart y) r =
        {z : V K n | dist (chart y : Hyp K n) (chart z) ≤ r} := by
      ext z
      change dist (chart z : Hyp K n) (chart y) ≤ r ↔ dist (chart y : Hyp K n) (chart z) ≤ r
      rw [dist_comm]
    rw [h2] at h1
    exact h1
  dist_cont _ := continuous_const.dist chart.continuous
  dist_self _ := dist_self _
  eq_of_dist _ _ h := chart.injective (dist_eq_zero.1 h)

end QuaternionicCayleyMERigidity.Lib.Taut
