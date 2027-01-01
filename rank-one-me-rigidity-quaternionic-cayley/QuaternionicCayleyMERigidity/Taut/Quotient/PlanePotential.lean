/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Plane.Frame
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false

/-!
# A smooth function on the hyperbolic plane with compact sublevel sets and bounded gradient

In the chart of the plane over a product that multiplies the norms, the function is
`log (1 + ‖y‖ ^ 2)`. For the point `x = pt y` of the ball it is `-log (1 - ‖x‖ ^ 2)`, twice the
logarithm of the hyperbolic cosine of the distance from the centre. The metric at `x` is
`((1 - ‖x‖ ^ 2) ‖w‖ ^ 2 + form x w) / (1 - ‖x‖ ^ 2) ^ 2`, and `form x w` is at least `⟪x, w⟫ ^ 2`.
So the gradient, which is `2 x / (1 - ‖x‖ ^ 2)` in the ball, has length at most 2.

Such a function gives the cut-offs of M. P. Gaffney (*A special Stokes's theorem for complete
Riemannian manifolds*, Annals of Mathematics 60, 1954). The formula for the metric is classical.
-/

@[expose] public section

open Metric Set Filter Topology
open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut.Plane

theorem one_sub_norm_pt_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (y : E) :
    1 - ‖pt y‖ ^ 2 = (1 + ‖y‖ ^ 2)⁻¹ := by
  have hs : 0 < 1 + ‖y‖ ^ 2 := by positivity
  rw [pt, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hs.le]
  field_simp
  ring

theorem hasFDerivAt_pt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (y : E) :
    HasFDerivAt (pt : E → E) (fderiv ℝ (pt : E → E) y) y :=
  ((contDiff_pt (n := 1)).differentiable one_ne_zero y).hasFDerivAt

namespace Model

variable {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (M : Model E W V)

/-- The frame is the derivative of the chart followed by that of the motion. -/
theorem fr_eq_comp (y : E) :
    M.fr y = (fderiv ℝ (M.mot (pt y)) (pt y)).comp (fderiv ℝ (pt : E → E) y) := by
  have h : HasFDerivAt (fun z => M.mot (pt y) (pt z))
      ((fderiv ℝ (M.mot (pt y)) (pt y)).comp (fderiv ℝ (pt : E → E) y)) y :=
    HasFDerivAt.comp (g := M.mot (pt y)) (f := (pt : E → E)) y
      (hasFDerivAt_mot (norm_pt_lt y) (norm_pt_lt y)) (hasFDerivAt_pt y)
  exact (hasFDerivAt_fr (M := M) y).unique h

/-- The radial part of a tangent vector is at most its length. -/
theorem abs_inner_pt_le (y v : E) : |⟪pt y, fderiv ℝ (pt : E → E) y v⟫| ≤
    ‖M.fr y v‖ * (1 - ‖pt y‖ ^ 2) := by
  have hs : 0 < 1 - ‖pt y‖ ^ 2 := by
    rw [one_sub_norm_pt_sq]
    positivity
  have h1 : M.fr y v = fderiv ℝ (M.mot (pt y)) (pt y) (fderiv ℝ (pt : E → E) y v) :=
    congrArg (fun A : E →L[ℝ] E => A v) (M.fr_eq_comp y)
  rw [h1]
  generalize fderiv ℝ (pt : E → E) y v = w
  have h2 := norm_fderiv_mot (M := M) (norm_pt_lt y) w
  have h3 := M.inner_sq_le_form (pt y) w
  have h4 := mul_nonneg hs.le (sq_nonneg ‖w‖)
  have h5 : ⟪pt y, w⟫ ^ 2 ≤
      (‖fderiv ℝ (M.mot (pt y)) (pt y) w‖ * (1 - ‖pt y‖ ^ 2)) ^ 2 := by
    rw [mul_pow, h2]
    linarith
  have h6 := sq_le_sq.1 h5
  rwa [abs_of_nonneg (mul_nonneg (norm_nonneg _) hs.le)] at h6

/-- **A smooth function with compact sublevel sets and bounded gradient.** -/
theorem exists_potential [FiniteDimensional ℝ E] : ∃ ρ : E → ℝ, ContDiff ℝ 1 ρ ∧
    (∀ r, IsCompact {y | ρ y ≤ r}) ∧ ∀ y v, |fderiv ℝ ρ y v| ≤ 2 * ‖M.frEquiv y v‖ := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  have hpos : ∀ y : E, 0 < 1 + ‖y‖ ^ 2 := fun y => by positivity
  have hρ : ContDiff ℝ 1 fun y : E => Real.log (1 + ‖y‖ ^ 2) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).log fun y => (hpos y).ne'
  refine ⟨fun y => Real.log (1 + ‖y‖ ^ 2), hρ, fun r => ?_, fun y v => ?_⟩
  · refine (isCompact_closedBall (0 : E) (√(Real.exp r))).of_isClosed_subset
      (isClosed_le hρ.continuous continuous_const) fun y hy => ?_
    have h1 : 1 + ‖y‖ ^ 2 ≤ Real.exp r := (Real.log_le_iff_le_exp (hpos y)).1 hy
    rw [mem_closedBall_zero_iff]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  · have hs : 0 < 1 - ‖pt y‖ ^ 2 := by
      rw [one_sub_norm_pt_sq]
      exact inv_pos.2 (hpos y)
    have e : (fun z : E => Real.log (1 + ‖z‖ ^ 2)) = fun z => -Real.log (1 - ‖pt z‖ ^ 2) :=
      funext fun z => by rw [one_sub_norm_pt_sq, Real.log_inv, neg_neg]
    have h1 : HasFDerivAt (fun z : E => ‖pt z‖ ^ 2)
        ((2 : ℝ) • (innerSL ℝ (pt y)).comp (fderiv ℝ (pt : E → E) y)) y :=
      (hasFDerivAt_pt y).norm_sq.congr_fderiv (ContinuousLinearMap.ext fun w => by simp)
    have h2 : HasFDerivAt (fun z : E => Real.log (1 + ‖z‖ ^ 2))
        (-((1 - ‖pt y‖ ^ 2)⁻¹ •
          -((2 : ℝ) • (innerSL ℝ (pt y)).comp (fderiv ℝ (pt : E → E) y)))) y := by
      rw [e]
      exact ((h1.const_sub 1).log hs.ne').neg
    have h3 : fderiv ℝ (fun z : E => Real.log (1 + ‖z‖ ^ 2)) y v =
        2 * ⟪pt y, fderiv ℝ (pt : E → E) y v⟫ / (1 - ‖pt y‖ ^ 2) := by
      rw [h2.fderiv]
      change -((1 - ‖pt y‖ ^ 2)⁻¹ * -(2 * ⟪pt y, fderiv ℝ (pt : E → E) y v⟫)) = _
      ring
    have h4 := M.abs_inner_pt_le y v
    rw [h3, frEquiv_apply, abs_div, abs_mul, abs_two, abs_of_pos hs, div_le_iff₀ hs]
    linarith

end Model

end QuaternionicCayleyMERigidity.Lib.Taut.Plane
