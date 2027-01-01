/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Cayley.OctoLine
public import QuaternionicCayleyMERigidity.Taut.Plane.Space
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

set_option autoImplicit false

/-!
# The Cayley hyperbolic plane

The octonions `𝕆` with the product `(k, v) ↦ k* v` satisfy the axioms of `Comp`, and the projections
to the Cayley lines in `𝕆² = ℝ¹⁶` belong to this product. So the unit ball of `𝕆²` is a model of the
Cayley hyperbolic plane (`cayleyModel`), and `cayleyPlane` is this plane in the chart of the whole
space `𝕆²`, with all the properties that the proof of rigidity uses. Its dimension is 16, its lines
have dimension 8, and its volume entropy is `16 + 8 - 2 = 22` (`cayleyPlane_h`).

This file builds the space, not its group; that is `CayleyIsom` in `Frame/PlaneAllGroups`. The
isometry group is the real form `F₄(-20)` of the exceptional group `F₄`; it is neither defined nor
used here, and nothing is claimed about it or its lattices in this file. Enough motions are written
down in the Siegel domain. A theorem on this space can speak of groups that act on it by isometries,
properly and cocompactly.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut.Plane

open Cayley.Octo

/-! ### The octonions as a product that multiplies the norms -/

/-- The unit of the octonions. -/
noncomputable def octOne : Octonion := WithLp.toLp 2 (1, 0)

theorem conj_add' (x y : Octonion) : conj (x + y) = conj x + conj y :=
  oext (star_add x.fst y.fst) (neg_add x.snd y.snd)

theorem conj_smul' (r : ℝ) (x : Octonion) : conj (r • x) = r • conj x :=
  oext (Quaternion.star_smul r x.fst) (smul_neg r x.snd).symm

theorem mul_add_right' (x y z : Octonion) : mul x (y + z) = mul x y + mul x z := by
  refine oext ?_ ?_
  · change x.fst * (y.fst + z.fst) - (y.snd + z.snd) * star x.snd =
      x.fst * y.fst - y.snd * star x.snd + (x.fst * z.fst - z.snd * star x.snd)
    rw [mul_add, add_mul]
    abel
  · change star x.fst * (y.snd + z.snd) + (y.fst + z.fst) * x.snd =
      star x.fst * y.snd + y.fst * x.snd + (star x.fst * z.snd + z.fst * x.snd)
    rw [mul_add, add_mul]
    abel

theorem conj_octOne_mul (x : Octonion) : mul (conj octOne) x = x := by
  refine oext ?_ ?_
  · change star (1 : Quaternion ℝ) * x.fst - x.snd * star (-(0 : Quaternion ℝ)) = x.fst
    rw [star_one, one_mul, neg_zero, star_zero, mul_zero, sub_zero]
  · change star (star (1 : Quaternion ℝ)) * x.snd + x.fst * -(0 : Quaternion ℝ) = x.snd
    rw [star_star, one_mul, neg_zero, mul_zero, add_zero]

theorem norm_octOne : ‖octOne‖ = 1 := by
  have h : ⟪octOne, octOne⟫ = 1 := by
    rw [inner_eq]
    change (1 : ℝ) * 1 + 0 * 0 + 0 * 0 + 0 * 0 + (0 * 0 + 0 * 0 + 0 * 0 + 0 * 0) = 1
    norm_num
  rw [real_inner_self_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem norm_mul' (x y : Octonion) : ‖mul x y‖ = ‖x‖ * ‖y‖ := by
  have h := inner_mul_self x y
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    ← mul_pow] at h
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

theorem norm_conj' (x : Octonion) : ‖conj x‖ = ‖x‖ := by
  have h := inner_conj_self x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- The product `k* v`. -/
noncomputable def mulB : Octonion →L[ℝ] Octonion →L[ℝ] Octonion :=
  LinearMap.toContinuousBilinearMap (LinearMap.mk₂ ℝ (fun k v => mul (conj k) v)
    (fun k k' v => by simp only [conj_add', mul_add_left])
    (fun r k v => by simp only [conj_smul', mul_smul_left])
    (fun k v v' => mul_add_right' _ v v')
    fun r k v => mul_smul_right r _ v)

theorem mulB_apply (k v : Octonion) : mulB k v = mul (conj k) v := rfl

/-- The product `x y*`. -/
noncomputable def starB : Octonion →L[ℝ] Octonion →L[ℝ] Octonion :=
  LinearMap.toContinuousBilinearMap (LinearMap.mk₂ ℝ (fun x y => mul x (conj y))
    (fun x x' y => mul_add_left x x' _)
    (fun r x y => mul_smul_left r x _)
    (fun x y y' => by simp only [conj_add', mul_add_right'])
    fun r x y => by simp only [conj_smul', mul_smul_right])

theorem starB_apply (x y : Octonion) : starB x y = mul x (conj y) := rfl

/-- The octonions. -/
noncomputable def octComp : Comp Octonion Octonion where
  mul := mulB
  star := starB
  one := octOne
  norm_one := norm_octOne
  one_mul := conj_octOne_mul
  norm_mul k v := by rw [mulB_apply, norm_mul', norm_conj']
  inner_star x y k := by
    rw [starB_apply, mulB_apply, inner_mul_right_eq, inner_mul_left_eq, conj_conj, conj_conj]
  norm_star x y := by rw [starB_apply, norm_mul', norm_conj']

/-! ### The lines -/

/-- The projection to the Cayley line of a unit vector, as a continuous operator. -/
noncomputable def lineC (w : Tangent) : Tangent →L[ℝ] Tangent :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ Tangent +
    (⟪w.fst, w.fst⟫ - ⟪w.snd, w.snd⟫) • LinearMap.toContinuousLinearMap mirror +
    (2 : ℝ) • LinearMap.toContinuousBilinearMap cliff (mulB w.fst w.snd))

theorem lineC_apply (w v : Tangent) : lineC w v = lineOp w v := rfl

theorem coe_lineC (w : Tangent) : (lineC w : Tangent →ₗ[ℝ] Tangent) = lineOp w := rfl

theorem continuous_lineC : Continuous lineC := by
  have h1 : Continuous fun w : Tangent => w.fst :=
    continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ Octonion Octonion).continuous
  have h2 : Continuous fun w : Tangent => w.snd :=
    continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ Octonion Octonion).continuous
  have h3 : Continuous fun w : Tangent => mulB w.fst w.snd :=
    (mulB.continuous.comp h1).clm_apply h2
  have h4 : Continuous fun w : Tangent => ⟪w.fst, w.fst⟫ - ⟪w.snd, w.snd⟫ :=
    (h1.inner (𝕜 := ℝ) h1).sub (h2.inner (𝕜 := ℝ) h2)
  exact ((continuous_const.add (h4.smul continuous_const)).add
    (((LinearMap.toContinuousBilinearMap cliff).continuous.comp h3).const_smul (2 : ℝ))).const_smul
      (1 / 2 : ℝ)

/-- The Cayley lines. -/
noncomputable def cayleyLines : Bary.Lines Tangent where
  proj ξ := lineC ξ
  continuous_proj := continuous_lineC.comp continuous_subtype_val
  symm ξ v w := inner_lineOp ξ v w
  idem ξ v := lineOp_of_mem (norm_eq_of_mem_sphere ξ) (lineOp_mem (norm_eq_of_mem_sphere ξ) v)
  self ξ := lineOp_of_mem (norm_eq_of_mem_sphere ξ) (mem_cayleyLine ξ)

theorem inner_lineOp_self {w : Tangent} (hw : ‖w‖ = 1) (v : Tangent) : ⟪lineOp w v, v⟫ =
    ‖w.fst‖ ^ 2 * ‖v.fst‖ ^ 2 + ‖w.snd‖ ^ 2 * ‖v.snd‖ ^ 2 +
      2 * ⟪mul (conj w.fst) w.snd, mul (conj v.fst) v.snd⟫ := by
  have h1 := inner_fst_add_inner_snd hw
  have h2 : lineOp w v = (1 / 2 : ℝ) • (v + (⟪w.fst, w.fst⟫ - ⟪w.snd, w.snd⟫) • mirror v +
    (2 : ℝ) • cliff (mul (conj w.fst) w.snd) v) := rfl
  rw [real_inner_comm, h2, real_inner_smul_right, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, inner_self_mirror, inner_self_cliff,
    inner_tangent]
  simp only [real_inner_self_eq_norm_sq] at h1 ⊢
  linear_combination (-(1 / 2 : ℝ) * (‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2)) * h1

set_option maxHeartbeats 1000000 in
/-- The unit ball of `𝕆²` as a model of the Cayley hyperbolic plane. -/
noncomputable def cayleyModel : Model Tangent Octonion Octonion where
  toComp := octComp
  φ := WithLp.prodContinuousLinearEquiv 2 ℝ Octonion Octonion
  inner_φ := inner_tangent
  lines := cayleyLines
  inner_proj ξ r := inner_lineOp_self (norm_eq_of_mem_sphere ξ) r

/-- The lines have dimension 8. -/
theorem trace_cayleyLines (ξ : Bary.Boundary Tangent) :
    LinearMap.trace ℝ Tangent (cayleyModel.lines.proj ξ : Tangent →ₗ[ℝ] Tangent) = (8 : ℕ) := by
  have hξ : ‖(ξ : Tangent)‖ = 1 := norm_eq_of_mem_sphere ξ
  have h : LinearMap.IsProj (cayleyLine (ξ : Tangent)) (lineOp (ξ : Tangent)) :=
    ⟨lineOp_mem hξ, fun _ hv => lineOp_of_mem hξ hv⟩
  have h1 := h.trace
  rw [finrank_cayleyLine] at h1
  exact h1

/-! ### The space -/

variable [MeasurableSpace Tangent] [BorelSpace Tangent]

/-- **The Cayley hyperbolic plane.** -/
noncomputable def cayleyPlane : Deform.Space Tangent (Bary.Boundary Tangent) :=
  cayleyModel.space (by rw [finrank_tangent]; norm_num) trace_cayleyLines

/-- The volume entropy of the Cayley hyperbolic plane. -/
theorem cayleyPlane_h : cayleyPlane.h = 22 := by
  change (Module.finrank ℝ Tangent : ℝ) + (8 : ℕ) - 2 = 22
  rw [finrank_tangent]
  norm_num

/-- The distance, in the way in which it is usually given: for points `y = (a, b)` and `z = (c, d)`
of the ball, `cosh² d(y, z)` is the quotient of
`1 - 2 ⟪y, z⟫ + ‖a‖² ‖c‖² + ‖b‖² ‖d‖² + 2 ⟪a* b, c* d⟫` and `(1 - ‖y‖²) (1 - ‖z‖²)`. -/
theorem cayleyPlane_dist (y z : Tangent) : Real.cosh (cayleyPlane.dist y z) ^ 2 *
    ((1 - ‖pt y‖ ^ 2) * (1 - ‖pt z‖ ^ 2)) = 1 - 2 * ⟪pt y, pt z⟫ +
      (‖(pt y).fst‖ ^ 2 * ‖(pt z).fst‖ ^ 2 + ‖(pt y).snd‖ ^ 2 * ‖(pt z).snd‖ ^ 2 +
        2 * ⟪mul (conj (pt y).fst) (pt y).snd, mul (conj (pt z).fst) (pt z).snd⟫) :=
  (Model.cosh_sq_dst (M := cayleyModel) y z).trans (cayleyModel.q_eq (pt y) (pt z))

end QuaternionicCayleyMERigidity.Lib.Taut.Plane
