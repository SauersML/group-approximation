/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Bary.Chart
public import QuaternionicCayleyMERigidity.Taut.Bary.Orth
public import QuaternionicCayleyMERigidity.Taut.Cayley.Average
public import QuaternionicCayleyMERigidity.Taut.Det.Jacobian
public import QuaternionicCayleyMERigidity.Taut.Det.Lines
public import QuaternionicCayleyMERigidity.Taut.Plane.Cayley

set_option autoImplicit false

/-!
# The barycentre on the Cayley hyperbolic plane

The general theorems on barycentres apply to the hyperbolic plane of a product that multiplies the
norms: the surface measure of the sphere is the measure seen from the centre (`Model.isVisual`), and
`Model.space` is this plane in the chart (`Model.isModel`). For the Cayley plane the projections to
the lines are given by a linear map on symmetric matrices that preserves the trace, the identity and
positivity (`isLinear_cayleyLines`). So the inequality of G. Besson, G. Courtois and S. Gallot for
the Jacobian of the natural map holds, and `cayleyBarycentre` has all the properties that the
deformation uses. For the Cayley plane this inequality is due to Y. Ruan, Math. Z. 306 (2024), Paper
No. 4, Corollary 4.9 (arXiv:2203.14418).
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut.Plane

namespace Model

variable {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {M : Model E W V} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {δ : ℕ}

/-- The surface measure of the sphere is the measure seen from the centre. -/
theorem isVisual (hN : 3 ≤ Module.finrank ℝ E) (hδ : ∀ ξ : Bary.Boundary E,
    LinearMap.trace ℝ E (M.lines.proj ξ : E →ₗ[ℝ] E) = δ) :
    M.lines.IsVisual (vis0 E) (Module.finrank ℝ E + δ - 2) := by
  have hN2 : 2 ≤ Module.finrank ℝ E := by omega
  haveI := isProbabilityMeasure_vis0 hN2
  refine Bary.Lines.isVisual_of_isometry (vis0_singleton hN2) (M.space hN hδ).h_pos
    (fun A e he => ?_) (fun y hy => ?_) (integral_inner_sq_vis0 hN2)
  · rw [vis0, Measure.map_smul]
    all_goals first
      | exact congrArg _ (Bary.toSphere_map A e he)
      | exact e.continuous.measurable.aemeasurable
      | fun_prop
  · have hy' := mem_ball_zero_iff.1 hy
    refine ⟨(motion (M := M) hy').symm, mot_inv_zero hy', ?_⟩
    have h1 := map_bd_visual (M := M) hN2 hδ rfl hy'
    have h2 : ((bd (M := M) hy').symm : Bary.Boundary E → Bary.Boundary E) ∘ bd (M := M) hy' = id :=
      funext fun ξ => (bd (M := M) hy').symm_apply_apply ξ
    have h3 := congrArg (Measure.map (bd (M := M) hy').symm) h1
    rw [Measure.map_map (bd (M := M) hy').symm.measurable (bd (M := M) hy').measurable, h2,
      Measure.map_id] at h3
    exact h3.symm

/-- The space in the chart is a model in the sense of `Bary.IsModel`. -/
theorem isModel (hN : 3 ≤ Module.finrank ℝ E) (hδ : ∀ ξ : Bary.Boundary E,
    LinearMap.trace ℝ E (M.lines.proj ξ : E →ₗ[ℝ] E) = δ) :
    Bary.IsModel M.lines (vis0 E) (Module.finrank ℝ E + δ - 2) (MeasurableEquiv.refl _)
      (fun y => motion (norm_pt_lt y)) (M.space hN hδ) where
  h_eq := rfl
  k_zero y := mot_self (norm_pt_lt y)
  L_eq y := coe_frEquiv y
  β_eq _ _ := rfl
  ν_eq _ := Measure.map_id

end Model

/-! ### The Cayley plane -/

section Linear

open Cayley Cayley.Octo Matrix

variable {κ ν : Type} [Fintype κ] [Fintype ν] [DecidableEq ν]
  (b : OrthonormalBasis κ ℝ Octonion) (B : OrthonormalBasis ν ℝ Tangent)

/-- The Cayley lines are lines over an algebra of dimension 8. -/
theorem isLinear_cayleyLines (hb : Fintype.card (Option κ) = 9) (hB : Fintype.card ν = 16) :
    cayleyLines.IsLinear ((8 : ℕ) : ℝ) B (cayleyMap (genMatrix b B)) where
  bistochastic := (isSymmSystem_genMatrix b B).bistochastic hb hB
  one_le := by norm_num
  add_two_le := by
    rw [hB]
    norm_num
  map_rankOne ξ := by
    have h1 : Det.coords B (ξ : Tangent) ⬝ᵥ Det.coords B (ξ : Tangent) = 1 := by
      rw [coords_dotProduct, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ξ, one_pow]
    have h2 : (cayleyLines.proj ξ : Tangent →ₗ[ℝ] Tangent) = lineOp ξ := rfl
    rw [Det.toMatrix_rankOne, cayleyMap_vecMulVec _ h1, lineProj_genMatrix, h2, smul_smul]
    norm_num

end Linear

variable [MeasurableSpace Cayley.Octo.Tangent] [BorelSpace Cayley.Octo.Tangent]

theorem isVisual_cayley : cayleyLines.IsVisual (vis0 Cayley.Octo.Tangent) 22 := by
  have h := Model.isVisual (M := cayleyModel)
    (by rw [Cayley.Octo.finrank_tangent]; norm_num) trace_cayleyLines
  have h22 : (Module.finrank ℝ Cayley.Octo.Tangent : ℝ) + (8 : ℕ) - 2 = 22 := by
    rw [Cayley.Octo.finrank_tangent]
    norm_num
  rw [h22] at h
  exact h

/-- **The barycentre on the Cayley hyperbolic plane**, with all that the deformation uses of it. -/
noncomputable def cayleyBarycentre : Deform.Barycentre cayleyPlane :=
  Bary.IsModel.barycentre (b := stdOrthonormalBasis ℝ Cayley.Octo.Tangent) Det.jacobianBound
    cayleyModel.homogeneous
    (Model.isVisual (by rw [Cayley.Octo.finrank_tangent]; norm_num) trace_cayleyLines)
    (Model.isModel (by rw [Cayley.Octo.finrank_tangent]; norm_num) trace_cayleyLines)
    (isLinear_cayleyLines (stdOrthonormalBasis ℝ Cayley.Octo.Octonion)
      (stdOrthonormalBasis ℝ Cayley.Octo.Tangent)
      (by rw [Fintype.card_option, Fintype.card_fin, Cayley.Octo.finrank_octonion])
      (by rw [Fintype.card_fin, Cayley.Octo.finrank_tangent]))
    (by rw [Fintype.card_fin])
    trace_cayleyLines

end QuaternionicCayleyMERigidity.Lib.Taut.Plane
