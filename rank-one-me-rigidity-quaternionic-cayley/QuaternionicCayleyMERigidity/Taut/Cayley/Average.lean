/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Cayley.Map
public import QuaternionicCayleyMERigidity.Taut.Cayley.Octonion
public import QuaternionicCayleyMERigidity.Taut.Det.Image
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false

/-!
# The averages of the projections to real lines and to Cayley lines

On the operators of `𝕆²` there is a linear map `T` that preserves positivity, the trace and the
identity, and that sends the projection to a real line `ℝ w` to one seventh of the difference of the
projections to the Cayley line of `w` and to `ℝ w`. It commutes with integrals, and so
`T H = (Ĥ - H) / 7`. The inequality for the determinants follows from the one for `T`.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut.Cayley.Octo

theorem finrank_octonion : Module.finrank ℝ Octonion = 8 := by
  rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod, Quaternion.finrank_eq_four]

theorem finrank_tangent : Module.finrank ℝ Tangent = 16 := by
  rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod, finrank_octonion]

section Coordinates

variable {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq ν]
  (b : OrthonormalBasis κ ℝ Octonion) (B : OrthonormalBasis ν ℝ Tangent)

/-- The matrix of an operator in an orthonormal basis. -/
noncomputable def mat : (Tangent →L[ℝ] Tangent) ≃ₗ[ℝ] Matrix ν ν ℝ :=
  LinearMap.toContinuousLinearMap.symm.trans (LinearMap.toMatrix B.toBasis B.toBasis)

theorem mat_apply (A : Tangent →L[ℝ] Tangent) :
    mat B A = LinearMap.toMatrix B.toBasis B.toBasis (A : Tangent →ₗ[ℝ] Tangent) := rfl

theorem det_mat (A : Tangent →L[ℝ] Tangent) : (mat B A).det = A.det :=
  LinearMap.det_toMatrix B.toBasis (A : Tangent →ₗ[ℝ] Tangent)

/-- The map `T` on operators. -/
noncomputable def opMap : (Tangent →L[ℝ] Tangent) →L[ℝ] Tangent →L[ℝ] Tangent :=
  LinearMap.toContinuousLinearMap
    ((mat B).symm.toLinearMap ∘ₗ cayleyMap (genMatrix b B) ∘ₗ (mat B).toLinearMap)

theorem mat_opMap (A : Tangent →L[ℝ] Tangent) :
    mat B (opMap b B A) = cayleyMap (genMatrix b B) (mat B A) :=
  (mat B).apply_symm_apply _

/-- The projection to the real line of a unit vector. -/
theorem starProjection_line {w : Tangent} (hw : ‖w‖ = 1) :
    (Submodule.span ℝ {w}).starProjection = InnerProductSpace.rankOne ℝ w w := by
  ext1 v
  rw [Submodule.starProjection_unit_singleton (𝕜 := ℝ) hw, InnerProductSpace.rankOne_apply]

/-- `T` sends the projection to the real line to a multiple of the projection to its complement in
the Cayley line. -/
theorem opMap_line {w : Tangent} (hw : ‖w‖ = 1) :
    opMap b B (Submodule.span ℝ {w}).starProjection =
      (1 / 7 : ℝ) • ((cayleyLine w).starProjection - (Submodule.span ℝ {w}).starProjection) := by
  have h1 : mat B (Submodule.span ℝ {w}).starProjection =
      vecMulVec (Det.coords B w) (Det.coords B w) := by
    rw [starProjection_line hw, mat_apply]
    exact Det.toMatrix_rankOne B w
  have h2 : mat B (cayleyLine w).starProjection =
      lineProj (genMatrix b B) (Det.coords B w) := by
    have h : ((cayleyLine w).starProjection : Tangent →ₗ[ℝ] Tangent) = lineOp w :=
      LinearMap.ext fun v => starProjection_cayleyLine hw v
    rw [lineProj_genMatrix, mat_apply, h]
  have h3 : Det.coords B w ⬝ᵥ Det.coords B w = 1 := by
    rw [coords_dotProduct, real_inner_self_eq_norm_sq, hw, one_pow]
  refine (mat B).injective ?_
  rw [mat_opMap, map_smul, map_sub, h1, h2]
  exact cayleyMap_vecMulVec (genMatrix b B) h3

omit [DecidableEq ν] in
theorem exists_coords (x : ν → ℝ) : ∃ v, Det.coords B v = x := by
  refine ⟨B.repr.symm (WithLp.toLp 2 x), funext fun i => ?_⟩
  exact (B.repr_apply_apply _ i).symm.trans
    (congrArg (fun y : EuclideanSpace ℝ ν => y i) (B.repr.apply_symm_apply (WithLp.toLp 2 x)))

/-- The matrix of a symmetric operator `A` with `⟪v, A v⟫ ≥ 0`. -/
theorem posSemidef_mat {A : Tangent →L[ℝ] Tangent} (h1 : ∀ v w, ⟪v, A w⟫ = ⟪w, A v⟫)
    (h2 : ∀ v, 0 ≤ ⟪v, A v⟫) : (mat B A).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (IsHermitian.ext fun i j => ?_) fun x => ?_
  · rw [star_trivial, mat_apply, Det.toMatrix_entry, Det.toMatrix_entry]
    exact h1 _ _
  · obtain ⟨v, rfl⟩ := exists_coords B x
    rw [star_trivial, mat_apply, Det.toMatrix_mulVec_coords, coords_dotProduct]
    exact h2 v

end Coordinates

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The projections to the lines `ℝ w` are integrable. -/
theorem integrable_span {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {w : Ω → E}
    (hw : AEStronglyMeasurable w μ) (h1 : ∀ᵐ θ ∂μ, ‖w θ‖ = 1) :
    Integrable (fun θ => (Submodule.span ℝ {w θ}).starProjection) μ := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun θ =>
    Submodule.starProjection_norm_le ..)
  have hc : Continuous fun v : E => ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E (innerSL ℝ v) v :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).continuous.comp
      (innerSL (E := E) ℝ).continuous).clm_apply continuous_id
  refine (hc.comp_aestronglyMeasurable hw).congr ?_
  filter_upwards [h1] with θ hθ
  refine ContinuousLinearMap.ext fun v => ?_
  rw [Submodule.starProjection_unit_singleton (𝕜 := ℝ) hθ]
  rfl

omit [IsProbabilityMeasure μ] in
/-- If a continuous linear map `T` sends `f` to `(g - f) / 7`, then it sends the integral of `f` to
one seventh of the difference of the integrals. -/
theorem integral_image {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (T : V →L[ℝ] V) {f g : Ω → V} (hf : Integrable f μ)
    (hT : ∀ᵐ θ ∂μ, T (f θ) = (1 / 7 : ℝ) • (g θ - f θ)) :
    Integrable g μ ∧ T (∫ θ, f θ ∂μ) = (1 / 7 : ℝ) • (∫ θ, g θ ∂μ - ∫ θ, f θ ∂μ) := by
  have h1 : Integrable (fun θ => T (f θ)) μ := T.integrable_comp hf
  have h2 : Integrable (fun θ => (7 : ℝ) • T (f θ) + f θ) μ := (h1.smul (7 : ℝ)).add hf
  have h3 : (fun θ => T (f θ)) =ᵐ[μ] fun θ => (1 / 7 : ℝ) • (g θ - f θ) := hT
  have hg : Integrable g μ := by
    refine h2.congr (hT.mono fun θ hθ => ?_)
    change (7 : ℝ) • T (f θ) + f θ = g θ
    rw [hθ, smul_smul]
    norm_num
  refine ⟨hg, ?_⟩
  rw [← T.integral_comp_comm hf, integral_congr_ae h3, integral_smul, integral_sub hg hf]

variable {w : Ω → Tangent}

theorem integrable_line (hw : AEStronglyMeasurable w μ) (h1 : ∀ᵐ θ ∂μ, ‖w θ‖ = 1) :
    Integrable (fun θ => (Submodule.span ℝ {w θ}).starProjection) μ :=
  integrable_span hw h1

theorem inner_lineAverage (hw : AEStronglyMeasurable w μ) (h1 : ∀ᵐ θ ∂μ, ‖w θ‖ = 1)
    (x y : Tangent) : ⟪x, lineAverage μ w y⟫ = ∫ θ, ⟪w θ, x⟫ * ⟪w θ, y⟫ ∂μ := by
  have h := ((innerSL ℝ x).comp
    (ContinuousLinearMap.apply ℝ Tangent y)).integral_comp_comm (integrable_line hw h1)
  refine Eq.trans h.symm (integral_congr_ae ?_)
  filter_upwards [h1] with θ hθ
  change ⟪x, (Submodule.span ℝ {w θ}).starProjection y⟫ = _
  rw [Submodule.starProjection_unit_singleton (𝕜 := ℝ) hθ, real_inner_smul_right,
    real_inner_comm (w θ) x, mul_comm]

/-- The projections to the Cayley lines are integrable. -/
theorem integrable_cayley (hw : AEStronglyMeasurable w μ) (h1 : ∀ᵐ θ ∂μ, ‖w θ‖ = 1) :
    Integrable (fun θ => (cayleyLine (w θ)).starProjection) μ :=
  (integral_image (opMap (stdOrthonormalBasis ℝ Octonion) (stdOrthonormalBasis ℝ Tangent))
    (integrable_line hw h1) (h1.mono fun _ hθ => opMap_line _ _ hθ)).1

/-- `T H = (Ĥ - H) / 7`. -/
theorem opMap_lineAverage {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq ν]
    (b : OrthonormalBasis κ ℝ Octonion) (B : OrthonormalBasis ν ℝ Tangent)
    (hw : AEStronglyMeasurable w μ) (h1 : ∀ᵐ θ ∂μ, ‖w θ‖ = 1) :
    opMap b B (lineAverage μ w) = (1 / 7 : ℝ) • (cayleyAverage μ w - lineAverage μ w) :=
  (integral_image (opMap b B) (integrable_line hw h1) (h1.mono fun _ hθ => opMap_line b B hθ)).2

/-- **The inequality `det H ≤ det ((Ĥ - H) / 7)` for the averages `H` and `Ĥ` of the projections to
real lines and to their Cayley lines.** -/
theorem cayleyLines : CayleyLines.{u} := by
  intro Ω _ μ _ w hw h1
  let b := stdOrthonormalBasis ℝ Octonion
  let B := stdOrthonormalBasis ℝ Tangent
  have hb : Fintype.card (Option (Fin (Module.finrank ℝ Octonion))) = 9 := by
    rw [Fintype.card_option, Fintype.card_fin, finrank_octonion]
  have hB : Fintype.card (Fin (Module.finrank ℝ Tangent)) = 16 := by
    rw [Fintype.card_fin, finrank_tangent]
  have hpos : (mat B (lineAverage μ w)).PosSemidef := by
    refine posSemidef_mat B (fun v v' => ?_) fun v => ?_
    · rw [inner_lineAverage hw h1, inner_lineAverage hw h1]
      simp only [mul_comm]
    · rw [inner_lineAverage hw h1]
      exact integral_nonneg fun θ => mul_self_nonneg _
  have h := Det.detOfImage _ (cayleyMap (genMatrix b B)) (mat B (lineAverage μ w))
    ((isSymmSystem_genMatrix b B).bistochastic hb hB) hpos
  rwa [← mat_opMap, det_mat, det_mat, opMap_lineAverage b B hw h1] at h

end QuaternionicCayleyMERigidity.Lib.Taut.Cayley.Octo
