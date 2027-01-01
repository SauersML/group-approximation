/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Bary.Unique
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option autoImplicit false

/-!
# Motions that fix the centre

On the boundary such a motion is a linear isometry (`Motion.exists_isometry`). Therefore a measure
on the sphere that is invariant under linear isometries, and that is carried to the measure seen
from `y` by one motion with `0 ↦ y`, has this property for all motions (`isVisual_of_isometry`).
The surface measure of the sphere is invariant under linear isometries (`toSphere_map`).
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Bary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A linear map that keeps the unit sphere is an isometry. -/
theorem exists_isometry_of_sphere (A : V →L[ℝ] V) (hA : ∀ v, ‖v‖ = 1 → ‖A v‖ = 1) :
    ∃ B : V ≃ₗᵢ[ℝ] V, ∀ v, B v = A v := by
  have h : ∀ v, ‖A v‖ = ‖v‖ := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · rw [map_zero]
    · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      have h1 := hA (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
      rw [map_smul, norm_smul, norm_inv, norm_norm] at h1
      field_simp at h1
      exact h1
  let B₀ : V →ₗᵢ[ℝ] V := ⟨(A : V →ₗ[ℝ] V), h⟩
  exact ⟨B₀.toLinearIsometryEquiv rfl, fun v => rfl⟩

namespace Lines

variable {L : Lines V}

/-- A motion that fixes the centre is a linear isometry on the boundary. -/
theorem Motion.exists_isometry (g : L.Motion) (hg : g.toFun 0 = 0) :
    ∃ A : V ≃ₗᵢ[ℝ] V, ∀ ξ : Boundary V, (g.bd ξ : V) = A ξ := by
  have hg' : g.invFun 0 = 0 := by
    have h := g.left_inv (zero_mem_ball (V := V))
    rwa [hg] at h
  have hd : HasFDerivAt g.toFun (fderiv ℝ g.toFun 0) 0 :=
    ((g.smooth.contDiffAt (ball_mem_nhds _ one_pos)).differentiableAt one_ne_zero).hasFDerivAt
  have hd' : HasFDerivAt g.invFun (fderiv ℝ g.invFun 0) 0 :=
    ((g.smooth_inv.contDiffAt (ball_mem_nhds _ one_pos)).differentiableAt
      one_ne_zero).hasFDerivAt
  set D := fderiv ℝ g.toFun 0
  set E := fderiv ℝ g.invFun 0
  -- the derivatives of the two maps are inverse to each other
  have hDE : ∀ w, D (E w) = w := fun w => by
    have hd0 : HasFDerivAt g.toFun D (g.invFun 0) := by rwa [hg']
    have h1 : HasFDerivAt (g.toFun ∘ g.invFun) (D ∘L E) 0 := hd0.comp 0 hd'
    have h2 : HasFDerivAt (g.toFun ∘ g.invFun) (ContinuousLinearMap.id ℝ V) 0 := by
      refine (hasFDerivAt_id (0 : V)).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : V) one_pos] with y hy
      exact g.right_inv hy
    exact congrArg (fun A : V →L[ℝ] V => A w) (h1.unique h2)
  -- the derivative of the Busemann functions
  have hinner : ∀ (ξ : Boundary V) (v : V), ⟪(g.bd ξ : V), D v⟫ = ⟪(ξ : V), v⟫ := by
    intro ξ v
    have h1 : HasFDerivAt (L.busemann (g.bd ξ)) (innerSL ℝ (L.grad (g.bd ξ) 0)) (g.toFun 0) := by
      rw [hg]
      exact L.hasFDerivAt_busemann (g.bd ξ) zero_mem_ball
    have h2 : HasFDerivAt (L.busemann (g.bd ξ) ∘ g.toFun)
        (innerSL ℝ (L.grad (g.bd ξ) 0) ∘L D) 0 := h1.comp 0 hd
    have h3 : HasFDerivAt (L.busemann (g.bd ξ) ∘ g.toFun) (innerSL ℝ (L.grad ξ 0)) 0 := by
      refine (L.hasFDerivAt_busemann ξ zero_mem_ball).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : V) one_pos] with y hy
      have h4 := busemann_bd g ξ hy
      rw [hg, busemann_zero, add_zero] at h4
      exact h4
    have h4 : ⟪L.grad (g.bd ξ) 0, D v⟫ = ⟪L.grad ξ 0, v⟫ :=
      congrArg (fun A : V →L[ℝ] ℝ => A v) (h2.unique h3)
    rw [grad_zero, grad_zero, inner_neg_left, inner_neg_left] at h4
    exact neg_injective h4
  have hadj : ∀ ξ : Boundary V, (g.bd ξ : V) = E.adjoint ξ := fun ξ => by
    refine ext_inner_right ℝ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ← hinner ξ (E w), hDE]
  obtain ⟨A, hA⟩ := exists_isometry_of_sphere E.adjoint fun v hv => by
    have h1 := hadj ⟨v, mem_sphere_zero_iff_norm.2 hv⟩
    have h2 : E.adjoint v = (g.bd ⟨v, mem_sphere_zero_iff_norm.2 hv⟩ : V) := h1.symm
    rw [h2, norm_bd]
  exact ⟨A, fun ξ => (hadj ξ).trans (hA ξ).symm⟩

variable [MeasurableSpace V] [BorelSpace V] {ν : Measure (Boundary V)} {h : ℝ}

/-- How to recognize the measure on the boundary seen from the centre. -/
theorem isVisual_of_isometry [IsProbabilityMeasure ν] (h0 : ∀ ξ, ν {ξ} = 0) (hh : 0 < h)
    (hinv : ∀ (A : V ≃ₗᵢ[ℝ] V) (e : Boundary V ≃ₜ Boundary V), (∀ ξ, (e ξ : V) = A ξ) →
      ν.map e = ν)
    (hmap : ∀ y ∈ ball (0 : V) 1, ∃ m : L.Motion, m.toFun 0 = y ∧ ν.map m.bd = L.visual ν h y)
    (hmom : ∀ v : V, ∫ ξ : Boundary V, ⟪(ξ : V), v⟫ ^ 2 ∂ν = ‖v‖ ^ 2 / Module.finrank ℝ V) :
    L.IsVisual ν h where
  prob := inferInstance
  noAtoms := h0
  pos := hh
  map_eq g := by
    obtain ⟨m, hm, hm'⟩ := hmap (g.toFun 0) (g.mapsTo zero_mem_ball)
    have h1 : (m.symm.comp g).toFun 0 = 0 := by
      have h2 : (m.symm.comp g).toFun 0 = m.invFun (g.toFun 0) := rfl
      rw [h2, ← hm]
      exact m.left_inv zero_mem_ball
    obtain ⟨A, hA⟩ := (m.symm.comp g).exists_isometry h1
    have h2 := hinv A (m.symm.comp g).bd hA
    have h3 : (g.bd : Boundary V → Boundary V) = m.bd ∘ (m.symm.comp g).bd := by
      funext ξ
      exact (m.bd.apply_symm_apply (g.bd ξ)).symm
    rw [h3, ← Measure.map_map m.bd.measurable (m.symm.comp g).bd.measurable, h2, hm']
  mean v := by
    let e : Boundary V ≃ₜ Boundary V :=
      { toFun := fun ξ => ⟨-(ξ : V), mem_sphere_zero_iff_norm.2 (by rw [norm_neg, norm_bd])⟩
        invFun := fun ξ => ⟨-(ξ : V), mem_sphere_zero_iff_norm.2 (by rw [norm_neg, norm_bd])⟩
        left_inv := fun ξ => Subtype.ext (neg_neg (ξ : V))
        right_inv := fun ξ => Subtype.ext (neg_neg (ξ : V))
        continuous_toFun := (continuous_subtype_val.neg).subtype_mk _
        continuous_invFun := (continuous_subtype_val.neg).subtype_mk _ }
    have h1 := hinv (LinearIsometryEquiv.neg ℝ) e fun ξ => rfl
    have h2 : ∫ ξ : Boundary V, ⟪(ξ : V), v⟫ ∂(ν.map e) = ∫ ξ : Boundary V, -⟪(ξ : V), v⟫ ∂ν := by
      refine (integral_map_equiv e.toMeasurableEquiv fun ξ : Boundary V => ⟪(ξ : V), v⟫).trans ?_
      exact integral_congr_ae (ae_of_all _ fun ξ => inner_neg_left (ξ : V) v)
    rw [h1, integral_neg] at h2
    linarith
  moment := hmom

end Lines

/-! ### The surface measure -/

section Isometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

open scoped Pointwise in
/-- The surface measure of the sphere is invariant under linear isometries. -/
theorem toSphere_map (A : E ≃ₗᵢ[ℝ] E) (e : Boundary E ≃ₜ Boundary E)
    (he : ∀ ξ, (e ξ : E) = A ξ) :
    (volume : Measure E).toSphere.map e = (volume : Measure E).toSphere := by
  ext s hs
  have h1 : Ioo (0 : ℝ) 1 • ((↑) '' (e ⁻¹' s) : Set E) =
      A ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s : Set E)) := by
    ext x
    simp only [mem_preimage, Set.mem_smul, mem_image]
    constructor
    · rintro ⟨r, hr, -, ⟨ξ, hξ, rfl⟩, rfl⟩
      exact ⟨r, hr, e ξ, ⟨e ξ, hξ, rfl⟩, by rw [he, map_smul]⟩
    · rintro ⟨r, hr, -, ⟨η, hη, rfl⟩, hx⟩
      refine ⟨r, hr, e.symm η, ⟨e.symm η, ?_, rfl⟩, A.injective ?_⟩
      · rw [e.apply_symm_apply]
        exact hη
      · rw [map_smul, ← he, e.apply_symm_apply, hx]
  rw [Measure.map_apply e.measurable hs, Measure.toSphere_apply' _ (e.measurable hs),
    Measure.toSphere_apply' _ hs, h1,
    A.measurePreserving.measure_preimage_emb A.toHomeomorph.measurableEmbedding]

end Isometry

end QuaternionicCayleyMERigidity.Lib.Taut.Bary
