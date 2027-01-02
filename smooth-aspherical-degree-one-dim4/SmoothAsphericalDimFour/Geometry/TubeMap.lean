/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The tube of a compact piece of an affine subspace

Let `σ x` be a smooth family of right inverses of `A`.  The map `(e, z) ↦ e + σ e z`, for `A e = a`, is a
diffeomorphism near every compact piece `K` of `{A = a}` (`exists_tube`).  It is written as a map of `E`,
with `z = A y - a` and `e = y - σ 0 z`.
-/

@[expose] public section

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The projection to `{A = a}` along the fixed right inverse `σ 0`. -/
def base (A : E →L[ℝ] F) (σ : E → F →L[ℝ] E) (a : F) (y : E) : E := y - σ 0 (A y - a)

/-- The tube. -/
def tubeMap (A : E →L[ℝ] F) (σ : E → F →L[ℝ] E) (a : F) (y : E) : E :=
  base A σ a y + σ (base A σ a y) (A y - a)

variable {A : E →L[ℝ] F} {σ : E → F →L[ℝ] E} {a : F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem rightInv (hA : ∀ x, A.comp (σ x) = ContinuousLinearMap.id ℝ F) (x : E) (z : F) :
    A (σ x z) = z := DFunLike.congr_fun (hA x) z

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem A_base (hA : ∀ x, A.comp (σ x) = ContinuousLinearMap.id ℝ F) (y : E) :
    A (base A σ a y) = a := by
  rw [base, map_sub, rightInv hA, sub_sub_cancel]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The tube keeps the values of `A`. -/
theorem A_tubeMap (hA : ∀ x, A.comp (σ x) = ContinuousLinearMap.id ℝ F) (y : E) :
    A (tubeMap A σ a y) = A y := by
  rw [tubeMap, map_add, A_base hA, rightInv hA, add_sub_cancel]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem base_of_eq {y : E} (hy : A y = a) : base A σ a y = y := by
  rw [base, hy, sub_self, map_zero, sub_zero]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem tubeMap_of_eq {y : E} (hy : A y = a) : tubeMap A σ a y = y := by
  rw [tubeMap, base_of_eq hy, hy, sub_self, map_zero, add_zero]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem contDiff_base : ContDiff ℝ ∞ (base A σ a) :=
  contDiff_id.sub ((σ 0).contDiff.comp (A.contDiff.sub contDiff_const))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem contDiff_tubeMap (hσ : ContDiff ℝ ∞ σ) : ContDiff ℝ ∞ (tubeMap A σ a) :=
  contDiff_base.add ((hσ.comp contDiff_base).clm_apply (A.contDiff.sub contDiff_const))

/-- The derivative of the tube on `{A = a}` is invertible. -/
theorem exists_equiv_fderiv (hσ : ContDiff ℝ ∞ σ)
    (hA : ∀ x, A.comp (σ x) = ContinuousLinearMap.id ℝ F) {y : E} (hy : A y = a) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = fderiv ℝ (tubeMap A σ a) y := by
  set N : E →L[ℝ] E := (σ y - σ 0).comp A with hN
  have hAN : ∀ v, A (N v) = 0 := fun v => by
    change A (σ y (A v) - σ 0 (A v)) = 0
    rw [map_sub, rightInv hA, rightInv hA, sub_self]
  have hNN : ∀ v, N (N v) = 0 := fun v => by
    change (σ y - σ 0) (A (N v)) = 0
    rw [hAN, map_zero]
  set e : E ≃ₗ[ℝ] E := LinearEquiv.ofLinear (LinearMap.id + (N : E →ₗ[ℝ] E))
    (LinearMap.id - (N : E →ₗ[ℝ] E))
    (LinearMap.ext fun v => by
      change (v - N v) + N (v - N v) = v
      rw [map_sub, hNN, sub_zero, sub_add_cancel])
    (LinearMap.ext fun v => by
      change (v + N v) - N (v + N v) = v
      rw [map_add, hNN, add_zero, add_sub_cancel_right]) with he
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  have hb : HasFDerivAt (base A σ a) (ContinuousLinearMap.id ℝ E - (σ 0).comp A) y :=
    (hasFDerivAt_id y).sub ((σ 0).hasFDerivAt.comp y (A.hasFDerivAt.sub_const a))
  have hsb : DifferentiableAt ℝ (fun x => σ (base A σ a x)) y :=
    ((hσ.comp contDiff_base).differentiable (by simp)) y
  have h2 := hsb.hasFDerivAt.clm_apply (A.hasFDerivAt.sub_const a : HasFDerivAt (fun x => A x - a) A y)
  have h := hb.add h2
  have hz : A y - a = 0 := by rw [hy, sub_self]
  rw [hz, map_zero, add_zero, base_of_eq hy] at h
  have h' : HasFDerivAt (tubeMap A σ a) _ y := h
  rw [h'.fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  change v + (σ y (A v) - σ 0 (A v)) = (v - σ 0 (A v)) + σ y (A v)
  abel

/-- **The tube of a compact piece of `{A = a}`.** -/
theorem exists_tube (hσ : ContDiff ℝ ∞ σ) (hA : ∀ x, A.comp (σ x) = ContinuousLinearMap.id ℝ F)
    {K : Set E} (hK : IsCompact K) (hKa : ∀ y ∈ K, A y = a) :
    ∃ Φ : OpenPartialHomeomorph E E, (∀ y, Φ y = tubeMap A σ a y) ∧ K ⊆ Φ.source ∧
      K ⊆ Φ.target ∧ ContDiffOn ℝ ∞ Φ.symm Φ.target := by
  have hf := contDiff_tubeMap (A := A) (a := a) hσ
  have hfd : Continuous (fderiv ℝ (tubeMap A σ a)) := hf.continuous_fderiv (by simp)
  set V : Set E := fderiv ℝ (tubeMap A σ a) ⁻¹'
    range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E) with hV
  have hVo : IsOpen V := ContinuousLinearEquiv.isOpen.preimage hfd
  have hKV : K ⊆ V := fun y hy => exists_equiv_fderiv hσ hA (hKa y hy)
  have strict : ∀ y ∈ V, ∃ e : E ≃L[ℝ] E, HasStrictFDerivAt (tubeMap A σ a) (e : E →L[ℝ] E) y := by
    rintro y ⟨e, he⟩
    refine ⟨e, ?_⟩
    rw [he]
    exact hf.contDiffAt.hasStrictFDerivAt (hf.differentiable (by simp) y).hasFDerivAt
      (by simp)
  have linj : ∀ y ∈ K, ∃ u ∈ 𝓝 y, InjOn (tubeMap A σ a) u := by
    intro y hy
    obtain ⟨e, he⟩ := strict y (hKV hy)
    refine ⟨(he.toOpenPartialHomeomorph _).source,
      (he.toOpenPartialHomeomorph _).open_source.mem_nhds he.mem_toOpenPartialHomeomorph_source, ?_⟩
    have := (he.toOpenPartialHomeomorph _).injOn
    rwa [he.toOpenPartialHomeomorph_coe] at this
  have inj : InjOn (tubeMap A σ a) K := fun y hy z hz h => by
    rwa [tubeMap_of_eq (hKa y hy), tubeMap_of_eq (hKa z hz)] at h
  obtain ⟨t, ht, htinj⟩ := inj.exists_mem_nhdsSet hK (fun y _ => hf.continuous.continuousAt) linj
  obtain ⟨W, hWo, hKW, hWt⟩ := mem_nhdsSet_iff_exists.1 ht
  set U : Set E := V ∩ W with hU
  have hUo : IsOpen U := hVo.inter hWo
  have hUinj : InjOn (tubeMap A σ a) U := htinj.mono fun y hy => hWt hy.2
  set P : PartialEquiv E E := hUinj.toPartialEquiv (tubeMap A σ a) U with hP
  have hopen : IsOpenMap (U.restrict (tubeMap A σ a)) := by
    refine isOpenMap_iff_nhds_le.2 fun y => ?_
    obtain ⟨e, he⟩ := strict y.1 y.2.1
    have h1 := he.map_nhds_eq_of_equiv
    rw [show U.restrict (tubeMap A σ a) = tubeMap A σ a ∘ Subtype.val from rfl, ← Filter.map_map,
      hUo.isOpenEmbedding_subtypeVal.map_nhds_eq, h1]
    rfl
  set Φ := OpenPartialHomeomorph.ofContinuousOpenRestrict P hf.continuous.continuousOn
    (by exact hopen) hUo with hΦ
  have hKU : K ⊆ U := fun y hy => ⟨hKV hy, hKW hy⟩
  refine ⟨Φ, fun y => rfl, hKU, fun y hy => ?_, fun z hz => ?_⟩
  · exact ⟨y, hKU hy, tubeMap_of_eq (hKa y hy)⟩
  · have hs : Φ.symm z ∈ U := Φ.map_target hz
    obtain ⟨e, he⟩ := strict _ hs.1
    exact (Φ.contDiffAt_symm hz (f₀' := e) he.hasFDerivAt hf.contDiffAt).contDiffWithinAt

end SmoothAsphericalDimFour.Geometry
