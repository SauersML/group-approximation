/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Plane.Barycentre
public import QuaternionicCayleyMERigidity.Taut.Plane.Isometry
public import Mathlib.MeasureTheory.Function.Jacobian

set_option autoImplicit false

/-!
# A group of isometries acts as the deformation needs it

Let a group act on the plane by maps that keep the distances. If `y` and its image are moved to the
centre, such a map becomes a linear isometry (`exists_frame`). So its derivative, read in the
orthonormal frames, is this isometry (`norm_frameDeriv`), and the map keeps the volume. If it also
preserves the orientation, its Jacobian is 1. The measures on the boundary and the barycentres are
carried along because the map is a motion. `isometricAction` collects this, and
`cayley_isometricAction` is the case of the Cayley hyperbolic plane. The group is any group with
such an action; the isometry group of this plane is not built in this file, but in
`Frame/PlaneAllGroups`. It is the connected group `F₄(-20)` (this is not proved in Lean), so every
isometry of the Cayley plane preserves the orientation. The latter is proved directly in
`Frame/PlaneOrientation`, which imports this file; here the orientation is a hypothesis.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Plane

namespace Model

variable {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {M : Model E W V} [FiniteDimensional ℝ E]

/-! ### One isometry -/

/-- The derivative in the frames, without inverse maps. -/
theorem frameDeriv_fr (f : E → E) (y v : E) : Deform.frameDeriv M.frEquiv f y (M.fr y v) =
    M.fr (f y) (fderiv ℝ f y v) := by
  change M.frEquiv (f y) (fderiv ℝ f y ((M.frEquiv y).symm (M.fr y v))) = _
  rw [← frEquiv_apply y v, ContinuousLinearEquiv.symm_apply_apply, frEquiv_apply]

section One

variable {f : E → E} (hf : ∀ y z, M.dst (f y) (f z) = M.dst y z)

include hf

theorem contDiff_of_dst : ContDiff ℝ 1 f := by
  obtain ⟨m, hm⟩ := exists_motion_of_dst hf
  have h1 : f = fun z => ofPt (m.toFun (pt z)) := funext fun z => by rw [hm, ofPt_pt]
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  have hy : pt y ∈ ball (0 : E) 1 := mem_ball_zero_iff.2 (norm_pt_lt y)
  have h2 : ContDiffAt ℝ 1 m.toFun (pt y) := m.smooth.contDiffAt (isOpen_ball.mem_nhds hy)
  have h3 : ContDiffAt ℝ 1 (fun z : E => m.toFun (pt z)) y :=
    ContDiffAt.comp (g := m.toFun) (f := (pt : E → E)) y h2 contDiff_pt.contDiffAt
  rw [h1]
  exact ContDiffAt.comp (g := (ofPt : E → E)) (f := fun z : E => m.toFun (pt z)) y
    (contDiffAt_ofPt (mem_ball_zero_iff.1 (m.mapsTo hy))) h3

/-- Seen from `y` and from its image, the map is a linear isometry. -/
theorem exists_frame (y : E) : ∃ A : E ≃ₗᵢ[ℝ] E,
    ∀ z, M.mot (pt (f y)) (pt (f z)) = A (M.mot (pt y) (pt z)) := by
  have hy := norm_pt_lt y
  have hG := ((isIso_of_dst hf).comp (isIso_mot (norm_mot_zero (M := M) hy))).mot_comp
    (norm_pt_lt (f y))
  have h : ∀ w z, M.mot (M.mot (pt y) 0) w = pt z →
      M.mot (pt (f y)) (pt (f (ofPt (M.mot (M.mot (pt y) 0) w)))) =
        M.mot (pt (f y)) (pt (f z)) := fun w z hw => by rw [hw, ofPt_pt]
  obtain ⟨A, hA, -⟩ := hG.exists_linear
    ((h 0 y (mot_inv_zero hy)).trans (mot_self (norm_pt_lt (f y))))
  exact ⟨A, fun z => (h (M.mot (pt y) (pt z)) z (mot_inv_mot hy (norm_pt_lt z).le)).symm.trans
    (hA (M.mot (pt y) (pt z)) (norm_mot_pt_lt y z))⟩

/-- **The derivative of an isometry, in the frames, keeps the norm.** -/
theorem norm_frameDeriv (y v : E) : ‖Deform.frameDeriv M.frEquiv f y v‖ = ‖v‖ := by
  obtain ⟨A, hA⟩ := exists_frame hf y
  have h1 : HasFDerivAt (fun z => M.mot (pt (f y)) (pt (f z)))
      ((M.fr (f y)).comp (fderiv ℝ f y)) y :=
    HasFDerivAt.comp (g := fun z => M.mot (pt (f y)) (pt z)) (f := f) y (hasFDerivAt_fr (f y))
      ((contDiff_of_dst hf).differentiable one_ne_zero y).hasFDerivAt
  have h2 : HasFDerivAt (fun z => A (M.mot (pt y) (pt z)))
      ((A.toContinuousLinearEquiv : E →L[ℝ] E).comp (M.fr y)) y :=
    HasFDerivAt.comp (g := A) (f := fun z => M.mot (pt y) (pt z)) y
      (A.toContinuousLinearEquiv : E →L[ℝ] E).hasFDerivAt (hasFDerivAt_fr y)
  have h3 : (fun z => M.mot (pt (f y)) (pt (f z))) = fun z => A (M.mot (pt y) (pt z)) :=
    funext hA
  rw [h3] at h1
  have h4 : ∀ w, M.fr (f y) (fderiv ℝ f y w) = A (M.fr y w) := fun w =>
    congrArg (fun T : E →L[ℝ] E => T w) (h1.unique h2)
  obtain ⟨w, rfl⟩ := (M.frEquiv y).surjective v
  rw [frEquiv_apply, frameDeriv_fr, h4, A.norm_map]

theorem det_frameDeriv_sq (y : E) : (Deform.frameDeriv M.frEquiv f y).det ^ 2 = 1 := by
  have h := det_sq_of_norm (T := (Deform.frameDeriv M.frEquiv f y : E →ₗ[ℝ] E))
    (S := LinearMap.id) (fun _ _ => rfl) fun v => by
      change ‖Deform.frameDeriv M.frEquiv f y v‖ ^ 2 = ⟪v, v⟫
      rw [norm_frameDeriv hf, real_inner_self_eq_norm_sq]
  exact h.trans LinearMap.det_id

omit hf in
theorem det_frameDeriv_mul (f : E → E) (y : E) :
    (Deform.frameDeriv M.frEquiv f y).det * (M.fr y).det =
      (M.fr (f y)).det * (fderiv ℝ f y).det := by
  have h : (Deform.frameDeriv M.frEquiv f y).comp (M.fr y) = (M.fr (f y)).comp (fderiv ℝ f y) :=
    ContinuousLinearMap.ext fun v => frameDeriv_fr f y v
  exact (LinearMap.det_comp _ _).symm.trans
    ((congrArg ContinuousLinearMap.det h).trans (LinearMap.det_comp _ _))

/-- An isometry that preserves the orientation has the Jacobian 1. -/
theorem det_frameDeriv_eq_one {y : E} (hor : 0 < (fderiv ℝ f y).det) :
    (Deform.frameDeriv M.frEquiv f y).det = 1 := by
  have h1 := det_frameDeriv_mul (M := M) f y
  have h2 : 0 < (M.fr (f y)).det * (fderiv ℝ f y).det := mul_pos (det_fr_pos _) hor
  rw [← h1] at h2
  have h3 := (mul_pos_iff_of_pos_right (det_fr_pos y)).1 h2
  exact (pow_eq_one_iff_of_nonneg h3.le two_ne_zero).1 (det_frameDeriv_sq hf y)

theorem abs_det_fderiv_mul (y : E) : |(fderiv ℝ f y).det| * (M.fr (f y)).det = (M.fr y).det := by
  have h1 := congrArg abs (det_frameDeriv_mul (M := M) f y)
  have h2 : |(Deform.frameDeriv M.frEquiv f y).det| = 1 :=
    (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1
      ((sq_abs _).trans (det_frameDeriv_sq hf y))
  rw [abs_mul, abs_mul, h2, one_mul, abs_of_pos (det_fr_pos y), abs_of_pos (det_fr_pos (f y))]
    at h1
  rw [h1, mul_comm]

/-- An isometry keeps the volume. -/
theorem measurePreserving_of_dst [MeasurableSpace E] [BorelSpace E] (hb : Function.Bijective f) :
    MeasurePreserving f
      ((volume : Measure E).withDensity fun y => ENNReal.ofReal (M.frEquiv y : E →L[ℝ] E).det)
      ((volume : Measure E).withDensity fun y =>
        ENNReal.ofReal (M.frEquiv y : E →L[ℝ] E).det) := by
  simp only [coe_frEquiv]
  have hc := contDiff_of_dst hf
  have hm : Measurable f := hc.continuous.measurable
  refine ⟨hm, Measure.ext fun S hS => ?_⟩
  have h1 : f '' (f ⁻¹' S) = S := image_preimage_eq S hb.2
  have h2 := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure E) (hm hS)
    (fun y _ => ((hc.differentiable one_ne_zero y).hasFDerivAt).hasFDerivWithinAt) hb.1.injOn
    fun y => ENNReal.ofReal (M.fr y).det
  rw [h1] at h2
  rw [Measure.map_apply hm hS, withDensity_apply _ (hm hS), withDensity_apply _ hS, h2]
  refine lintegral_congr fun y => ?_
  change ENNReal.ofReal (M.fr y).det =
    ENNReal.ofReal |(fderiv ℝ f y).det| * ENNReal.ofReal (M.fr (f y)).det
  rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_det_fderiv_mul hf]

end One

/-! ### The group -/

variable [MeasurableSpace E] [BorelSpace E] {δ : ℕ} {Γ : Type*} [Group Γ] [MulAction Γ E]

/-- **A group that keeps the distances and the orientation acts as needed for the deformation.** -/
theorem isometricAction (hN : 3 ≤ Module.finrank ℝ E) (hδ : ∀ ξ : Bary.Boundary E,
    LinearMap.trace ℝ E (M.lines.proj ξ : E →ₗ[ℝ] E) = δ)
    (𝓑 : Deform.Barycentre (M.space hN hδ))
    (h𝓑 : 𝓑.bar = Bary.IsModel.cbar M.lines (MeasurableEquiv.refl _))
    (hΓ : ∀ (g : Γ) (y z : E), M.dst (g • y) (g • z) = M.dst y z)
    (hor : ∀ (g : Γ) (y : E), 0 < (fderiv ℝ (fun y : E => g • y) y).det) :
    letI := boundaryAction hΓ
    Deform.IsometricAction (M.space hN hδ) 𝓑 Γ := by
  letI := boundaryAction hΓ
  exact
    { differentiable := fun g => (contDiff_of_dst (hΓ g)).differentiable one_ne_zero
      det_eq_one := fun g y => det_frameDeriv_eq_one (hΓ g) (hor g y)
      measurable_boundary := fun g => (grpMotion hΓ g).bd.measurable
      ν_smul := fun g y => by
        have hv := isVisual (M := M) hN hδ
        have hy := norm_pt_lt y
        have e1 := hv.map_eq (motion (M := M) hy).symm
        have e2 := hv.map_eq ((grpMotion hΓ g).comp (motion (M := M) hy).symm)
        have k1 : (motion (M := M) hy).symm.toFun 0 = pt y := mot_inv_zero hy
        have k2 : ((grpMotion hΓ g).comp (motion (M := M) hy).symm).toFun 0 = pt (g • y) :=
          (congrArg (grpMotion hΓ g).toFun k1).trans (grpMotion_pt hΓ g y)
        have k3 : (((grpMotion hΓ g).comp (motion (M := M) hy).symm).bd :
            Bary.Boundary E → Bary.Boundary E) =
            (grpMotion hΓ g).bd ∘ (motion (M := M) hy).symm.bd := rfl
        rw [k1] at e1
        rw [k2, k3, ← Measure.map_map (grpMotion hΓ g).bd.measurable
          (motion (M := M) hy).symm.bd.measurable, e1] at e2
        exact e2.symm
      measurePreserving := fun g => measurePreserving_of_dst (hΓ g) (MulAction.bijective g)
      bar_smul := fun g μ _ _ => by
        rw [h𝓑]
        exact (Bary.IsModel.cbar_map (homogeneous M) (MeasurableEquiv.refl _)
          (grpMotion hΓ g).bd.measurable (grpMotion hΓ g) (fun _ => rfl)
          (Bary.IsModel.smallAtoms_map _ μ)).trans
            ((congrArg ofPt (grpMotion_pt hΓ g
              (Bary.IsModel.cbar M.lines (MeasurableEquiv.refl _) μ))).trans (ofPt_pt _)) }

end Model

/-! ### The Cayley plane -/

variable [MeasurableSpace Cayley.Octo.Tangent] [BorelSpace Cayley.Octo.Tangent]
  {Γ : Type*} [Group Γ] [MulAction Γ Cayley.Octo.Tangent]

/-- **A group that acts on the Cayley hyperbolic plane by isometries that preserve the orientation
acts as needed for the deformation.** -/
theorem cayley_isometricAction
    (hΓ : ∀ (g : Γ) (y z : Cayley.Octo.Tangent),
      cayleyPlane.dist (g • y) (g • z) = cayleyPlane.dist y z)
    (hor : ∀ (g : Γ) (y : Cayley.Octo.Tangent),
      0 < (fderiv ℝ (fun y : Cayley.Octo.Tangent => g • y) y).det) :
    letI := Model.boundaryAction (M := cayleyModel) hΓ
    Deform.IsometricAction cayleyPlane cayleyBarycentre Γ :=
  Model.isometricAction (M := cayleyModel) (by rw [Cayley.Octo.finrank_tangent]; norm_num)
    trace_cayleyLines cayleyBarycentre rfl hΓ hor

end QuaternionicCayleyMERigidity.Lib.Taut.Plane
