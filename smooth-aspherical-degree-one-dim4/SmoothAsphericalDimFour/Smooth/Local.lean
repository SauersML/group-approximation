/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Smooth.LevelSet

/-!
# Slice charts of sets that are locally regular zero sets

`exists_sliceChart_of_local`: a set in a vector space that is near a point the zero set of a smooth
function with surjective derivative has a slice chart there.  `exists_tangent`: every vector in the
kernel of the derivative is a velocity of the slice.
-/

@[expose] public section

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace SmoothAsphericalDimFour.Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {d : ℕ}

theorem exists_sliceChart_of_local {S U : Set E} (hU : IsOpen U) {z : E} (hz : z ∈ U) (f : E → F)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) (hS : ∀ x ∈ U, x ∈ S ↔ f x = 0)
    (hsurj : Function.Surjective (fderiv ℝ f z))
    (hd : d + Module.finrank ℝ F = Module.finrank ℝ E) :
    ∃ s : SliceChart E F S d, z ∈ s.e.source := by
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU z hz
  let χ : ContDiffBump z := ⟨R / 4, R / 2, by linarith, by linarith⟩
  set g : E → F := fun x => χ x • f x with hg
  have hgs : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ U
    · exact χ.contDiff.contDiffAt.smul (hf x hx)
    have h0 : g =ᶠ[𝓝 x] fun _ => 0 := by
      have hfar : x ∉ closedBall z (R / 2) := fun h =>
        hx (hRU (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 h) (by linarith))))
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hfar] with y hy
      have : χ y = 0 := χ.zero_of_le_dist (le_of_lt (not_le.1 fun h => hy (mem_closedBall.2 h)))
      simp [hg, this]
    exact contDiffAt_const.congr_of_eventuallyEq h0
  set V : Set E := ball z (R / 4) with hV
  have hVU : V ⊆ U := fun x hx => hRU (ball_subset_ball (by linarith) hx)
  have hgf : ∀ x ∈ V, g x = f x := fun x hx => by
    have : χ x = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hx)
    simp [hg, this]
  have hzV : z ∈ V := mem_ball_self (by linarith)
  have hd' : fderiv ℝ g z = fderiv ℝ f z :=
    Filter.EventuallyEq.fderiv_eq (by
      filter_upwards [isOpen_ball.mem_nhds hzV] with x hx
      exact hgf x hx)
  have hsur : Function.Surjective (fderiv ℝ (g ∘ (chartAt E z).symm) (chartAt E z z)) := by
    rw [chartAt_self_eq]
    change Function.Surjective (fderiv ℝ g z)
    rw [hd']
    exact hsurj
  obtain ⟨s, hs⟩ := exists_sliceChart (E := E) (X := E) (f := g) hgs.contMDiff hd z hsur
  have hsrc : (s.e.restrOpen V isOpen_ball).source = s.e.source ∩ V :=
    s.e.restrOpen_source V isOpen_ball
  refine ⟨⟨s.e.restrOpen V isOpen_ball, s.smooth.mono (by rw [hsrc]; exact inter_subset_left),
    s.smooth_symm.mono fun y hy => hy.1, fun x hx => ?_⟩, by rw [hsrc]; exact ⟨hs, hzV⟩⟩
  rw [hsrc] at hx
  change x ∈ S ↔ (s.e x).2 = 0
  rw [← s.mem_iff x hx.1, hS x (hVU hx.2), mem_preimage, mem_singleton_iff, hgf x hx.2]

/-- Every vector in the kernel of the derivative is a velocity of the slice. -/
theorem exists_tangent {S U : Set E} (hU : IsOpen U) (f : E → F)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) (hS : ∀ x ∈ U, x ∈ S ↔ f x = 0)
    (s : SliceChart E F S d) {x : E} (hx : x ∈ s.e.source) (hxS : x ∈ S) (hxU : x ∈ U)
    (hsurj : Function.Surjective (fderiv ℝ f x))
    (hd : d + Module.finrank ℝ F = Module.finrank ℝ E) {u : E} (hu : fderiv ℝ f x u = 0) :
    ∃ v : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fun y => s.e.symm (y, (0 : F))) (s.e x).1 v = u := by
  set y₀ := (s.e x).1 with hy₀
  set ψ : EuclideanSpace ℝ (Fin d) → E := fun y => s.e.symm (y, (0 : F)) with hψ
  have h0 : (y₀, (0 : F)) = s.e x := s.mk_fst_eq hx hxS
  have htgt : (y₀, (0 : F)) ∈ s.e.target := h0 ▸ s.e.map_source hx
  have hψ0 : ψ y₀ = x := by
    rw [hψ]
    change s.e.symm (y₀, 0) = x
    rw [h0, s.e.left_inv hx]
  have hopen : ∀ᶠ y in 𝓝 y₀, (y, (0 : F)) ∈ s.e.target :=
    (s.e.open_target.preimage (continuous_id.prodMk continuous_const)).mem_nhds htgt
  have hψs : ContDiffAt ℝ ∞ ψ y₀ := by
    have h1 : ContDiffOn ℝ ∞ s.e.symm s.e.target := contMDiffOn_iff_contDiffOn.1 s.smooth_symm
    exact (h1.contDiffAt (s.e.open_target.mem_nhds htgt)).comp y₀
      (contDiffAt_id.prodMk contDiffAt_const)
  have hψd : HasFDerivAt ψ (fderiv ℝ ψ y₀) y₀ := (hψs.differentiableAt (by simp)).hasFDerivAt
  have hes : ContDiffAt ℝ ∞ s.e x := by
    have h1 : ContDiffOn ℝ ∞ s.e s.e.source := contMDiffOn_iff_contDiffOn.1 s.smooth
    exact h1.contDiffAt (s.e.open_source.mem_nhds hx)
  have hinj : Function.Injective (fderiv ℝ ψ y₀) := by
    have hed : HasFDerivAt s.e (fderiv ℝ s.e x) (ψ y₀) := by
      rw [hψ0]
      exact (hes.differentiableAt (by simp)).hasFDerivAt
    have h1 := hed.comp y₀ hψd
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => (y, (0 : F)))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) F) y₀ :=
      hasFDerivAt_prodMk_left y₀ (0 : F)
    have h3 : (fun y : EuclideanSpace ℝ (Fin d) => (y, (0 : F))) =ᶠ[𝓝 y₀] (s.e ∘ ψ) := by
      filter_upwards [hopen] with y hy
      exact (s.e.right_inv hy).symm
    have h4 := (h1.congr_of_eventuallyEq h3).unique h2
    intro a b hab
    have ha := DFunLike.congr_fun h4 a
    have hb := DFunLike.congr_fun h4 b
    rw [ContinuousLinearMap.comp_apply] at ha hb
    rw [hab] at ha
    exact congrArg Prod.fst (ha.symm.trans hb)
  have hker : ∀ v, fderiv ℝ f x (fderiv ℝ ψ y₀ v) = 0 := by
    have hfd : HasFDerivAt f (fderiv ℝ f x) (ψ y₀) := by
      rw [hψ0]
      exact ((hf x hxU).differentiableAt (by simp)).hasFDerivAt
    have h1 := hfd.comp y₀ hψd
    have h3 : (fun _ : EuclideanSpace ℝ (Fin d) => (0 : F)) =ᶠ[𝓝 y₀] (f ∘ ψ) := by
      have h4 : ∀ᶠ y in 𝓝 y₀, ψ y ∈ U :=
        hψs.continuousAt.eventually (hU.mem_nhds (hψ0.symm ▸ hxU))
      filter_upwards [hopen, h4] with y hy hyU
      exact ((hS _ hyU).1 (s.symm_mem hy)).symm
    have h5 := (h1.congr_of_eventuallyEq h3).unique (hasFDerivAt_const (0 : F) y₀)
    intro v
    exact DFunLike.congr_fun h5 v
  set A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E := (fderiv ℝ ψ y₀).toLinearMap with hA
  set B : E →ₗ[ℝ] F := (fderiv ℝ f x).toLinearMap with hB
  have hle : LinearMap.range A ≤ LinearMap.ker B := by
    rintro _ ⟨v, rfl⟩
    exact hker v
  have hdimA : Module.finrank ℝ (LinearMap.range A) = d := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
  have hdimB : Module.finrank ℝ (LinearMap.ker B) = d := by
    have h1 := LinearMap.finrank_range_add_finrank_ker B
    have h2 : LinearMap.range B = ⊤ := LinearMap.range_eq_top.2 hsurj
    rw [h2, finrank_top] at h1
    omega
  have heq := Submodule.eq_of_le_of_finrank_eq hle (hdimA.trans hdimB.symm)
  have hu' : u ∈ LinearMap.ker B := hu
  rw [← heq] at hu'
  obtain ⟨v, hv⟩ := hu'
  exact ⟨v, hv⟩

end SmoothAsphericalDimFour.Smooth
