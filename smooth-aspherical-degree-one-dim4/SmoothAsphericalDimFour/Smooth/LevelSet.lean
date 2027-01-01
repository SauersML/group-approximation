/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Smooth.Submanifold

/-!
# Regular zero sets

Let `X` be a manifold without boundary, modelled on `E`, and `f : X → F` smooth, with `E` and `F` of
finite dimension and `d + dim F = dim E`.  If the derivative of `f` is onto at every zero of `f`, then
the zero set of `f` has a slice chart at every point (`exists_sliceChart`), so it is a smooth
`d`-manifold (`Submanifold.lean`).
-/

@[expose] public section

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace SmoothAsphericalDimFour.Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {d : ℕ}

theorem exists_sliceChart {f : X → F} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (hd : d + Module.finrank ℝ F = Module.finrank ℝ E) (z : X)
    (hz : Function.Surjective (fderiv ℝ (f ∘ (chartAt E z).symm) (chartAt E z z))) :
    ∃ s : SliceChart E F (f ⁻¹' {0}) d, z ∈ s.e.source := by
  haveI := FiniteDimensional.complete ℝ E
  set φ := chartAt E z with hφ
  set a := φ z with ha
  set g := f ∘ φ.symm with hg
  have haT : a ∈ φ.target := φ.map_source (mem_chart_source E z)
  have hgs : ContDiffOn ℝ ∞ g φ.target := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm φ.target := contMDiffOn_chart_symm
    exact contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn h1)
  set L : E →L[ℝ] F := fderiv ℝ g a with hL
  let K : Submodule ℝ E := LinearMap.ker (L : E →ₗ[ℝ] F)
  have hK : Module.finrank ℝ K = d := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (L : E →ₗ[ℝ] F)
    have h2 : LinearMap.range (L : E →ₗ[ℝ] F) = ⊤ := LinearMap.range_eq_top.2 hz
    rw [h2, finrank_top] at h1
    change _ + Module.finrank ℝ K = _ at h1
    omega
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective K.subtype K.ker_subtype
  have hKd : Module.finrank ℝ K = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [hK, finrank_euclideanSpace_fin]
  let q : K ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := LinearEquiv.ofFinrankEq _ _ hKd
  let Q : E →L[ℝ] EuclideanSpace ℝ (Fin d) := LinearMap.toContinuousLinearMap (q.toLinearMap ∘ₗ P)
  set Ψ : E → EuclideanSpace ℝ (Fin d) × F := fun x => (Q (x - a), g x) with hΨ
  have hΨs : ContDiffOn ℝ ∞ Ψ φ.target :=
    (Q.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn.prodMk hgs
  have hinj : Function.Injective (Q.prod L) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : Q v = 0 := congrArg Prod.fst hv
    have h2 : L v = 0 := congrArg Prod.snd hv
    have h3 : P v = (⟨v, h2⟩ : K) := LinearMap.congr_fun hP ⟨v, h2⟩
    have h4 : q (P v) = 0 := h1
    rw [h3] at h4
    have h5 : (⟨v, h2⟩ : K) = 0 := q.map_eq_zero_iff.1 h4
    exact congrArg Subtype.val h5
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin d) × F) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, hd]
  let f' : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) × F :=
    (LinearEquiv.ofBijective (Q.prod L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin d) × F)
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1
        hinj⟩).toContinuousLinearEquiv
  have hf' : (f' : E →L[ℝ] EuclideanSpace ℝ (Fin d) × F) = Q.prod L :=
    ContinuousLinearMap.ext fun _ => rfl
  have hgat : ContDiffAt ℝ ∞ g a := hgs.contDiffAt (φ.open_target.mem_nhds haT)
  have hΨa : ContDiffAt ℝ ∞ Ψ a := hΨs.contDiffAt (φ.open_target.mem_nhds haT)
  have hD : HasFDerivAt Ψ (f' : E →L[ℝ] EuclideanSpace ℝ (Fin d) × F) a := by
    rw [hf']
    have h1 : HasFDerivAt (fun x => Q (x - a)) Q a := by
      exact (Q.hasFDerivAt.comp a ((hasFDerivAt_id a).sub_const a)).congr_fderiv
        (ContinuousLinearMap.comp_id Q)
    exact h1.prodMk (hgat.differentiableAt (by simp)).hasFDerivAt
  have hstrict : HasStrictFDerivAt Ψ (f' : E →L[ℝ] EuclideanSpace ℝ (Fin d) × F) a :=
    hΨa.hasStrictFDerivAt' hD (by simp)
  set Ψh := hstrict.toOpenPartialHomeomorph Ψ with hΨh
  set U : Set E := φ.target ∩ fderiv ℝ Ψ ⁻¹'
    range ((↑) : (E ≃L[ℝ] EuclideanSpace ℝ (Fin d) × F) → E →L[ℝ] EuclideanSpace ℝ (Fin d) × F)
    with hUdef
  have hU : IsOpen U :=
    (hΨs.continuousOn_fderiv_of_isOpen φ.open_target (by exact_mod_cast le_top)).isOpen_inter_preimage
      φ.open_target ContinuousLinearEquiv.isOpen
  have haU : a ∈ U := ⟨haT, f', (hD.fderiv).symm⟩
  set e := φ.trans (Ψh.restrOpen U hU) with he
  have hsrc : ∀ x ∈ e.source, x ∈ φ.source ∧ φ x ∈ U := fun x hx => ⟨hx.1, hx.2.2⟩
  have hsmooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × F) ∞ e e.source := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ φ.source := contMDiffOn_chart
    have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × F) ∞ Ψ U :=
      (hΨs.mono inter_subset_left).contMDiffOn
    exact h2.comp (h1.mono fun x hx => (hsrc x hx).1) fun x hx => (hsrc x hx).2
  have htgt : ∀ y ∈ e.target, Ψh.symm y ∈ U ∧ y ∈ Ψh.target ∧ Ψh.symm y ∈ φ.target := by
    intro y hy
    have h1 : y ∈ (Ψh.restrOpen U hU).target := hy.1
    have h2 : (Ψh.restrOpen U hU).symm y ∈ (Ψh.restrOpen U hU).source :=
      (Ψh.restrOpen U hU).map_target h1
    exact ⟨h2.2, h1.1, hy.2⟩
  have hsymm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × F) 𝓘(ℝ, E) ∞ e.symm e.target := by
    have h1 : ContDiffOn ℝ ∞ Ψh.symm e.target := by
      intro y hy
      obtain ⟨hyU, hyT, -⟩ := htgt y hy
      obtain ⟨g', hg'⟩ := hyU.2
      have hat : ContDiffAt ℝ ∞ Ψ (Ψh.symm y) :=
        hΨs.contDiffAt (φ.open_target.mem_nhds hyU.1)
      have hder : HasFDerivAt Ψ (g' : E →L[ℝ] EuclideanSpace ℝ (Fin d) × F) (Ψh.symm y) := by
        rw [hg']
        exact (hat.differentiableAt (by simp)).hasFDerivAt
      exact (Ψh.contDiffAt_symm hyT hder hat).contDiffWithinAt
    have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm φ.target := contMDiffOn_chart_symm
    exact h2.comp h1.contMDiffOn fun y hy => (htgt y hy).2.2
  refine ⟨⟨e, hsmooth, hsymm, fun x hx => ?_⟩, ?_⟩
  · have h1 : (e x).2 = g (φ x) := rfl
    rw [h1, hg, Function.comp_apply, φ.left_inv (hsrc x hx).1]
    rfl
  · refine ⟨mem_chart_source E z, ?_, haU⟩
    exact hstrict.mem_toOpenPartialHomeomorph_source

end SmoothAsphericalDimFour.Smooth
