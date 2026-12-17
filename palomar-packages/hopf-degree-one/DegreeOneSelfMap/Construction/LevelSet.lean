/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Regular level sets are smooth manifolds

Let `E` be a real vector space of dimension `n + 1` and let `N` be a subset of `E` that near each of
its points `x` is the zero set of a smooth function `F` with `dF_x ≠ 0`.  Then `N` is a smooth
manifold of dimension `n`, and so is every space homeomorphic to `N`
(`exists_smooth_structure_of_homeomorph`).

The proof is the usual one.  Near `x` the map `y ↦ (F y, L y)` with a suitable linear map
`L : E → ℝⁿ` is a diffeomorphism onto an open set, by the inverse function theorem
(`exists_straightening`).  It takes `N` to `{0} × ℝⁿ`, so `L` is a chart of `N` near `x`
(`levelChart`).  The inverse of such a chart is smooth as a map into `E`, and every chart is the
restriction of a linear map on `E`; so the changes of charts are smooth.
-/

@[expose] public section

set_option autoImplicit false

namespace DegreeOneSelfMap.Construction

open Topology Set Module
open scoped Manifold ContDiff

section LevelSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- A nonzero functional on a space of dimension `n + 1` is the first of `n + 1` linear
coordinates. -/
theorem exists_linear_coords [FiniteDimensional ℝ E] (hE : finrank ℝ E = n + 1)
    (l : E →L[ℝ] ℝ) (hl : l ≠ 0) :
    ∃ (L : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (A : E ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)),
      (A : E →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)) = l.prod L := by
  have hl' : (l : E →ₗ[ℝ] ℝ) ≠ 0 := fun h ↦ hl (ContinuousLinearMap.coe_injective h)
  have hker : finrank ℝ (LinearMap.ker (l : E →ₗ[ℝ] ℝ)) = n := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hl'
    omega
  obtain ⟨e⟩ : Nonempty (LinearMap.ker (l : E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :=
    ⟨LinearEquiv.ofFinrankEq _ _ (by rw [hker, finrank_euclideanSpace_fin])⟩
  obtain ⟨L, hL⟩ := LinearMap.exists_extend
    (e : LinearMap.ker (l : E →ₗ[ℝ] ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  have hinj : Function.Injective ((l : E →ₗ[ℝ] ℝ).prod L) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h1 : l w = 0 := congrArg Prod.fst hw
    have h2 : L w = 0 := congrArg Prod.snd hw
    have h3 : e ⟨w, LinearMap.mem_ker.2 h1⟩ = 0 :=
      (LinearMap.congr_fun hL ⟨w, LinearMap.mem_ker.2 h1⟩).symm.trans h2
    exact congrArg Subtype.val (e.map_eq_zero_iff.mp h3)
  have hdim : finrank ℝ E = finrank ℝ (ℝ × EuclideanSpace ℝ (Fin n)) := by
    rw [hE, Module.finrank_prod, finrank_self, finrank_euclideanSpace_fin, add_comm]
  refine ⟨LinearMap.toContinuousLinearMap L,
    (LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv, ?_⟩
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rfl

/-- Let `N` be the zero set of `F` near `x`, with `dF_x ≠ 0`.  Then `y ↦ (F y, L y)`, for a suitable
linear map `L`, is a diffeomorphism from a neighbourhood of `x` onto an open set. -/
theorem exists_straightening [FiniteDimensional ℝ E] (hE : finrank ℝ E = n + 1) {N : Set E} {x : E}
    (h : ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ fderiv ℝ F x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, (y ∈ N ↔ F y = 0)) :
    ∃ (F : E → ℝ) (L : E →L[ℝ] EuclideanSpace ℝ (Fin n))
      (Ψ : OpenPartialHomeomorph E (ℝ × EuclideanSpace ℝ (Fin n))),
      x ∈ Ψ.source ∧ (∀ y, Ψ y = (F y, L y)) ∧ ContDiffOn ℝ ∞ Ψ.symm Ψ.target ∧
        ∀ y ∈ Ψ.source, (y ∈ N ↔ F y = 0) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨F, hF, hx, hN⟩ := h
  obtain ⟨U, hUN, hU, hxU⟩ := eventually_nhds_iff.1 hN
  obtain ⟨L, A, hA⟩ := exists_linear_coords hE (fderiv ℝ F x) hx
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hf : ContDiff ℝ ∞ fun y ↦ (F y, L y) := hF.prodMk L.contDiff
  have hd : ∀ y, HasFDerivAt (fun y ↦ (F y, L y)) (fderiv ℝ (fun y ↦ (F y, L y)) y) y :=
    fun y ↦ (hf.differentiable hne y).hasFDerivAt
  have hdx : HasFDerivAt (fun y ↦ (F y, L y))
      (A : E →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)) x := by
    rw [hA]
    exact (hF.differentiable hne x).hasFDerivAt.prodMk L.hasFDerivAt
  have hs : IsOpen {y | fderiv ℝ (fun y ↦ (F y, L y)) y ∈
      range ((↑) : (E ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)) →
        E →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n))} :=
    ContinuousLinearEquiv.isOpen.preimage (hf.continuous_fderiv hne)
  let Ψ := (hf.contDiffAt.toOpenPartialHomeomorph (fun y ↦ (F y, L y)) hdx hne).restrOpen
    ({y | fderiv ℝ (fun y ↦ (F y, L y)) y ∈
      range ((↑) : (E ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)) →
        E →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n))} ∩ U) (hs.inter hU)
  have hΨ : ∀ y, Ψ y = (F y, L y) := fun _ ↦ rfl
  have hsource : ∀ y ∈ Ψ.source, fderiv ℝ (fun y ↦ (F y, L y)) y ∈
      range ((↑) : (E ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)) →
        E →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)) ∧ y ∈ U := fun y hy ↦ hy.2
  refine ⟨F, L, Ψ, ?_, hΨ, ?_, fun y hy ↦ hUN y (hsource y hy).2⟩
  · exact ⟨hf.contDiffAt.mem_toOpenPartialHomeomorph_source hdx hne, ⟨A, hdx.fderiv.symm⟩, hxU⟩
  · intro b hb
    obtain ⟨B, hB⟩ := (hsource _ (Ψ.map_target hb)).1
    have h1 : HasFDerivAt Ψ (B : E →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)) (Ψ.symm b) := by
      rw [hB]
      exact hd _
    exact (Ψ.contDiffAt_symm hb h1 hf.contDiffAt).contDiffWithinAt

section Chart

variable {N : Set E} {F : E → ℝ} {L : E →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {Ψ : OpenPartialHomeomorph E (ℝ × EuclideanSpace ℝ (Fin n))}

theorem straightening_symm (hΨ : ∀ y, Ψ y = (F y, L y)) {z : EuclideanSpace ℝ (Fin n)}
    (hz : ((0 : ℝ), z) ∈ Ψ.target) : F (Ψ.symm (0, z)) = 0 ∧ L (Ψ.symm (0, z)) = z := by
  have h := Ψ.right_inv hz
  rw [hΨ] at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

theorem straightening_apply (hΨ : ∀ y, Ψ y = (F y, L y))
    (hN : ∀ y ∈ Ψ.source, (y ∈ N ↔ F y = 0)) {y : E} (hy : y ∈ Ψ.source) (hyN : y ∈ N) :
    Ψ y = (0, L y) := by
  rw [hΨ, (hN y hy).1 hyN]

open Classical in
/-- The inverse of the chart `L` of `N`.  Outside of its domain it has the value `x`. -/
noncomputable def levelInv (hΨ : ∀ y, Ψ y = (F y, L y))
    (hN : ∀ y ∈ Ψ.source, (y ∈ N ↔ F y = 0)) (x : N) (z : EuclideanSpace ℝ (Fin n)) : N :=
  if hz : ((0 : ℝ), z) ∈ Ψ.target then
    ⟨Ψ.symm (0, z), (hN _ (Ψ.map_target hz)).2 (straightening_symm hΨ hz).1⟩
  else x

theorem coe_levelInv (hΨ : ∀ y, Ψ y = (F y, L y))
    (hN : ∀ y ∈ Ψ.source, (y ∈ N ↔ F y = 0)) (x : N) {z : EuclideanSpace ℝ (Fin n)}
    (hz : ((0 : ℝ), z) ∈ Ψ.target) : (levelInv hΨ hN x z : E) = Ψ.symm (0, z) := by
  rw [levelInv, dite_eq_left hz]

/-- The linear map `L` as a chart of the level set `N`. -/
noncomputable def levelChart (hΨ : ∀ y, Ψ y = (F y, L y))
    (hN : ∀ y ∈ Ψ.source, (y ∈ N ↔ F y = 0)) (x : N) :
    OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n)) where
  toFun y := L y
  invFun := levelInv hΨ hN x
  source := {y | (y : E) ∈ Ψ.source}
  target := {z | ((0 : ℝ), z) ∈ Ψ.target}
  map_source' y hy := by
    have h := Ψ.map_source hy
    rwa [straightening_apply hΨ hN hy y.2] at h
  map_target' z hz := by
    change (levelInv hΨ hN x z : E) ∈ Ψ.source
    rw [coe_levelInv hΨ hN x hz]
    exact Ψ.map_target hz
  left_inv' y hy := by
    have h := Ψ.map_source hy
    rw [straightening_apply hΨ hN hy y.2] at h
    refine Subtype.ext ?_
    rw [coe_levelInv hΨ hN x h, ← straightening_apply hΨ hN hy y.2]
    exact Ψ.left_inv hy
  right_inv' z hz := by
    rw [coe_levelInv hΨ hN x hz]
    exact (straightening_symm hΨ hz).2
  continuousOn_toFun := (L.continuous.comp continuous_subtypeVal).continuousOn
  continuousOn_invFun := by
    refine (IsInducing.subtypeVal.continuousOn_iff).2 ?_
    have h : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) ↦ Ψ.symm ((0 : ℝ), z))
        {z | ((0 : ℝ), z) ∈ Ψ.target} :=
      Ψ.symm.continuousOn.comp (Continuous.prodMk_right (0 : ℝ)).continuousOn fun _ hz ↦ hz
    exact h.congr fun z hz ↦ coe_levelInv hΨ hN x hz
  open_source := Ψ.open_source.preimage continuous_subtypeVal
  open_target := Ψ.open_target.preimage (Continuous.prodMk_right (0 : ℝ))

end Chart

/-- A space homeomorphic to a set `N` that near each of its points is a regular level set of a
smooth function is a smooth manifold. -/
theorem exists_smooth_structure_of_homeomorph [FiniteDimensional ℝ E] (hE : finrank ℝ E = n + 1)
    {N : Set E}
    (hN : ∀ x ∈ N, ∃ F : E → ℝ,
      ContDiff ℝ ∞ F ∧ fderiv ℝ F x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, (y ∈ N ↔ F y = 0))
    {X : Type*} [TopologicalSpace X] (g : X ≃ₜ N) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) X, IsManifold (𝓡 n) ∞ X := by
  choose F L Ψ hx hΨ hs hF using fun x : N ↦ exists_straightening hE (hN x x.2)
  let ch : X → OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)) := fun x ↦
    g.toOpenPartialHomeomorph.trans (levelChart (hΨ (g x)) (hF (g x)) (g x))
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin n)) X :=
    { atlas := range ch
      chartAt := ch
      mem_chart_source := fun x ↦ by
        change x ∈ (g.toOpenPartialHomeomorph.trans
          (levelChart (hΨ (g x)) (hF (g x)) (g x))).source
        rw [OpenPartialHomeomorph.trans_source]
        exact ⟨mem_univ x, hx (g x)⟩
      chart_mem_atlas := mem_range_self }
  refine ⟨cs, isManifold_of_contDiffOn (𝓡 n) ∞ X ?_⟩
  rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
  have key : ContDiffOn ℝ ∞ (fun z ↦ ch x' ((ch x).symm z))
      {z | ((0 : ℝ), z) ∈ (Ψ (g x)).target} := by
    have h : ContDiffOn ℝ ∞ (fun z ↦ L (g x') ((Ψ (g x)).symm ((0 : ℝ), z)))
        {z | ((0 : ℝ), z) ∈ (Ψ (g x)).target} :=
      (L (g x')).contDiff.comp_contDiffOn
        ((hs (g x)).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hz ↦ hz)
    refine h.congr fun z hz ↦ ?_
    change L (g x') (g (g.symm (levelInv (hΨ (g x)) (hF (g x)) (g x) z)) : E) = _
    rw [g.apply_symm_apply, coe_levelInv (hΨ (g x)) (hF (g x)) (g x) hz]
  have ht : ∀ z ∈ (ch x).target, ((0 : ℝ), z) ∈ (Ψ (g x)).target := by
    intro z hz
    change z ∈ (g.toOpenPartialHomeomorph.trans
      (levelChart (hΨ (g x)) (hF (g x)) (g x))).target at hz
    rw [OpenPartialHomeomorph.trans_target] at hz
    exact hz.1
  refine key.mono fun z hz ↦ ?_
  have h := hz.1
  rw [mem_preimage, OpenPartialHomeomorph.trans_source] at h
  exact ht z h.1

end LevelSet

end DegreeOneSelfMap.Construction
