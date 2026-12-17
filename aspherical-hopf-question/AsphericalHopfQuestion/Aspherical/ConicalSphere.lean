/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.ConicalPiece

/-!
# The complement of the core in the product of the circle and a sphere

This file supplies the conditions of `IsConical.exchange_cover` on the new piece, if the conical
space `O` is an open part of `Circle × S` for the unit sphere `S` of a finite dimensional space.

* `locallyPathConnectedSpace_prod_sphere`, `simplyConnectedSpace_prod_sphere`: the space `ℝ × S`.
* `IsConical.coreHomeo`: the infinite cyclic covering of the core, once as a covering of the space
  `X` and once as a subset of `ℝ × S`.
* `IsConical.acyclic_newCover`: the covering of the complement of the core is simply connected and
  has no homology in positive degrees, by `compl_circle_of_acyclic`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory.Limits Set Topology
open AsphericalHopfQuestion.Construction
open scoped NNReal

noncomputable section

section Sphere

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem locallyPathConnectedSpace_prod_sphere :
    LocallyPathConnectedSpace (ℝ × Metric.sphere (0 : V) 1) := by
  haveI : LocallyPathConnectedSpace {z : ℝ × V | z.2 ≠ 0} :=
    (isOpen_ne_fun continuous_snd continuous_const).locallyPathConnectedSpace
  have h0 : ∀ z : {z : ℝ × V | z.2 ≠ 0}, ‖z.1.2‖ ≠ 0 := fun z ↦ norm_ne_zero_iff.2 z.2
  have h1 : ∀ z : {z : ℝ × V | z.2 ≠ 0}, ‖z.1.2‖⁻¹ • z.1.2 ∈ Metric.sphere (0 : V) 1 := fun z ↦
    mem_sphere_zero_iff_norm.2 (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (h0 z)])
  have h2 : ∀ z : ℝ × Metric.sphere (0 : V) 1, (z.2 : V) ≠ 0 := fun z hz ↦ by
    have h3 := mem_sphere_zero_iff_norm.1 z.2.2
    rw [hz, norm_zero] at h3
    exact zero_ne_one h3
  have hc : Continuous fun z : {z : ℝ × V | z.2 ≠ 0} ↦ z.1.2 :=
    continuous_snd.comp continuous_subtypeVal
  have hg : Continuous fun z : {z : ℝ × V | z.2 ≠ 0} ↦
      (z.1.1, (⟨‖z.1.2‖⁻¹ • z.1.2, h1 z⟩ : Metric.sphere (0 : V) 1)) :=
    (continuous_fst.comp continuous_subtypeVal).prodMk
      (((hc.norm.inv₀ h0).smul hc).subtype_mk h1)
  have hf : Continuous fun z : ℝ × Metric.sphere (0 : V) 1 ↦
      (⟨(z.1, (z.2 : V)), h2 z⟩ : {z : ℝ × V | z.2 ≠ 0}) :=
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
  have hq : IsQuotientMap fun z : {z : ℝ × V | z.2 ≠ 0} ↦
      (z.1.1, (⟨‖z.1.2‖⁻¹ • z.1.2, h1 z⟩ : Metric.sphere (0 : V) 1)) := by
    refine IsQuotientMap.of_inverse hf hg fun z ↦ Prod.ext rfl (Subtype.ext ?_)
    change ‖(z.2 : V)‖⁻¹ • (z.2 : V) = z.2
    rw [mem_sphere_zero_iff_norm.1 z.2.2, inv_one, one_smul]
  exact hq.locallyPathConnectedSpace

/-- `ℝ × S` is simply connected, if two independent functionals vanish at a point of `S`. -/
theorem simplyConnectedSpace_prod_sphere (f g : V →L[ℝ] ℝ) (u v : V) (hfu : f u = 1)
    (hfv : f v = 0) (hgu : g u = 0) (hgv : g v = 1) {s : Metric.sphere (0 : V) 1}
    (hsf : f (s : V) = 0) (hsg : g (s : V) = 0) :
    SimplyConnectedSpace (ℝ × Metric.sphere (0 : V) 1) := by
  have h0 : (unroll (∅ : Set (Circle × Metric.sphere (0 : V) 1)))ᶜ = univ :=
    eq_univ_of_forall fun _ hz ↦ hz
  haveI := simplyConnectedSpace_compl_circle (K := ∅) isClosed_empty f g u v hfu hfv hgu hgv
    (fun _ h ↦ absurd h (notMem_empty _)) (fun _ h ↦ absurd h (notMem_empty _)) (y := (1, s))
    hsf hsg (notMem_empty _)
  exact ((Homeomorph.setCongr h0).trans
    (Homeomorph.Set.univ _)).symm.toHomotopyEquiv.simplyConnectedSpace

end Sphere

namespace IsConical

section Core

variable {O S X : Type} [TopologicalSpace O] [TopologicalSpace S] [TopologicalSpace X]
  [MulAction ℝ≥0 O] {ρ : O → ℝ≥0} {i' : O → Circle × S} {j : C(X, O)} {r : C(O, X)}
  {u : C(X, Circle)}

omit [TopologicalSpace S] in
theorem rho_core (h : IsConical ρ) (hjr : ∀ x, j (r x) = (0 : ℝ≥0) • x) (hrj : ∀ ξ, r (j ξ) = ξ)
    (ξ : X) : ρ (j ξ) = 0 := by
  have h1 : j ξ = (0 : ℝ≥0) • j ξ := by rw [← hjr, hrj]
  rw [h1, h.smul, zero_mul]

omit [TopologicalSpace S] in
theorem core_eq (h : IsConical ρ) (hjr : ∀ x, j (r x) = (0 : ℝ≥0) • x) {x : O} (hx : ρ x = 0) :
    j (r x) = x := (hjr x).trans (h.fixed 0 x hx)

/-- The point of the core below a point of its covering. -/
def coreBelow (ρ : O → ℝ≥0) (hi' : IsOpenEmbedding i') (z : unroll (i' '' {x | ρ x = 0})) : O :=
  below hi' ⟨z.1, image_subset_range i' {x | ρ x = 0} z.2⟩

omit [MulAction ℝ≥0 O] in
theorem apply_coreBelow (hi' : IsOpenEmbedding i') (z : unroll (i' '' {x | ρ x = 0})) :
    i' (coreBelow ρ hi' z) = (Circle.exp z.1.1, z.1.2) := apply_below hi' _

omit [MulAction ℝ≥0 O] in
theorem rho_coreBelow (hi' : IsOpenEmbedding i') (z : unroll (i' '' {x | ρ x = 0})) :
    ρ (coreBelow ρ hi' z) = 0 := by
  obtain ⟨x, hx, e⟩ : (Circle.exp z.1.1, z.1.2) ∈ i' '' {x | ρ x = 0} := z.2
  exact (congrArg ρ (hi'.injective (e.trans (apply_coreBelow hi' z).symm))).symm.trans hx

/-- **The covering of the core**, as a covering of `X` and as a subset of `ℝ × S`. -/
def coreHomeo (h : IsConical ρ) (hi' : IsOpenEmbedding i') (hjr : ∀ x, j (r x) = (0 : ℝ≥0) • x)
    (hrj : ∀ ξ, r (j ξ) = ξ) (hju : ∀ ξ, (i' (j ξ)).1 = u ξ) :
    unroll (graphOver u) ≃ₜ unroll (i' '' {x | ρ x = 0}) where
  toFun y := ⟨(y.1.1, (i' (j y.1.2)).2), j y.1.2, h.rho_core hjr hrj y.1.2,
    Prod.ext ((hju y.1.2).trans (exp_fst_eq u y).symm) rfl⟩
  invFun z := ⟨(z.1.1, r (coreBelow ρ hi' z)),
    (congrArg Prod.fst (apply_coreBelow hi' z)).symm.trans
      ((congrArg (fun x ↦ (i' x).1) (h.core_eq hjr (rho_coreBelow hi' z)).symm).trans
        (hju (r (coreBelow ρ hi' z))))⟩
  left_inv y := by
    refine Subtype.ext (Prod.ext rfl ?_)
    have h1 : coreBelow ρ hi' ⟨(y.1.1, (i' (j y.1.2)).2), j y.1.2, h.rho_core hjr hrj y.1.2,
        Prod.ext ((hju y.1.2).trans (exp_fst_eq u y).symm) rfl⟩ = j y.1.2 :=
      hi'.injective ((apply_coreBelow hi' _).trans
        (Prod.ext ((exp_fst_eq u y).trans (hju y.1.2).symm) rfl))
    exact (congrArg r h1).trans (hrj y.1.2)
  right_inv z := by
    refine Subtype.ext (Prod.ext rfl ?_)
    have h1 := congrArg Prod.snd (apply_coreBelow hi' z)
    exact (congrArg (fun x ↦ (i' x).2) (h.core_eq hjr (rho_coreBelow hi' z))).trans h1
  continuous_toFun := ((continuous_fst.comp continuous_subtypeVal).prodMk (continuous_snd.comp
    (hi'.continuous.comp (j.continuous.comp
      (continuous_snd.comp continuous_subtypeVal))))).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtypeVal).prodMk (r.continuous.comp
    ((continuous_below hi').comp (continuous_subtypeVal.subtype_mk _)))).subtype_mk _

end Core

/-- **The covering of the complement of the core** in `Circle × S` is simply connected and has no
homology in positive degrees, if the covering of the core is path connected and has no homology in
positive degrees, and if two independent functionals vanish on the core and at a point outside. -/
theorem acyclic_newCover {O X V : Type} [TopologicalSpace O] [TopologicalSpace X] [MulAction ℝ≥0 O]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ρ : O → ℝ≥0}
    {i' : O → Circle × Metric.sphere (0 : V) 1} {j : C(X, O)} {r : C(O, X)} {u : C(X, Circle)}
    (h : IsConical ρ) (hi' : IsOpenEmbedding i') (hjr : ∀ x, j (r x) = (0 : ℝ≥0) • x)
    (hrj : ∀ ξ, r (j ξ) = ξ) (hju : ∀ ξ, (i' (j ξ)).1 = u ξ)
    (hret : IsEuclideanRetract (i' '' {x | ρ x = 0})) [PathConnectedSpace (unroll (graphOver u))]
    (hX : ∀ i : ℕ, 0 < i → IsZero (Homology i (unroll (graphOver u))))
    (f g : V →L[ℝ] ℝ) (a b : V) (hfa : f a = 1) (hfb : f b = 0) (hga : g a = 0) (hgb : g b = 1)
    (hf : ∀ ξ, f ((i' (j ξ)).2 : V) = 0) (hg : ∀ ξ, g ((i' (j ξ)).2 : V) = 0)
    {y : Circle × Metric.sphere (0 : V) 1} (hyf : f (y.2 : V) = 0) (hyg : g (y.2 : V) = 0)
    (hy : y ∉ i' '' {x | ρ x = 0}) :
    SimplyConnectedSpace (NewCover i' ρ) ∧
      ∀ i : ℕ, 0 < i → IsZero (Homology i (NewCover i' ρ)) := by
  obtain ⟨e⟩ : Nonempty (unroll (graphOver u) ≃ₜ unroll (i' '' {x | ρ x = 0})) :=
    ⟨h.coreHomeo hi' hjr hrj hju⟩
  have hK : ∀ q ∈ i' '' {x | ρ x = 0}, ∃ ξ, i' (j ξ) = q := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨r x, congrArg i' (h.core_eq hjr hx)⟩
  refine compl_circle_of_acyclic (K := i' '' {x | ρ x = 0})
    (h.isCompact_core.image hi'.continuous).isClosed hret
    (isPathConnected_iff_pathConnectedSpace.2 (e.surjective.pathConnectedSpace e.continuous))
    (fun i hi ↦ isZero_homology_of_homeomorph e.symm (hX i hi)) f g a b hfa hfb hga hgb
    (fun q hq ↦ ?_) (fun q hq ↦ ?_) hyf hyg hy
  · obtain ⟨ξ, rfl⟩ := hK q hq
    exact hf ξ
  · obtain ⟨ξ, rfl⟩ := hK q hq
    exact hg ξ

end IsConical

end

end AsphericalHopfQuestion.Aspherical
