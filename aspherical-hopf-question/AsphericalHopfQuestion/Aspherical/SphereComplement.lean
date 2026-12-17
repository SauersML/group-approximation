/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Splitting

/-!
# The complement in a sphere

Let `K` be a closed subset of the unit sphere `S` of a real vector space `V`, neither empty nor the
whole sphere.

* `isZero_homology_compl_sphere`: if `V` is a finite dimensional inner product space and `K` is
  split, then `S ∖ K` has no homology in positive degrees.
* `isSimplyConnected_compl_sphere`: if `K` lies in the common kernel of two independent linear
  functionals, and is not all of its unit sphere, then `S ∖ K` is simply connected.

The first is transported from `Splitting.lean` by stereographic projection and excision.  For the
second, `S ∖ K` is homotopy equivalent to the complement in `V` of the cone over `K` with apex `0`,
to which `Slices.lean` applies.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory CategoryTheory.Limits Topology
open AsphericalHopfQuestion.Construction
open scoped unitInterval

noncomputable section

/-! ## 1. Images under embeddings -/

section Embedding

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem bijective_setMap_image (i : ℕ) (f : C(X, Y)) (hf : IsEmbedding f) (S : Set X) :
    Function.Bijective (setMap i f (Set.mapsTo_image f S)).hom := by
  have e : restrictMap f (Set.mapsTo_image f S)
      = (⟨hf.homeomorphImage S, (hf.homeomorphImage S).continuous⟩ : C(S, f '' S)) :=
    ContinuousMap.ext fun _ => Subtype.ext rfl
  refine bijective_of_isIso _ ?_
  show IsIso (homologyMap i (restrictMap f (Set.mapsTo_image f S)))
  rw [e]
  exact isIso_homologyMap_of_homeomorph i (hf.homeomorphImage S)

theorem InclIso.image {i : ℕ} {S T : Set X} (h : InclIso i S T) (f : C(X, Y))
    (hf : IsEmbedding f) : InclIso i (f '' S) (f '' T) := by
  obtain ⟨hST, b⟩ := h
  refine ⟨Set.image_mono hST, ?_⟩
  have e : (setIncl i (Set.image_mono (f := f) hST)).hom ∘ (setMap i f (Set.mapsTo_image f S)).hom
      = (setMap i f (Set.mapsTo_image f T)).hom ∘ (setIncl i hST).hom :=
    funext fun x => (setMap_setMap i f (ContinuousMap.id Y) (Set.mapsTo_image f S)
      (mapsTo_id_of_subset (Set.image_mono hST)) x).trans
      (setMap_setMap i (ContinuousMap.id X) f (mapsTo_id_of_subset hST)
        (Set.mapsTo_image f T) x).symm
  refine (Function.Bijective.of_comp_iff _ (bijective_setMap_image i f hf S)).1 ?_
  exact (congrArg Function.Bijective e).mpr ((bijective_setMap_image i f hf T).comp b)

end Embedding

/-! ## 2. Spaces that are vector spaces outside of a point -/

/-- Let `M` be a space with a point `v` such that `M ∖ {v}` is homeomorphic to a finite dimensional
space `E`, and let `K` be compact and split with `v ∉ K`.  If `M ∖ {a}` is contractible for a point
`a ∈ K`, then `M ∖ K` has no homology in positive degrees. -/
theorem isZero_homology_compl_of_chart {M : Type} [TopologicalSpace M] [T2Space M] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {v a : M}
    (φ : ↥({v}ᶜ : Set M) ≃ₜ E) [ContractibleSpace ↥({a}ᶜ : Set M)] {K : Set M}
    (hK : IsCompact K) (ha : a ∈ K) (hv : v ∉ K) (hs : IsSplit K) {j : ℕ} (hj : 1 ≤ j) :
    IsZero (Homology j ↥(Kᶜ)) := by
  let f : C(E, M) := ⟨fun x => (φ.symm x : M), continuous_subtypeVal.comp φ.symm.continuous⟩
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp φ.symm.isEmbedding
  have hfv : ∀ x, f x ≠ v := fun x => (φ.symm x).2
  have hrange : ∀ y : M, y ≠ v → ∃ x, f x = y := fun y hy =>
    ⟨φ ⟨y, hy⟩, congrArg Subtype.val (φ.symm_apply_apply ⟨y, hy⟩)⟩
  have hKr : K ⊆ Set.range f := fun y hy => hrange y fun h => hv (h ▸ hy)
  -- `K` in the chart
  let L : Set E := f ⁻¹' K
  have hfL : f '' L = K := Set.image_preimage_eq_of_subset hKr
  have hsL : IsSplit L :=
    hs.of_homeomorph ((hf.homeomorphImage L).trans (Homeomorph.setCongr hfL)).symm
  obtain ⟨b, hb⟩ := hKr ha
  have hbL : b ∈ L := by
    show f b ∈ K
    rw [hb]
    exact ha
  have hi := (inclIso_compl_of_isSplit hsL hbL hj).image f hf
  have e₁ : f '' Lᶜ = Kᶜ ∩ {v}ᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, hfv x⟩
    · rintro ⟨h₁, h₂⟩
      obtain ⟨x, rfl⟩ := hrange y h₂
      exact ⟨x, h₁, rfl⟩
  have e₂ : f '' ({b}ᶜ : Set E) = {a}ᶜ ∩ {v}ᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fun h => hx (hf.injective ?_), hfv x⟩
      exact (show f x = a from h).trans hb.symm
    · rintro ⟨h₁, h₂⟩
      obtain ⟨x, rfl⟩ := hrange y h₂
      refine ⟨x, fun h => h₁ ?_, rfl⟩
      show f x = a
      rw [show x = b from h, hb]
  rw [e₁, e₂] at hi
  haveI : ContractibleSpace ↥({v}ᶜ : Set M) := φ.contractibleSpace
  refine isZero_of_excision hK.isClosed.isOpen_compl isClosed_singleton.isOpen_compl
    isClosed_singleton.isOpen_compl (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 ha))
    (fun y _ => ?_) (isZero_homology_of_contractible hj) (isZero_homology_of_contractible hj) hi
  by_cases hy : y = v
  · refine Or.inl fun h => hv ?_
    rw [← hy]
    exact h
  · exact Or.inr hy

/-! ## 3. The unit sphere -/

section Sphere

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Stereographic projection as a homeomorphism from the complement of a point. -/
def sphereChart (v : Metric.sphere (0 : V) 1) :
    ↥({v}ᶜ : Set (Metric.sphere (0 : V) 1)) ≃ₜ (Submodule.span ℝ {(v : V)})ᗮ :=
  (Homeomorph.setCongr (stereographic_source (norm_eq_of_mem_sphere v)).symm).trans
    ((stereographic (norm_eq_of_mem_sphere v)).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic_target (norm_eq_of_mem_sphere v))).trans
        (Homeomorph.Set.univ _)))

/-- **The complement of `K` in the sphere has no homology in positive degrees.** -/
theorem isZero_homology_compl_sphere [FiniteDimensional ℝ V] {K : Set (Metric.sphere (0 : V) 1)}
    (hK : IsClosed K) (hne : K.Nonempty) (hne' : (Kᶜ).Nonempty) (hs : IsSplit K) {j : ℕ}
    (hj : 1 ≤ j) : IsZero (Homology j ↥(Kᶜ)) := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨v, hv⟩ := hne'
  haveI : ContractibleSpace ↥({a}ᶜ : Set (Metric.sphere (0 : V) 1)) :=
    (sphereChart a).contractibleSpace
  exact isZero_homology_compl_of_chart (sphereChart v) hK.isCompact ha hv hs hj

end Sphere

/-! ## 4. The cone over a subset of the sphere -/

section Cone

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The cone with apex `0` over `K`. -/
def rayCone (K : Set (Metric.sphere (0 : V) 1)) : Set V :=
  {x | x = 0 ∨ ‖x‖⁻¹ • x ∈ (Subtype.val '' K : Set V)}

theorem normalize_smul {c : ℝ} (hc : 0 < c) (x : V) : ‖c • x‖⁻¹ • (c • x) = ‖x‖⁻¹ • x := by
  rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc,
    inv_mul_cancel₀ hc.ne', mul_one]

theorem norm_normalize {x : V} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

theorem smul_notMem_rayCone {K : Set (Metric.sphere (0 : V) 1)} {c : ℝ} (hc : 0 < c) {x : V}
    (hx : x ∉ rayCone K) : c • x ∉ rayCone K := by
  rintro (h | h)
  · exact hx (Or.inl ((smul_eq_zero.1 h).resolve_left hc.ne'))
  · rw [normalize_smul hc] at h
    exact hx (Or.inr h)

theorem isClosed_rayCone {K : Set (Metric.sphere (0 : V) 1)} (hK : IsClosed K) :
    IsClosed (rayCone K) := by
  have hK' : IsClosed (Subtype.val '' K : Set V) :=
    Metric.isClosed_sphere.isClosedMap_subtypeVal K hK
  have h : (rayCone K)ᶜ = {x : V | x ≠ 0} ∩
      (fun x : V => ‖x‖⁻¹ • x) ⁻¹' (Subtype.val '' K : Set V)ᶜ :=
    Set.ext fun _ => not_or
  rw [← isOpen_compl_iff, h]
  refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_ne hK'.isOpen_compl
  have h₁ : ContinuousOn (fun x : V => ‖x‖⁻¹) {x : V | x ≠ 0} :=
    continuous_norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.2 hx
  exact h₁.smul continuousOn_id

theorem mem_rayCone_sphere {K : Set (Metric.sphere (0 : V) 1)} (y : Metric.sphere (0 : V) 1) :
    (y : V) ∈ rayCone K ↔ y ∈ K := by
  have hy : ‖(y : V)‖ = 1 := norm_eq_of_mem_sphere y
  constructor
  · rintro (h | ⟨z, hz, h⟩)
    · rw [h, norm_zero] at hy
      exact absurd hy zero_ne_one
    · rw [hy, inv_one, one_smul] at h
      rwa [← Subtype.ext h]
  · intro h
    refine Or.inr ⟨y, h, ?_⟩
    rw [hy, inv_one, one_smul]

/-- The complement of `K` in the sphere and the complement of the cone over `K`. -/
def complSphereEquiv (K : Set (Metric.sphere (0 : V) 1)) :
    ContinuousMap.HomotopyEquiv ↥(Kᶜ) ↥((rayCone K)ᶜ) where
  toFun := ⟨fun y => ⟨((y : Metric.sphere (0 : V) 1) : V),
    fun h => y.2 ((mem_rayCone_sphere _).1 h)⟩,
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
  invFun := ⟨fun x => ⟨⟨‖(x : V)‖⁻¹ • (x : V), mem_sphere_zero_iff_norm.2
      (norm_normalize fun h => x.2 (Or.inl h))⟩, fun h => x.2 (Or.inr ⟨_, h, rfl⟩)⟩, by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_subtypeVal.norm.inv₀ fun x : ↥((rayCone K)ᶜ) =>
      norm_ne_zero_iff.2 fun h => x.2 (Or.inl h)).smul continuous_subtypeVal⟩
  left_inv := homotopic_of_eq (ContinuousMap.ext fun y => Subtype.ext (Subtype.ext
    (show ‖((y : Metric.sphere (0 : V) 1) : V)‖⁻¹ • ((y : Metric.sphere (0 : V) 1) : V)
        = ((y : Metric.sphere (0 : V) 1) : V) by
      rw [norm_eq_of_mem_sphere, inv_one, one_smul])))
  right_inv := by
    have hpos : ∀ (t : I) (x : ↥((rayCone K)ᶜ)),
        0 < (1 - (t : ℝ)) * ‖(x : V)‖⁻¹ + (t : ℝ) := fun t x =>
      mix_pos (inv_pos.2 (norm_pos_iff.2 fun h => x.2 (Or.inl h))) t.2.1 t.2.2
    have c₁ : Continuous fun q : I × ↥((rayCone K)ᶜ) => (q.1 : ℝ) :=
      continuous_subtypeVal.comp continuous_fst
    have c₂ : Continuous fun q : I × ↥((rayCone K)ᶜ) => (q.2 : V) :=
      continuous_subtypeVal.comp continuous_snd
    have c₃ : Continuous fun q : I × ↥((rayCone K)ᶜ) => ‖(q.2 : V)‖⁻¹ :=
      c₂.norm.inv₀ fun q => norm_ne_zero_iff.2 fun h => q.2.2 (Or.inl h)
    exact Nonempty.intro {
      toFun := fun q => ⟨((1 - (q.1 : ℝ)) * ‖(q.2 : V)‖⁻¹ + (q.1 : ℝ)) • (q.2 : V),
        smul_notMem_rayCone (hpos q.1 q.2) q.2.2⟩
      continuous_toFun := ((((continuous_const.sub c₁).mul c₃).add c₁).smul c₂).subtype_mk _
      map_zero_left := fun x => Subtype.ext (by
        show ((1 - (0 : ℝ)) * ‖(x : V)‖⁻¹ + (0 : ℝ)) • (x : V) = ‖(x : V)‖⁻¹ • (x : V)
        rw [sub_zero, one_mul, add_zero])
      map_one_left := fun x => Subtype.ext (by
        show ((1 - (1 : ℝ)) * ‖(x : V)‖⁻¹ + (1 : ℝ)) • (x : V) = (x : V)
        rw [sub_self, zero_mul, zero_add, one_smul]) }

/-- **The complement of `K` in the sphere is simply connected** if `K` lies in the common kernel of
two independent linear functionals and does not contain all unit vectors of this kernel. -/
theorem isSimplyConnected_compl_sphere {K : Set (Metric.sphere (0 : V) 1)} (hK : IsClosed K)
    (f g : V →L[ℝ] ℝ) (u v : V) (hfu : f u = 1) (hfv : f v = 0) (hgu : g u = 0) (hgv : g v = 1)
    (hKf : ∀ x ∈ K, f (x : V) = 0) (hKg : ∀ x ∈ K, g (x : V) = 0)
    {y : Metric.sphere (0 : V) 1} (hyf : f (y : V) = 0) (hyg : g (y : V) = 0) (hy : y ∉ K) :
    IsSimplyConnected Kᶜ := by
  have key : ∀ F : V →L[ℝ] ℝ, (∀ x ∈ K, F (x : V) = 0) → ∀ x ∈ rayCone K, F x = 0 := by
    rintro F hF x (h | ⟨z, hz, h⟩)
    · rw [h, map_zero]
    · have h' : ‖x‖⁻¹ • F x = 0 := by
        rw [← map_smul, ← h]
        exact hF z hz
      rcases smul_eq_zero.1 h' with h₀ | h₀
      · rw [norm_eq_zero.1 (inv_eq_zero.1 h₀), map_zero]
      · exact h₀
  haveI : SimplyConnectedSpace ↥((rayCone K)ᶜ) :=
    (isSimplyConnected_compl (isClosed_rayCone hK) f g u v hfu hfv hgu hgv (key f hKf) (key g hKg)
      hyf hyg fun h => hy ((mem_rayCone_sphere y).1 h)).simplyConnectedSpace
  exact (complSphereEquiv K).simplyConnectedSpace

end Cone

end

end AsphericalHopfQuestion.Aspherical
