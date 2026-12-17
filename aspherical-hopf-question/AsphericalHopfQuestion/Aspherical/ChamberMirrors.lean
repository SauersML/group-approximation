/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.ChamberCover

/-!
# The lifts of the mirrors after the exchange

The mirrors of `W` are sets in the common part of `W` and `Y`.  So they are mirrors of `Y` too.
This file compares their lifts to the covering `E` of `W` with those to the covering `Pull c'` of
`Y`.

`exists_mirror_homeo`: every component of a mirror in `Pull c'` is homeomorphic to a component of
the same mirror in `E`, and the homeomorphism keeps all other mirrors.  So what is known about the
lifts to `E` holds for those to `Pull c'`.  One condition is needed: an element of the kernel of `φ`
that maps a component of a mirror in `E` to itself is `1`.

* `exists_homeo_component`: a component of the preimage of a set `T` under a covering is mapped
  homeomorphically to a component of `T`, if no element of the group but `1` maps it to itself.
* `mem_connectedComponentIn_iff_of_homeo`: a homeomorphism maps components to components.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Topology
open AsphericalHopfQuestion.Construction.Detect (StepFun Cls proj)

noncomputable section

/-! ## 1. Components and homeomorphisms -/

section Components

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem mem_connectedComponentIn_of_joinedIn {F : Set X} {x y : X} (h : JoinedIn F x y) :
    y ∈ connectedComponentIn F x := by
  obtain ⟨γ, hγ⟩ := h
  have h1 : range γ ⊆ F := by
    rintro _ ⟨t, rfl⟩
    exact hγ t
  exact (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩ h1
    ⟨1, γ.target⟩

theorem mem_connectedComponentIn_iff {A : Set X} (a a' : A) :
    (a' : X) ∈ connectedComponentIn A a ↔ a' ∈ connectedComponent a := by
  have h1 : connectedComponentIn A (a : X) = Subtype.val '' connectedComponent a :=
    connectedComponentIn_eq_image a.2
  rw [h1]
  exact Subtype.val_injective.mem_set_image

/-- A homeomorphism maps components to components. -/
theorem mem_connectedComponentIn_iff_of_homeo {A : Set X} {B : Set Y} (e : A ≃ₜ B) (a a' : A) :
    (a' : X) ∈ connectedComponentIn A a ↔ (e a' : Y) ∈ connectedComponentIn B (e a) := by
  rw [mem_connectedComponentIn_iff, mem_connectedComponentIn_iff]
  constructor
  · exact fun h ↦ e.continuous.mapsTo_connectedComponent a h
  · intro h
    have h1 := e.symm.continuous.mapsTo_connectedComponent (e a) h
    rwa [e.symm_apply_apply, e.symm_apply_apply] at h1

/-- A homeomorphism between two sets, restricted to the points with a property. -/
def restrictHomeo {A : Set X} {B : Set Y} (e : A ≃ₜ B) {A' : Set X} {B' : Set Y} (hA : A' ⊆ A)
    (hB : B' ⊆ B) (h : ∀ a : A, (a : X) ∈ A' ↔ (e a : Y) ∈ B') : A' ≃ₜ B' where
  toFun a := ⟨e ⟨a, hA a.2⟩, (h ⟨a, hA a.2⟩).1 a.2⟩
  invFun b := ⟨e.symm ⟨b, hB b.2⟩, (h (e.symm ⟨b, hB b.2⟩)).2 (by
    rw [e.apply_symm_apply]
    exact b.2)⟩
  left_inv a := by
    have h1 := congrArg Subtype.val (e.symm_apply_apply ⟨a, hA a.2⟩)
    exact Subtype.ext h1
  right_inv b := by
    have h1 := congrArg Subtype.val (e.apply_symm_apply ⟨b, hB b.2⟩)
    exact Subtype.ext h1
  continuous_toFun := (continuous_subtypeVal.comp (e.continuous.comp
    (continuous_subtypeVal.subtype_mk fun a ↦ hA a.2))).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp (e.symm.continuous.comp
    (continuous_subtypeVal.subtype_mk fun b ↦ hB b.2))).subtype_mk _

end Components

/-! ## 2. Components of a preimage under a covering -/

section Covering

variable {E Z K : Type} [TopologicalSpace E] [TopologicalSpace Z] [Group K] [MulAction K E]
  {q : E → Z} {T : Set Z}

omit [TopologicalSpace Z] in
/-- If near points of the preimage of `T` can be joined in it, then a component contains all points
of the preimage that are near to one of its points. -/
theorem eventually_mem_component
    (hloc : ∀ y ∈ q ⁻¹' T, ∀ᶠ y' in 𝓝 y, y' ∈ q ⁻¹' T → JoinedIn (q ⁻¹' T) y y') {x y : E}
    (hy : y ∈ connectedComponentIn (q ⁻¹' T) x) :
    ∀ᶠ y' in 𝓝 y, y' ∈ q ⁻¹' T → y' ∈ connectedComponentIn (q ⁻¹' T) x := by
  filter_upwards [hloc y (connectedComponentIn_subset _ _ hy)] with y' h hy'
  rw [connectedComponentIn_eq hy]
  exact mem_connectedComponentIn_of_joinedIn (h hy')

/-- **A component of the preimage lies over a whole component.** -/
theorem image_component (hq : IsQuotientCoveringMap q K)
    (hloc : ∀ y ∈ q ⁻¹' T, ∀ᶠ y' in 𝓝 y, y' ∈ q ⁻¹' T → JoinedIn (q ⁻¹' T) y y') {x : E}
    (hx : q x ∈ T) : q '' connectedComponentIn (q ⁻¹' T) x = connectedComponentIn T (q x) := by
  haveI := hq.toContinuousConstSMul
  have hopen := hq.isCoveringMap.isOpenMap
  have hxD : x ∈ connectedComponentIn (q ⁻¹' T) x := mem_connectedComponentIn hx
  apply Subset.antisymm
  · refine (isPreconnected_connectedComponentIn.image q
      hq.continuous.continuousOn).subset_connectedComponentIn (mem_image_of_mem q hxD) ?_
    rintro _ ⟨y, hy, rfl⟩
    have h0 : y ∈ q ⁻¹' T := connectedComponentIn_subset _ _ hy
    exact h0
  -- near a point of the image all points of `T` are in the image
  have h1 : ∀ z ∈ q '' connectedComponentIn (q ⁻¹' T) x, ∀ᶠ z' in 𝓝 z, z' ∈ T →
      z' ∈ q '' connectedComponentIn (q ⁻¹' T) x := by
    rintro _ ⟨y, hy, rfl⟩
    filter_upwards [hopen.image_mem_nhds (eventually_mem_component hloc hy)] with z' hz' hT
    obtain ⟨y', hy', rfl⟩ := hz'
    exact ⟨y', hy' hT, rfl⟩
  -- near a point of `T` outside of the image no point is in the image
  have h2 : ∀ z ∈ T, z ∉ q '' connectedComponentIn (q ⁻¹' T) x → ∀ᶠ z' in 𝓝 z, z' ∈ T →
      z' ∉ q '' connectedComponentIn (q ⁻¹' T) x := by
    intro z hz hzn
    obtain ⟨y, rfl⟩ := hq.surjective z
    have hyD : y ∈ connectedComponentIn (q ⁻¹' T) y := mem_connectedComponentIn hz
    filter_upwards [hopen.image_mem_nhds (eventually_mem_component hloc hyD)] with z' hz' hT hn
    obtain ⟨y', hy', rfl⟩ := hz'
    obtain ⟨y'', hy'', h3⟩ := hn
    obtain ⟨k, hk⟩ := hq.apply_eq_iff_mem_orbit.1 h3
    have hk' : k • y' = y'' := hk
    -- `k` maps the component of `y` to that of `x`
    have h4 : (fun w ↦ k • w) '' connectedComponentIn (q ⁻¹' T) y ⊆
        connectedComponentIn (q ⁻¹' T) y'' := by
      refine (isPreconnected_connectedComponentIn.image _
        (continuous_const_smul k).continuousOn).subset_connectedComponentIn
          ⟨y', hy' hT, hk'⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      have h5 : w ∈ q ⁻¹' T := connectedComponentIn_subset _ _ hw
      change q (k • w) ∈ T
      rw [hq.map_smul]
      exact h5
    rw [← connectedComponentIn_eq hy''] at h4
    exact hzn ⟨k • y, h4 ⟨y, hyD, rfl⟩, hq.map_smul k⟩
  -- so the image is open and closed in the component
  haveI : PreconnectedSpace (connectedComponentIn T (q x)) :=
    Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have hT : ∀ z : connectedComponentIn T (q x), (z : Z) ∈ T := fun z ↦
    connectedComponentIn_subset _ _ z.2
  have h3 : IsClopen {z : connectedComponentIn T (q x) |
      (z : Z) ∈ q '' connectedComponentIn (q ⁻¹' T) x} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro z hz
      filter_upwards [(continuous_subtypeVal.tendsto z).eventually (h2 z (hT z) hz)] with z' hz'
      exact hz' (hT z')
    · rw [isOpen_iff_mem_nhds]
      intro z hz
      filter_upwards [(continuous_subtypeVal.tendsto z).eventually (h1 z hz)] with z' hz'
      exact hz' (hT z')
  have h4 := h3.eq_univ ⟨⟨q x, mem_connectedComponentIn hx⟩, mem_image_of_mem q hxD⟩
  intro z hz
  have h5 : (⟨z, hz⟩ : connectedComponentIn T (q x)) ∈ {z : connectedComponentIn T (q x) |
      (z : Z) ∈ q '' connectedComponentIn (q ⁻¹' T) x} := by
    rw [h4]
    exact mem_univ _
  exact h5

/-- **A component of the preimage is mapped homeomorphically**, if only `1` maps it to itself. -/
theorem exists_homeo_component (hq : IsQuotientCoveringMap q K)
    (hloc : ∀ y ∈ q ⁻¹' T, ∀ᶠ y' in 𝓝 y, y' ∈ q ⁻¹' T → JoinedIn (q ⁻¹' T) y y') {x : E}
    (hx : q x ∈ T) (hfree : ∀ (k : K) (y : E), y ∈ connectedComponentIn (q ⁻¹' T) x →
      k • y ∈ connectedComponentIn (q ⁻¹' T) x → k = 1) :
    ∃ e : connectedComponentIn (q ⁻¹' T) x ≃ₜ connectedComponentIn T (q x),
      ∀ y, (e y : Z) = q y := by
  have himage := image_component hq hloc hx
  have hmem : ∀ y : connectedComponentIn (q ⁻¹' T) x, q y ∈ connectedComponentIn T (q x) :=
    fun y ↦ by
      rw [← himage]
      exact mem_image_of_mem q y.2
  have h : IsHomeomorph fun y : connectedComponentIn (q ⁻¹' T) x ↦
      (⟨q y, hmem y⟩ : connectedComponentIn T (q x)) := by
    refine ⟨(hq.continuous.comp continuous_subtypeVal).subtype_mk _, fun O hO ↦ ?_, ?_, ?_⟩
    · rw [isOpen_iff_mem_nhds]
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
      have hy' : (y : E) ∈ O' := hy
      have h1 := hq.isCoveringMap.isOpenMap.image_mem_nhds
        ((hO'.eventually_mem hy').and (eventually_mem_component hloc y.2))
      have h6 : (Subtype.val ⁻¹' _ : Set (connectedComponentIn T (q x))) ∈ 𝓝 ⟨q y, hmem y⟩ :=
        continuous_subtypeVal.continuousAt.preimage_mem_nhds h1
      filter_upwards [h6] with z hz
      obtain ⟨y', ⟨h2, h3⟩, h4⟩ := hz
      have h5 : q y' ∈ T := by
        rw [h4]
        exact connectedComponentIn_subset _ _ z.2
      exact ⟨⟨y', h3 h5⟩, h2, Subtype.ext h4⟩
    · intro y y' hyy
      have h1 : q y = q y' := congrArg Subtype.val hyy
      obtain ⟨k, hk⟩ := hq.apply_eq_iff_mem_orbit.1 h1
      have hk' : k • (y' : E) = y := hk
      have h2 : k = 1 := hfree k y' y'.2 (by
        rw [hk']
        exact y.2)
      rw [h2, one_smul] at hk'
      exact Subtype.ext hk'.symm
    · intro z
      have h1 : (z : Z) ∈ q '' connectedComponentIn (q ⁻¹' T) x := by
        rw [himage]
        exact z.2
      obtain ⟨y, hy, h2⟩ := h1
      exact ⟨⟨y, hy⟩, Subtype.ext h2⟩
  exact ⟨h.homeomorph _, fun _ ↦ rfl⟩

end Covering

/-! ## 3. The mirrors -/

/-- **The lifts of the mirrors after the exchange.**  The mirrors are the sets `T j` in `W` and the
sets `T' j` in `Y`.  They lie in the common part and correspond to each other.

Near points of `p ⁻¹' T j` can be joined in it (`hloc`), and an element of the kernel of `φ` that
maps a component of it to itself is `1` (`hfree`).  Then the component of a point `x'` of a mirror
`T' j` in `Pull c'` is homeomorphic to a component of `T j` in `E`, and all other mirrors
correspond. -/
theorem exists_mirror_homeo {E W Y N Q J : Type} [TopologicalSpace E] [TopologicalSpace W]
    [TopologicalSpace Y] [Group N] [Group Q] [MulAction N E] {p : E → W} {φ : N →* Q}
    {F : C(E, StepFun Q)} {c : C(W, Cls Q)} {c' : C(Y, Cls Q)} (hp : IsQuotientCoveringMap p N)
    (hφ : Function.Surjective φ) (hF : ∀ (n : N) (e : E), F (n • e) = φ n • F e)
    (hc : ∀ e, c (p e) = proj (F e)) {W₁ : Set W} {Y₁ : Set Y} (h : Y₁ ≃ₜ W₁)
    (hcc : ∀ y : Y₁, c' y = c (h y)) {T : J → Set W} {T' : J → Set Y} (hT : ∀ j, T j ⊆ W₁)
    (hT' : ∀ j, T' j ⊆ Y₁) (hTT : ∀ (j : J) (y : Y₁), (y : Y) ∈ T' j ↔ (h y : W) ∈ T j) {j : J}
    (hloc : ∀ y ∈ p ⁻¹' T j, ∀ᶠ y' in 𝓝 y, y' ∈ p ⁻¹' T j → JoinedIn (p ⁻¹' T j) y y')
    (hfree : ∀ (n : N) (x y : E), φ n = 1 → y ∈ connectedComponentIn (p ⁻¹' T j) x →
      n • y ∈ connectedComponentIn (p ⁻¹' T j) x → n = 1)
    (s : Finset J) {x' : Pull c'} (hx' : x'.down ∈ T' j) :
    ∃ x : E, p x ∈ T j ∧ Nonempty
      ({z : Pull c' | z ∈ connectedComponentIn (Pull.down ⁻¹' T' j) x' ∧ ∀ i ∈ s, z.down ∈ T' i} ≃ₜ
        {z : E | z ∈ connectedComponentIn (p ⁻¹' T j) x ∧ ∀ i ∈ s, p z ∈ T i}) := by
  have hq := Pull.isQuotientCoveringMap_lift hp hφ hF hc
  -- the mirror in the two coverings
  have hsub : (Pull.down : Pull c' → Y) ⁻¹' T' j ⊆ Pull.down ⁻¹' Y₁ := fun _ hz ↦ hT' j hz
  have hsub' : (Pull.down : Pull c → W) ⁻¹' T j ⊆ Pull.down ⁻¹' W₁ := fun _ hz ↦ hT j hz
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : (Pull.down : Pull c' → Y) ⁻¹' T' j ≃ₜ (Pull.down : Pull c → W) ⁻¹' T j,
      ∀ z, (e₁ z).1.down = h ⟨z.1.down, hT' j z.2⟩ :=
    ⟨restrictHomeo (Pull.transfer h hcc) hsub hsub' fun z ↦ hTT j ⟨z.1.down, z.2⟩, fun _ ↦ rfl⟩
  obtain ⟨x, hx⟩ := hq.surjective (e₁ ⟨x', hx'⟩).1
  have hxT : p x ∈ T j := by
    have h1 : p x = (e₁ ⟨x', hx'⟩).1.down := congrArg Pull.down hx
    rw [h1]
    exact (e₁ ⟨x', hx'⟩).2
  -- the component in `E` and in `Pull c`
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : connectedComponentIn (p ⁻¹' T j) x ≃ₜ
      connectedComponentIn ((Pull.down : Pull c → W) ⁻¹' T j) (e₁ ⟨x', hx'⟩).1,
        ∀ y, (e₂ y : Pull c) = Pull.lift p F hc y := by
    rw [← hx]
    exact exists_homeo_component hq (T := Pull.down ⁻¹' T j) (x := x) hloc hxT
      fun k y hy hky ↦ Subtype.ext (hfree k x y (MonoidHom.mem_ker.1 k.2) hy hky)
  -- both are cut with the other mirrors
  have f₁ : {z : Pull c' | z ∈ connectedComponentIn (Pull.down ⁻¹' T' j) x' ∧
      ∀ i ∈ s, z.down ∈ T' i} ≃ₜ {z : Pull c | z ∈ connectedComponentIn (Pull.down ⁻¹' T j)
        (e₁ ⟨x', hx'⟩).1 ∧ ∀ i ∈ s, z.down ∈ T i} := by
    refine restrictHomeo e₁ (fun z hz ↦ connectedComponentIn_subset _ _ hz.1)
      (fun z hz ↦ connectedComponentIn_subset _ _ hz.1) fun z ↦ ?_
    have h1 := mem_connectedComponentIn_iff_of_homeo e₁ ⟨x', hx'⟩ z
    have h2 : ∀ i, z.1.down ∈ T' i ↔ (e₁ z).1.down ∈ T i := fun i ↦ by
      rw [he₁]
      exact hTT i ⟨z.1.down, hT' j z.2⟩
    exact ⟨fun hz ↦ ⟨h1.1 hz.1, fun i hi ↦ (h2 i).1 (hz.2 i hi)⟩,
      fun hz ↦ ⟨h1.2 hz.1, fun i hi ↦ (h2 i).2 (hz.2 i hi)⟩⟩
  have f₂ : {z : E | z ∈ connectedComponentIn (p ⁻¹' T j) x ∧ ∀ i ∈ s, p z ∈ T i} ≃ₜ
      {z : Pull c | z ∈ connectedComponentIn (Pull.down ⁻¹' T j) (e₁ ⟨x', hx'⟩).1 ∧
        ∀ i ∈ s, z.down ∈ T i} := by
    refine restrictHomeo e₂ (fun z hz ↦ hz.1) (fun z hz ↦ hz.1) fun z ↦ ?_
    have h1 : (e₂ z).1.down = p z := congrArg Pull.down (he₂ z)
    have h2 : ∀ i, p z ∈ T i ↔ (e₂ z).1.down ∈ T i := fun i ↦ by rw [h1]
    exact ⟨fun hz ↦ ⟨(e₂ z).2, fun i hi ↦ (h2 i).1 (hz.2 i hi)⟩,
      fun hz ↦ ⟨z.2, fun i hi ↦ (h2 i).2 (hz.2 i hi)⟩⟩
  exact ⟨x, hxT, ⟨f₁.trans f₂.symm⟩⟩

end

end AsphericalHopfQuestion.Aspherical
