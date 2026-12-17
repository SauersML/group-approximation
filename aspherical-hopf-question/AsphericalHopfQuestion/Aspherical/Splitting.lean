/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Shear
public import AsphericalHopfQuestion.Aspherical.Slices

/-!
# The complement of the intersection of two contractible sets

A compact space `K` is *split* (`IsSplit K`) if it is homeomorphic to `B₁ ∩ B₂` for compact subsets
`B₁`, `B₂` of a finite dimensional space such that `B₁`, `B₂` and `B₁ ∪ B₂` are contractible.

* `inclIso_compl_of_isSplit`: **if `K ⊆ E` is split and `a ∈ K`, then the inclusion
  `E ∖ K → E ∖ {a}` is an isomorphism on homology in every positive degree.**

So `E ∖ K` has the homology of the complement of a point.  Nothing is asked of the way in which `K`
lies in `E`, there is no triangulation, and no duality is used.

A split space is acyclic in Čech cohomology.  For finite complexes this is the usual meaning, but a
split space need not be path connected: the graph of `sin (1 / |x|)` together with the segment
`{0} × [-1, 1]` is split.  Conversely a nonempty acyclic finite complex `K` is split: take the two
cones over `K`, their union is a simply connected acyclic complex.  Other spaces can be split too,
for example the infinite cyclic covering of certain finite complexes, with its two ends added as
points.

The proof.  `B₁` and `B₂` are moved into `E × W` such that `B₁ ∩ B₂` becomes `K × {0}`.  Put
`F = E × W`, and let `b = (a, 0)`.  By `Shear.lean` the complements of `B₁ × {b}`, `B₂ × {b}` and
`(B₁ ∪ B₂) × {b}` in `F × F` have the homology of the complement of a point.  By Mayer-Vietoris so
has the complement of `(B₁ ∩ B₂) × {b}`.  This is `K × {0}` in `E × V` for a space `V`, and the
desuspension of `Slices.lean` leads back to `E`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory CategoryTheory.Limits Topology
open AsphericalHopfQuestion.Construction

noncomputable section

/-! ## 1. Mayer-Vietoris -/

/-- The complement of `(B₁ ∩ B₂) × {b}` in `F × F`. -/
theorem inclIso_compl_inter_prod {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {B₁ B₂ : Set F} (h₁ : IsCompact B₁) (h₂ : IsCompact B₂)
    (c₁ : ContractibleSpace B₁) (c₂ : ContractibleSpace B₂) (c₃ : ContractibleSpace ↥(B₁ ∪ B₂))
    {b : F} (hb₁ : b ∈ B₁) (hb₂ : b ∈ B₂) (j : ℕ) :
    InclIso (j + 1) (((B₁ ∩ B₂) ×ˢ ({b} : Set F))ᶜ : Set (F × F))
      (({b} : Set F) ×ˢ ({b} : Set F))ᶜ := by
  have hinter : ((B₁ ×ˢ ({b} : Set F))ᶜ ∩ (B₂ ×ˢ ({b} : Set F))ᶜ : Set (F × F))
      = ((B₁ ∪ B₂) ×ˢ ({b} : Set F))ᶜ := by
    rw [← Set.compl_union, ← Set.union_prod]
  have hunion : ((B₁ ×ˢ ({b} : Set F))ᶜ ∪ (B₂ ×ˢ ({b} : Set F))ᶜ : Set (F × F))
      = ((B₁ ∩ B₂) ×ˢ ({b} : Set F))ᶜ := by
    rw [← Set.compl_inter, ← Set.inter_prod]
  have h := InclIso.union (i := j) (h₁.isClosed.prod isClosed_singleton).isOpen_compl
    (h₂.isClosed.prod isClosed_singleton).isOpen_compl
    (isClosed_singleton.prod isClosed_singleton).isOpen_compl
    (inclIso_compl_prod_singleton (j + 1) h₁ hb₁) (inclIso_compl_prod_singleton (j + 1) h₂ hb₂)
    (by rw [hinter]; exact inclIso_compl_prod_singleton (j + 1) (h₁.union h₂) (Or.inl hb₁))
    (by rw [hinter]; exact inclIso_compl_prod_singleton j (h₁.union h₂) (Or.inl hb₁))
  rwa [hunion] at h

/-! ## 2. Sets in `E × W` that meet in `K × {0}` -/

section Regroup

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- `(x, (w, (y, u))) ↦ ((x, w), (y + a, u))`. -/
def regroup (W : Type) [NormedAddCommGroup W] (a : E) :
    E × (W × (E × W)) ≃ₜ (E × W) × (E × W) where
  toFun p := ((p.1, p.2.1), (p.2.2.1 + a, p.2.2.2))
  invFun q := (q.1.1, (q.1.2, (q.2.1 - a, q.2.2)))
  left_inv _ := Prod.ext rfl (Prod.ext rfl (Prod.ext (add_sub_cancel_right _ _) rfl))
  right_inv _ := Prod.ext rfl (Prod.ext (sub_add_cancel _ _) rfl)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

omit [NormedSpace ℝ E] [NormedSpace ℝ W] in
theorem mem_regroup (a : E) (B : Set E) (p : E × (W × (E × W))) :
    p ∈ (B ×ˢ ({0} : Set (W × (E × W))))ᶜ ↔
      regroup W a p ∈ ((B ×ˢ ({0} : Set W)) ×ˢ ({(a, 0)} : Set (E × W)))ᶜ := by
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · have h₂ : p.2 = 0 := h.2
    refine ⟨⟨h.1, ?_⟩, ?_⟩
    · show p.2.1 = 0
      rw [h₂]
      rfl
    · show (p.2.2.1 + a, p.2.2.2) = (a, (0 : W))
      rw [h₂]
      exact Prod.ext (zero_add a) rfl
  · have h₁ : p.2.1 = 0 := h.1.2
    have h₂ : (p.2.2.1 + a, p.2.2.2) = (a, (0 : W)) := h.2
    have h₄ : p.2.2.1 + a = a := (Prod.ext_iff.1 h₂).1
    have h₃ : p.2.2.1 = 0 := add_eq_right.1 h₄
    exact ⟨h.1.1, Prod.ext h₁ (Prod.ext h₃ ((Prod.ext_iff.1 h₂).2))⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]

theorem inclIso_compl_of_halves {B₁ B₂ : Set (E × W)} (h₁ : IsCompact B₁) (h₂ : IsCompact B₂)
    (c₁ : ContractibleSpace B₁) (c₂ : ContractibleSpace B₂) (c₃ : ContractibleSpace ↥(B₁ ∪ B₂))
    {K : Set E} (hK : B₁ ∩ B₂ = K ×ˢ ({0} : Set W)) {a : E} (ha : a ∈ K) {i : ℕ} (hi : 1 ≤ i) :
    InclIso i Kᶜ ({a} : Set E)ᶜ := by
  have hKc : IsClosed K := by
    have e : K = (fun x : E => ((x, 0) : E × W)) ⁻¹' (B₁ ∩ B₂) := by
      rw [hK]
      exact Set.ext fun x => ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩
    rw [e]
    exact (h₁.isClosed.inter h₂.isClosed).preimage (continuous_id.prodMk continuous_const)
  have hb : ((a, 0) : E × W) ∈ B₁ ∩ B₂ := by
    rw [hK]
    exact ⟨ha, rfl⟩
  refine InclIso.of_slice (V := W × (E × W)) hKc isClosed_singleton
    (Set.singleton_subset_iff.2 ha) hi ?_
  obtain ⟨j, hj⟩ : ∃ j, i + Module.finrank ℝ (W × (E × W)) = j + 1 :=
    ⟨i + Module.finrank ℝ (W × (E × W)) - 1, by omega⟩
  rw [hj]
  refine InclIso.of_homeo (regroup W a) (mem_regroup a K) (mem_regroup a {a}) ?_
  have h := inclIso_compl_inter_prod h₁ h₂ c₁ c₂ c₃ hb.1 hb.2 j
  have hP : ((({(a, 0)} : Set (E × W)) ×ˢ ({(a, 0)} : Set (E × W)))ᶜ : Set ((E × W) × (E × W)))
      = ((({a} : Set E) ×ˢ ({0} : Set W)) ×ˢ ({(a, 0)} : Set (E × W)))ᶜ :=
    congrArg (fun T : Set (E × W) => (T ×ˢ ({(a, 0)} : Set (E × W)))ᶜ)
      Set.singleton_prod_singleton.symm
  rwa [hK, hP] at h

end Regroup

/-! ## 3. Split spaces -/

/-- `K` is homeomorphic to `B₁ ∩ B₂`, where `B₁`, `B₂` and `B₁ ∪ B₂` are contractible compact sets
in a finite dimensional space. -/
def IsSplit (K : Type) [TopologicalSpace K] : Prop :=
  ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G) (_ : FiniteDimensional ℝ G)
    (B₁ B₂ : Set G), IsCompact B₁ ∧ IsCompact B₂ ∧ ContractibleSpace B₁ ∧ ContractibleSpace B₂ ∧
      ContractibleSpace ↥(B₁ ∪ B₂) ∧ Nonempty (↥(B₁ ∩ B₂) ≃ₜ K)

theorem IsSplit.of_homeomorph {K L : Type} [TopologicalSpace K] [TopologicalSpace L] (e : K ≃ₜ L)
    (h : IsSplit K) : IsSplit L := by
  obtain ⟨G, i₁, i₂, i₃, B₁, B₂, h₁, h₂, c₁, c₂, c₃, ⟨φ⟩⟩ := h
  exact ⟨G, i₁, i₂, i₃, B₁, B₂, h₁, h₂, c₁, c₂, c₃, ⟨φ.trans e⟩⟩

/-- The image of a contractible compact set under an injective continuous map. -/
theorem contractibleSpace_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} (hf : Continuous f) (hi : Function.Injective f) {B : Set X} (hB : IsCompact B)
    (c : ContractibleSpace B) : ContractibleSpace ↥(f '' B) := by
  haveI : CompactSpace B := isCompact_iff_compactSpace.1 hB
  have he : IsClosedEmbedding fun x : B => f x :=
    (hf.comp continuous_subtypeVal).isClosedEmbedding (hi.comp Subtype.val_injective)
  have e : B ≃ₜ ↥(f '' B) :=
    he.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr (Set.image_eq_range f B).symm)
  exact e.symm.contractibleSpace

/-- **The complement of a split set** in a finite dimensional space `E` has the homology of the
complement of a point. -/
theorem inclIso_compl_of_isSplit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsSplit K) {a : E} (ha : a ∈ K) {i : ℕ}
    (hi : 1 ≤ i) : InclIso i Kᶜ ({a} : Set E)ᶜ := by
  obtain ⟨G, _, _, _, B₁, B₂, h₁, h₂, c₁, c₂, c₃, ⟨e⟩⟩ := hK
  have h₀ : IsCompact (B₁ ∩ B₂) := h₁.inter h₂
  have hne : (B₁ ∩ B₂).Nonempty := ⟨e.symm ⟨a, ha⟩, (e.symm ⟨a, ha⟩).2⟩
  haveI : TietzeExtension.{0, 0} E := TietzeExtension.of_tvs ℝ
  obtain ⟨f, hf⟩ := ContinuousMap.exists_extension h₀.isClosed.isClosedEmbedding_subtypeVal
    (⟨fun x => (e x : E), continuous_subtypeVal.comp e.continuous⟩ : C(↥(B₁ ∩ B₂), E))
  have hfe : ∀ (x : G) (hx : x ∈ B₁ ∩ B₂), f x = e ⟨x, hx⟩ := fun x hx =>
    congrArg (fun g : C(↥(B₁ ∩ B₂), E) => g ⟨x, hx⟩) hf
  -- the distance from `B₁ ∩ B₂` separates the other points
  let d : G → ℝ := fun g => Metric.infDist g (B₁ ∩ B₂)
  have hd : ∀ g, d g = 0 ↔ g ∈ B₁ ∩ B₂ := fun g =>
    (h₀.isClosed.mem_iff_infDist_zero hne).symm
  have dc : Continuous d := Metric.continuous_infDist_pt _
  let θ : G → E × (ℝ × G) := fun g => (f g, (d g, d g • g))
  have θc : Continuous θ := f.continuous.prodMk (dc.prodMk (dc.smul continuous_id))
  have θi : Function.Injective θ := by
    intro g g' h
    have e₁ : f g = f g' := (Prod.ext_iff.1 h).1
    have e₂ : d g = d g' := congrArg (fun p : E × (ℝ × G) => p.2.1) h
    have e₃ : d g • g = d g' • g' := congrArg (fun p : E × (ℝ × G) => p.2.2) h
    by_cases h₃ : d g = 0
    · have m := (hd g).1 h₃
      have m' := (hd g').1 (e₂.symm.trans h₃)
      rw [hfe g m, hfe g' m'] at e₁
      exact congrArg Subtype.val (e.injective (Subtype.ext e₁))
    · rw [← e₂] at e₃
      have h₄ := congrArg (fun x : G => (d g)⁻¹ • x) e₃
      simpa only [inv_smul_smul₀ h₃] using h₄
  have hinter : θ '' B₁ ∩ θ '' B₂ = K ×ˢ ({0} : Set (ℝ × G)) := by
    rw [← Set.image_inter θi]
    ext p
    constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨?_, ?_⟩
      · show f g ∈ K
        rw [hfe g hg]
        exact (e ⟨g, hg⟩).2
      · show (d g, d g • g) = (0 : ℝ × G)
        rw [(hd g).2 hg, zero_smul]
        rfl
    · rintro ⟨hp, hp'⟩
      have hx := (e.symm ⟨p.1, hp⟩).2
      refine ⟨e.symm ⟨p.1, hp⟩, hx, Prod.ext ?_ ?_⟩
      · show f (e.symm ⟨p.1, hp⟩ : G) = p.1
        rw [hfe _ hx]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨p.1, hp⟩)
      · show (d (e.symm ⟨p.1, hp⟩ : G), d (e.symm ⟨p.1, hp⟩ : G) • (e.symm ⟨p.1, hp⟩ : G)) = p.2
        rw [(hd _).2 hx, zero_smul]
        exact (show p.2 = 0 from hp').symm
  refine inclIso_compl_of_halves (W := ℝ × G) (h₁.image θc) (h₂.image θc)
    (contractibleSpace_image θc θi h₁ c₁) (contractibleSpace_image θc θi h₂ c₂) ?_ hinter ha hi
  rw [← Set.image_union]
  exact contractibleSpace_image θc θi (h₁.union h₂) c₃

end

end AsphericalHopfQuestion.Aspherical
