/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.CoverOfSubgroup
public import AsphericalHopfQuestion.ManifoldDegree.CoversOnce
public import AsphericalHopfQuestion.ManifoldDegree.TopCut

/-!
# A map that covers an open set once is onto on the fundamental group

* `surjective_map_of_coversOnce`: let `f : M → N` be a map between closed connected topological manifolds
  of the same dimension `n ≥ 2`, and suppose that `H_n(M; ℤ)` is not zero.  If every point of some
  nonempty open set of `N` has exactly one preimage, then `f` is onto on the fundamental group, at every
  base point.

The proof.  Let `H` be the image of `π₁(M)`, and suppose that it is not all of `π₁(N)`.  The map lifts to
the covering space of `H`.  Over a point `u` of the open set there is a point that the lift hits exactly
once, and there is another point that it misses.  So the image of a class of `M` is locally zero at the
second point.  The covering space is connected, hence the image is locally zero at the first point too.
There the lift is one to one, so the class itself is locally zero, and it is zero.

This is a special case of the classical fact that a map of degree one is onto on the fundamental group.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory CategoryTheory.Limits Set Topology
open AsphericalHopfQuestion.Construction AsphericalHopfQuestion.ManifoldDegree

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## 1. Balls -/

/-- A space with balls is semilocally simply connected: a ball is contractible. -/
theorem semilocallySimplyConnected_of_hasBalls {N : Type} [TopologicalSpace N] (hN : HasBalls E N) :
    SemilocallySimplyConnected N := by
  intro y
  obtain ⟨p, V, h, hy, -⟩ := hN y univ isOpen_univ (mem_univ y)
  refine ⟨V, h.isOpen.mem_nhds hy, fun q hq ↦ ?_⟩
  let e : ↥V ≃ₜ ↥(p '' V) :=
    h.emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (range_domRestrict p V))
  haveI : ContractibleSpace ↥(p '' V) := h.convex.contractibleSpace ⟨p y, mem_image_of_mem p hy⟩
  haveI : ContractibleSpace ↥V := e.contractibleSpace
  let q' : Path (⟨y, hy⟩ : ↥V) ⟨y, hy⟩ :=
    ⟨⟨fun t ↦ ⟨q t, hq t⟩, q.continuous.subtype_mk hq⟩, Subtype.ext q.source, Subtype.ext q.target⟩
  exact (SimplyConnectedSpace.paths_homotopic q' (Path.refl _)).map ⟨Subtype.val, continuous_subtypeVal⟩

/-- A space that is locally homeomorphic to a space with balls has balls. -/
theorem hasBalls_of_isLocalHomeomorph {Z N : Type} [TopologicalSpace Z] [TopologicalSpace N]
    {q : C(Z, N)} (hq : IsLocalHomeomorph q) (hN : HasBalls E N) : HasBalls E Z := by
  intro z O hO hz
  obtain ⟨φ, hzφ, hφ⟩ := hq z
  have hO' : IsOpen (φ.source ∩ O) := φ.open_source.inter hO
  have hinj : InjOn q (φ.source ∩ O) := by
    rw [hφ]
    exact φ.injOn.mono inter_subset_left
  obtain ⟨p, V, hV, hzV, hsub⟩ := hN (q z) (q '' (φ.source ∩ O)) (hq.isOpenMap _ hO')
    (mem_image_of_mem q ⟨hzφ, hz⟩)
  have hV' : IsOpen ((φ.source ∩ O) ∩ q ⁻¹' V) := hO'.inter (hV.isOpen.preimage q.continuous)
  have himage : q '' ((φ.source ∩ O) ∩ q ⁻¹' V) = V := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · intro hy
      obtain ⟨x, hx, rfl⟩ := hsub hy
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  refine ⟨p.comp q, (φ.source ∩ O) ∩ q ⁻¹' V, ⟨hV', ?_, ?_⟩, ⟨⟨hzφ, hz⟩, hzV⟩,
    fun x hx ↦ hx.1.2⟩
  · -- on this set the map is `q`, followed by the ball map of `V`
    let g : ↥((φ.source ∩ O) ∩ q ⁻¹' V) → ↥V := fun x ↦ ⟨q x.1, x.2.2⟩
    have hg : IsOpenEmbedding g := by
      refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
      · exact (q.continuous.comp continuous_subtypeVal).subtype_mk _
      · intro x x' hxx
        exact Subtype.ext (hinj x.2.1 x'.2.1 (congrArg Subtype.val hxx))
      · exact (hq.isOpenMap.comp hV'.isOpenMap_subtypeVal).subtype_mk _
    exact hV.emb.comp hg
  · have h1 : (p.comp q) '' ((φ.source ∩ O) ∩ q ⁻¹' V) = p '' V := by
      conv_rhs => rw [← himage]
      exact image_comp p q _
    rw [h1]
    exact hV.convex

/-! ## 2. A class whose support misses a point -/

/-- If the map `F` misses the ball `V`, then the image of every class is locally zero in `V`. -/
theorem loc_eq_zero_of_forall_notMem {M N : Type} [TopologicalSpace M] [TopologicalSpace N] [T1Space N]
    {F : C(M, N)} {V : Set N} (hV : IsOpen V) {y : N} (hy : y ∈ V) (hF : ∀ m, F m ∉ V) {k : ℕ}
    (hk : 1 ≤ k) (a : Homology (k + 1) M) :
    (loc k hV hy).hom ((homologyMap (k + 1) F).hom a) = 0 := by
  have h₁ : MapsTo F (univ : Set M) ({y}ᶜ : Set N) := by
    intro m _ hm
    have hm' : F m = y := hm
    exact hF m (hm' ▸ hy)
  have h₂ : MapsTo F (∅ : Set M) V := fun x hm ↦ absurd hm (notMem_empty x)
  have hcov : ({y}ᶜ : Set N) ∪ V = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    by_cases hz : z = y
    · exact Or.inr (hz ▸ hy)
    · exact Or.inl hz
  haveI : IsEmpty ↥((univ : Set M) ∩ ∅) := ⟨fun x ↦ notMem_empty _ x.2.2⟩
  haveI := ModuleCat.subsingleton_of_isZero
    (isZero_homology_of_isEmpty (X := ↥((univ : Set M) ∩ ∅)) hk)
  have e := congrArg (fun m ↦ m.hom a)
    (bd_natural k F isOpen_univ isOpen_empty (union_empty (univ : Set M)) isOpen_compl_singleton hV
      hcov h₁ h₂)
  have e' : (bd k isOpen_univ isOpen_empty (union_empty (univ : Set M))).hom a = 0 :=
    Subsingleton.elim _ _
  exact e.trans ((congrArg (fun x ↦ (setMap k F (h₁.inter_inter h₂)).hom x) e').trans (map_zero _))

/-! ## 3. The sheet of a lift -/

/-- Let `F` be a lift of `f` to a covering `q`, and let `f` cover the open set `U` once.  Then `F` covers
once some open set around each of its points over `U`. -/
theorem exists_coversOnce_lift {M N Z : Type} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace Z] {f : C(M, N)} {q : C(Z, N)} {F : C(M, Z)} (hq : IsLocalHomeomorph q)
    (hF : ∀ m, q (F m) = f m) {U : Set N} (hU : IsOpen U) (hf : CoversOnce f U) {m : M}
    (hm : f m ∈ U) : ∃ S : Set Z, IsOpen S ∧ F m ∈ S ∧ CoversOnce F S := by
  obtain ⟨g, hfg, hgf⟩ := hf
  obtain ⟨φ, hmφ, hφ⟩ := hq (F m)
  have hinj : InjOn q φ.source := by
    rw [hφ]
    exact φ.injOn
  have hqU : IsOpen (q ⁻¹' U) := hU.preimage q.continuous
  let ρ : C(↥(q ⁻¹' U), M) :=
    g.comp ⟨fun s ↦ ⟨q s.1, s.2⟩, (q.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  have hρ : ∀ (x : M) (hx : F x ∈ q ⁻¹' U), ρ ⟨F x, hx⟩ = x := by
    intro x hx
    have hx' : f x ∈ U := by
      rw [← hF x]
      exact hx
    have h1 : (⟨q (F x), hx⟩ : ↥U) = ⟨f x, hx'⟩ := Subtype.ext (hF x)
    exact (congrArg g h1).trans (hgf x hx')
  have hS : IsOpen (Subtype.val '' {s : ↥(q ⁻¹' U) | F (ρ s) ∈ φ.source}) :=
    hqU.isOpenMap_subtypeVal _ (φ.open_source.preimage (F.continuous.comp ρ.continuous))
  have hmU : F m ∈ q ⁻¹' U := by
    show q (F m) ∈ U
    rw [hF m]
    exact hm
  refine ⟨φ.source ∩ Subtype.val '' {s : ↥(q ⁻¹' U) | F (ρ s) ∈ φ.source},
    φ.open_source.inter hS, ⟨hmφ, ⟨F m, hmU⟩, ?_, rfl⟩, ?_⟩
  · show F (ρ ⟨F m, hmU⟩) ∈ φ.source
    rw [hρ m hmU]
    exact hmφ
  · have hsub : φ.source ∩ Subtype.val '' {s : ↥(q ⁻¹' U) | F (ρ s) ∈ φ.source} ⊆ q ⁻¹' U := by
      rintro _ ⟨-, s, -, rfl⟩
      exact s.2
    refine ⟨ρ.comp ⟨inclusion hsub, continuous_inclusion hsub⟩, ?_, fun x hx ↦ hρ x (hsub hx)⟩
    rintro ⟨_, h1, s, h2, rfl⟩
    have h3 : q (F (ρ s)) = q s.1 := (hF (ρ s)).trans (hfg ⟨q s.1, s.2⟩)
    exact hinj h2 h1 h3

/-! ## 4. The theorem -/

/-- The theorem for spaces with balls. -/
theorem surjective_map_of_coversOnce_of_hasBalls [FiniteDimensional ℝ E] {k : ℕ} (hk : 1 ≤ k)
    (hE : Module.finrank ℝ E = k + 1) {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [CompactSpace M] [PathConnectedSpace M] [LocallyPathConnectedSpace M] [T2Space N]
    [PathConnectedSpace N] [LocallyPathConnectedSpace N] (hM : HasBalls E M) (hN : HasBalls E N)
    (htop : ¬ IsZero (Homology (k + 1) M)) {f : C(M, N)} {U : Set N} (hU : IsOpen U)
    (hne : U.Nonempty) (hf : CoversOnce f U) (x : M) :
    Function.Surjective (FundamentalGroup.map f x) := by
  by_contra hsurj
  have hH : (FundamentalGroup.map f x).range ≠ ⊤ := fun h ↦ hsurj (MonoidHom.range_eq_top.1 h)
  -- the covering space of the image, and the lift
  obtain ⟨D⟩ := exists_frame (semilocallySimplyConnected_of_hasBalls hN) (f x)
  obtain ⟨F, hF, -⟩ := PathFrame.exists_lift f x D (FundamentalGroup.map f x).range fun p ↦
    ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p), rfl⟩
  haveI := D.t2Space (FundamentalGroup.map f x).range
  haveI := D.pathConnectedSpace (FundamentalGroup.map f x).range
  have hq : IsLocalHomeomorph (D.proj (FundamentalGroup.map f x).range) :=
    (D.isCoveringMap (FundamentalGroup.map f x).range).isLocalHomeomorph
  have hZ : HasBalls E (D.Cover (FundamentalGroup.map f x).range) :=
    hasBalls_of_isLocalHomeomorph hq hN
  -- a point of the open set, and its preimage
  obtain ⟨u, hu⟩ := hne
  obtain ⟨m, hm, huniq⟩ : ∃ m, f m = u ∧ ∀ m', f m' = u → m' = m := by
    obtain ⟨g, hfg, hgf⟩ := hf
    refine ⟨g ⟨u, hu⟩, hfg ⟨u, hu⟩, fun m' hm' ↦ ?_⟩
    subst hm'
    exact (hgf m' hu).symm
  have hmU : f m ∈ U := by
    rw [hm]
    exact hu
  -- another point over it, which the lift misses
  obtain ⟨e₂, he₂, hne₂⟩ := D.exists_other_point (FundamentalGroup.map f x).range hH (F m)
  have hmiss : e₂ ∈ (range F)ᶜ := by
    rintro ⟨m', rfl⟩
    have h1 : f m' = u := (hF m').symm.trans (he₂.trans ((hF m).trans hm))
    exact hne₂ (congrArg F (huniq m' h1))
  obtain ⟨p₂, V₂, hV₂, heV₂, hsub₂⟩ := hZ e₂ (range F)ᶜ
    (isCompact_range F.continuous).isClosed.isOpen_compl hmiss
  -- near `F m` the lift covers a ball once
  obtain ⟨S, hS, hmS, hcS⟩ := exists_coversOnce_lift hq hF hU hf hmU
  obtain ⟨p₁, V₁, hV₁, heV₁, hsub₁⟩ := hZ (F m) S hS hmS
  have hc₁ := hcS.mono hsub₁
  obtain ⟨φ, hφ, eφ⟩ := hV₁.exists_loc_comp hc₁ hk heV₁
  -- so every class of `M` is zero
  refine htop (isZero_of_forall_eq_zero fun a ↦ ?_)
  have h₂ : (loc k hV₂.isOpen heV₂).hom ((homologyMap (k + 1) F).hom a) = 0 :=
    loc_eq_zero_of_forall_notMem hV₂.isOpen heV₂ (fun m' h ↦ hsub₂ h (mem_range_self m')) hk a
  have h₁ : (loc k hV₁.isOpen heV₁).hom ((homologyMap (k + 1) F).hom a) = 0 :=
    (alike_all hZ hk hV₂ hV₁ heV₂ heV₁).eq_zero h₂
  refine eq_zero_of_loc_eq_zero hM hk hE (hV₁.comap hc₁) (show m ∈ F ⁻¹' V₁ from heV₁) ?_
  have hinj := ((ConcreteCategory.isIso_iff_bijective φ).1 hφ).1
  have e₁ := congrArg (fun m ↦ m.hom a) eφ
  exact hinj ((e₁.symm.trans h₁).trans (map_zero φ.hom).symm)

/-- **A map between closed connected manifolds of dimension `n ≥ 2` that covers some nonempty open set
exactly once is onto on the fundamental group, if `H_n(M; ℤ)` is not zero.** -/
theorem surjective_map_of_coversOnce {n : ℕ} (hn : 2 ≤ n) {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space N] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] (htop : ¬ IsZero (Homology n M)) {f : C(M, N)}
    {U : Set N} (hU : IsOpen U) (hne : U.Nonempty) (hf : ∀ y ∈ U, ∃! x, f x = y) (x : M) :
    Function.Surjective (FundamentalGroup.map f x) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  haveI : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (k + 1))) M
  haveI : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (k + 1))) N
  haveI : PathConnectedSpace M := .of_locallyPathConnectedSpace
  haveI : PathConnectedSpace N := .of_locallyPathConnectedSpace
  exact surjective_map_of_coversOnce_of_hasBalls (by omega) finrank_euclideanSpace_fin
    (hasBalls_of_chartedSpace (EuclideanSpace ℝ (Fin (k + 1))) M)
    (hasBalls_of_chartedSpace (EuclideanSpace ℝ (Fin (k + 1))) N) htop hU hne
    (coversOnce_of_existsUnique hf) x

end

end AsphericalHopfQuestion.Aspherical
