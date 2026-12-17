/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.ManifoldDegree.CompactSupport

/-!
# A top class of a compact connected manifold is determined near one point

Let `M` be a compact connected Hausdorff space in which every point has small open neighbourhoods
`V` that a map `p : M → E` takes homeomorphically onto a convex open set of a real vector space `E`
of dimension `k + 1 ≥ 2`. We call such `V` *balls* (`IsBall`), and the condition on `M` is
`HasBalls`.

For a point `y` of a ball `V` the *local class* of `a ∈ H_{k+1}(M; ℤ)` is its image under the
boundary map of Mayer-Vietoris for `M = (M ∖ {y}) ∪ V`, an element of `H_k(V ∖ {y}) ≅ ℤ` (`loc`).
No relative homology and no orientation is used.

* `alike_all`: the maps `loc` at any two points, for any two balls, differ by an isomorphism of the
  targets.
* `eq_zero_of_loc_eq_zero`: if the local class of `a` is zero at one point, then `a = 0`.

The second statement is contained in Hatcher, *Algebraic Topology*, Theorem 3.26 (a) and (b), in
another form. If the local class is zero at one point, then by the first statement at all points.
So every point has a compact neighbourhood `C` in a ball such that `a` comes from `M ∖ C`. Finitely
many `C` cover `M`, and by Mayer-Vietoris `a` comes from the complement of their union, which is
empty. Each step uses that `H_{k+1}(M ∖ D) → H_{k+1}(M)` is injective for a compact `D` inside a
ball, because an open subset of `E` has no homology in degree `k + 1` if its complement is compact.

No human expert has reviewed this.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Topology

namespace AsphericalHopfQuestion.ManifoldDegree

open AsphericalHopfQuestion.Construction

noncomputable section

/-! ## 1. Classes that come from a subset -/

section Comes

variable {X : Type} [TopologicalSpace X]

theorem setIncl_valMap_apply (i : ℕ) {S T : Set X} (h : S ⊆ T) (x : Homology i S) :
    (homologyMap i (valMap T)).hom ((setIncl i h).hom x) = (homologyMap i (valMap S)).hom x := by
  have e : setIncl i h ≫ homologyMap i (valMap T) = homologyMap i (valMap S) :=
    (homologyMap_comp i (restrictMap (.id X) (mapsTo_id_of_subset h)) (valMap T)).symm.trans
      (congrArg (homologyMap i) (ContinuousMap.ext fun _ ↦ rfl))
  exact congrArg (fun m ↦ m.hom x) e

theorem isIso_valMap (i : ℕ) {W : Set X} (hW : W = Set.univ) :
    IsIso (homologyMap i (valMap W)) :=
  isIso_homologyMap_val i hW

/-- The class `a` of `X` comes from the subset `S`. -/
def Comes {i : ℕ} (a : Homology i X) (S : Set X) : Prop :=
  ∃ b : Homology i S, (homologyMap i (valMap S)).hom b = a

theorem comes_univ {i : ℕ} (a : Homology i X) : Comes a (Set.univ : Set X) :=
  ((ConcreteCategory.isIso_iff_bijective (homologyMap i (valMap (Set.univ : Set X)))).1
    (isIso_valMap i rfl)).2 a

theorem Comes.eq_zero {i : ℕ} (hi : 1 ≤ i) {a : Homology i X} (h : Comes a (∅ : Set X)) :
    a = 0 := by
  obtain ⟨b, hb⟩ := h
  haveI := ModuleCat.subsingleton_of_isZero (isZero_homology_of_isEmpty (X := (∅ : Set X)) hi)
  rw [← hb, Subsingleton.elim b 0, map_zero]

/-- If `X = S ∪ V` and `S ∩ V` has no homology in degree `i`, then `H_i(S) → H_i(X)` is
injective. -/
theorem eq_zero_of_valMap_eq_zero {i : ℕ} {S V : Set X} (hS : IsOpen S) (hV : IsOpen V)
    (h : S ∪ V = Set.univ) (h₀ : IsZero (Homology i ↥(S ∩ V))) {w : Homology i S}
    (hw : (homologyMap i (valMap S)).hom w = 0) : w = 0 := by
  have hinj := ((ConcreteCategory.isIso_iff_bijective (homologyMap i (valMap (S ∪ V)))).1
    (isIso_valMap i h)).1
  have e : (setIncl i (Set.subset_union_left : S ⊆ S ∪ V)).hom w = 0 :=
    hinj ((setIncl_valMap_apply i (Set.subset_union_left : S ⊆ S ∪ V) w).trans
      (hw.trans (map_zero _).symm))
  obtain ⟨z, hz, -⟩ := exists_of_setIncl_eq i hS hV w 0 (e.trans (map_zero _).symm)
  haveI := ModuleCat.subsingleton_of_isZero h₀
  rw [← hz, Subsingleton.elim z 0, map_zero]

/-- A class that comes from `S` and from `T` comes from `S ∩ T`, if `H_i(S ∪ T) → H_i(X)` is
injective. -/
theorem Comes.inter {i : ℕ} {S T : Set X} (hS : IsOpen S) (hT : IsOpen T)
    (hinj : ∀ w : Homology i ↥(S ∪ T), (homologyMap i (valMap (S ∪ T))).hom w = 0 → w = 0)
    {a : Homology i X} (h₁ : Comes a S) (h₂ : Comes a T) : Comes a (S ∩ T) := by
  obtain ⟨b, hb⟩ := h₁
  obtain ⟨c, hc⟩ := h₂
  have e : (setIncl i (Set.subset_union_left : S ⊆ S ∪ T)).hom b
      = (setIncl i (Set.subset_union_right : T ⊆ S ∪ T)).hom c := by
    refine sub_eq_zero.1 (hinj _ ?_)
    rw [map_sub, setIncl_valMap_apply, setIncl_valMap_apply, hb, hc, sub_self]
  obtain ⟨z, hz, -⟩ := exists_of_setIncl_eq i hS hT b c e
  exact ⟨z, (setIncl_valMap_apply i (Set.inter_subset_left : S ∩ T ⊆ S) z).symm.trans
    ((congrArg (fun x ↦ (homologyMap i (valMap S)).hom x) hz).trans hb)⟩

end Comes

/-! ## 2. The boundary map for a cover of the whole space -/

section Boundary

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The boundary map `H_{k+1}(X) → H_k(S ∩ V)` of Mayer-Vietoris for `X = S ∪ V`. -/
def bd (k : ℕ) {S V : Set X} (hS : IsOpen S) (hV : IsOpen V) (h : S ∪ V = Set.univ) :
    Homology (k + 1) X ⟶ Homology k ↥(S ∩ V) :=
  haveI := isIso_valMap (k + 1) h
  inv (homologyMap (k + 1) (valMap (S ∪ V))) ≫ mvδ k hS hV

theorem valMap_bd (k : ℕ) {S V : Set X} (hS : IsOpen S) (hV : IsOpen V) (h : S ∪ V = Set.univ) :
    homologyMap (k + 1) (valMap (S ∪ V)) ≫ bd k hS hV h = mvδ k hS hV := by
  haveI := isIso_valMap (k + 1) h
  exact IsIso.hom_inv_id_assoc (homologyMap (k + 1) (valMap (S ∪ V))) (mvδ k hS hV)

theorem bd_natural (k : ℕ) (f : C(X, Y)) {S V : Set X} {S' V' : Set Y} (hS : IsOpen S)
    (hV : IsOpen V) (h : S ∪ V = Set.univ) (hS' : IsOpen S') (hV' : IsOpen V')
    (h' : S' ∪ V' = Set.univ) (h₁ : Set.MapsTo f S S') (h₂ : Set.MapsTo f V V') :
    homologyMap (k + 1) f ≫ bd k hS' hV' h'
      = bd k hS hV h ≫ setMap k f (h₁.inter_inter h₂) := by
  haveI := isIso_valMap (k + 1) h
  have e : homologyMap (k + 1) (valMap (S ∪ V)) ≫ homologyMap (k + 1) f ≫ bd k hS' hV' h'
      = homologyMap (k + 1) (valMap (S ∪ V)) ≫ bd k hS hV h
        ≫ setMap k f (h₁.inter_inter h₂) :=
    calc homologyMap (k + 1) (valMap (S ∪ V)) ≫ homologyMap (k + 1) f ≫ bd k hS' hV' h'
        = (homologyMap (k + 1) (valMap (S ∪ V)) ≫ homologyMap (k + 1) f) ≫ bd k hS' hV' h' :=
          (Category.assoc _ _ _).symm
      _ = (setMap (k + 1) f (h₁.union_union h₂) ≫ homologyMap (k + 1) (valMap (S' ∪ V')))
            ≫ bd k hS' hV' h' :=
          congrArg (fun m ↦ m ≫ bd k hS' hV' h')
            (setMap_comp_valMap f (h₁.union_union h₂) (k + 1)).symm
      _ = setMap (k + 1) f (h₁.union_union h₂) ≫ mvδ k hS' hV' :=
          (Category.assoc _ _ _).trans
            (congrArg (fun m ↦ setMap (k + 1) f (h₁.union_union h₂) ≫ m) (valMap_bd k hS' hV' h'))
      _ = mvδ k hS hV ≫ setMap k f (h₁.inter_inter h₂) := mvδ_natural k f hS hV hS' hV' h₁ h₂
      _ = (homologyMap (k + 1) (valMap (S ∪ V)) ≫ bd k hS hV h)
            ≫ setMap k f (h₁.inter_inter h₂) :=
          congrArg (fun m ↦ m ≫ setMap k f (h₁.inter_inter h₂)) (valMap_bd k hS hV h).symm
      _ = homologyMap (k + 1) (valMap (S ∪ V)) ≫ bd k hS hV h
            ≫ setMap k f (h₁.inter_inter h₂) := Category.assoc _ _ _
  exact (cancel_epi (homologyMap (k + 1) (valMap (S ∪ V)))).1 e

/-- A class with boundary `0` comes from `S`, if `V` has no homology in its degree. -/
theorem comes_of_bd_eq_zero {k : ℕ} {S V : Set X} (hS : IsOpen S) (hV : IsOpen V)
    (h : S ∪ V = Set.univ) (hV₁ : IsZero (Homology (k + 1) V)) {a : Homology (k + 1) X}
    (ha : (bd k hS hV h).hom a = 0) : Comes a S := by
  obtain ⟨c, hc⟩ : ∃ c : Homology (k + 1) ↥(S ∪ V),
      (homologyMap (k + 1) (valMap (S ∪ V))).hom c = a :=
    ((ConcreteCategory.isIso_iff_bijective (homologyMap (k + 1) (valMap (S ∪ V)))).1
      (isIso_valMap (k + 1) h)).2 a
  have hδ : (mvδ k hS hV).hom c = 0 := by
    have e := congrArg (fun m ↦ m.hom c) (valMap_bd k hS hV h)
    exact e.symm.trans ((congrArg (fun x ↦ (bd k hS hV h).hom x) hc).trans ha)
  obtain ⟨u, v, huv⟩ := exists_of_mvδ_eq_zero k hS hV c hδ
  haveI := ModuleCat.subsingleton_of_isZero hV₁
  have hv : (setIncl (k + 1) (Set.subset_union_right : V ⊆ S ∪ V)).hom v = 0 := by
    rw [Subsingleton.elim v 0, map_zero]
  rw [hv, add_zero] at huv
  exact ⟨u, (setIncl_valMap_apply (k + 1) (Set.subset_union_left : S ⊆ S ∪ V) u).symm.trans
    ((congrArg (fun x ↦ (homologyMap (k + 1) (valMap (S ∪ V))).hom x) huv).trans hc)⟩

end Boundary

/-! ## 3. Maps that differ by an isomorphism of the targets -/

section Alike

variable {A B B' B'' : ModuleCat.{0} ℤ} {α : A ⟶ B} {β : A ⟶ B'} {γ : A ⟶ B''}

/-- `α` and `β` have the same source and differ by an isomorphism of the targets. -/
def Alike (α : A ⟶ B) (β : A ⟶ B') : Prop := ∃ θ : B ⟶ B', IsIso θ ∧ α ≫ θ = β

theorem Alike.symm (h : Alike α β) : Alike β α := by
  obtain ⟨θ, hθ, h⟩ := h
  exact ⟨inv θ, inferInstance, by rw [← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]⟩

theorem Alike.trans (h₁ : Alike α β) (h₂ : Alike β γ) : Alike α γ := by
  obtain ⟨θ, hθ, h₁⟩ := h₁
  obtain ⟨η, hη, h₂⟩ := h₂
  exact ⟨θ ≫ η, inferInstance, by rw [← Category.assoc, h₁, h₂]⟩

theorem Alike.eq_zero (h : Alike α β) {a : A} (ha : α.hom a = 0) : β.hom a = 0 := by
  obtain ⟨θ, -, h⟩ := h
  have e := congrArg (fun m ↦ m.hom a) h
  exact e.symm.trans ((congrArg (fun x ↦ θ.hom x) ha).trans (map_zero _))

end Alike

/-! ## 4. Balls -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type} [TopologicalSpace M]

/-- `V` is open, and `p : M → E` takes it homeomorphically onto a convex open set. -/
structure IsBall (p : C(M, E)) (V : Set M) : Prop where
  isOpen : IsOpen V
  emb : IsOpenEmbedding (V.domRestrict p)
  convex : Convex ℝ (p '' V)

variable (E M) in
/-- Every point has arbitrarily small balls around it. -/
def HasBalls : Prop :=
  ∀ (y : M) (O : Set M), IsOpen O → y ∈ O →
    ∃ (p : C(M, E)) (V : Set M), IsBall p V ∧ y ∈ V ∧ V ⊆ O

namespace IsBall

variable {p : C(M, E)} {V : Set M}

theorem injOn (h : IsBall p V) : Set.InjOn p V := Set.injOn_iff_injective.2 h.emb.injective

theorem isOpen_image (h : IsBall p V) : IsOpen (p '' V) := by
  rw [← Set.range_domRestrict]
  exact h.emb.isOpen_range

/-- A ball has no homology in positive degrees. -/
theorem isZero (h : IsBall p V) {i : ℕ} (hi : 1 ≤ i) : IsZero (Homology i V) := by
  have h₁ := isIso_setMap_of_isEmbedding (Set.mapsTo_image p V) h.emb.isEmbedding
    (Set.surjOn_image p V) i
  exact (isZero_homology_of_convex h.convex hi).of_iso
    (asIso (setMap i p (Set.mapsTo_image p V)))

/-- A compact subset of the image is the image of a compact subset of the ball. -/
theorem exists_lift (h : IsBall p V) {K : Set E} (hK : IsCompact K) (hKV : K ⊆ p '' V) :
    ∃ C : Set M, C ⊆ V ∧ IsCompact C ∧ p '' C = K ∧ ∀ x ∈ V, p x ∈ K → x ∈ C := by
  refine ⟨Subtype.val '' (V.domRestrict p ⁻¹' K), ?_, ?_, ?_, fun x hx hxK ↦ ⟨⟨x, hx⟩, hxK, rfl⟩⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · refine (h.emb.isEmbedding.isInducing.isCompact_preimage' hK ?_).image continuous_subtypeVal
    rw [Set.range_domRestrict]
    exact hKV
  · ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact hx
    · intro hz
      obtain ⟨x, hx, hxz⟩ := hKV hz
      have hxK : p x ∈ K := by
        rw [hxz]
        exact hz
      exact ⟨x, ⟨⟨x, hx⟩, hxK, rfl⟩, hxz⟩

theorem mapsTo_compl (h : IsBall p V) {C : Set M} (hCV : C ⊆ V) :
    Set.MapsTo p (Cᶜ ∩ V) (p '' C)ᶜ := by
  rintro x ⟨hxC, hxV⟩ ⟨z, hz, hzx⟩
  have hzx' : z = x := h.injOn (hCV hz) hxV hzx
  rw [hzx'] at hz
  exact hxC hz

/-- For a compact `C` in the ball, `V ∖ C → E ∖ p(C)` is an isomorphism on homology. -/
theorem isIso_compl (h : IsBall p V) {C : Set M} (hCV : C ⊆ V) (hC : IsCompact C) {i : ℕ}
    (hi : 1 ≤ i) : IsIso (setMap i p (h.mapsTo_compl hCV)) :=
  isIso_setMap_compl h.emb hCV rfl (hC.image p.continuous).isClosed hi (h.isZero hi)
    (h.mapsTo_compl hCV)

theorem isZero_compl_inter [FiniteDimensional ℝ E] {k : ℕ} (hk : 1 ≤ k)
    (hE : Module.finrank ℝ E = k + 1) (h : IsBall p V) {C : Set M} (hCV : C ⊆ V)
    (hC : IsCompact C) : IsZero (Homology (k + 1) ↥(Cᶜ ∩ V)) := by
  have e := h.isIso_compl hCV hC (i := k + 1) (by omega)
  exact (isZero_homology_compl_of_isCompact hk hE (hC.image p.continuous) le_rfl).of_iso
    (asIso (setMap (k + 1) p (h.mapsTo_compl hCV)))

theorem mapsTo_point (h : IsBall p V) {V' : Set M} (hV' : V' ⊆ V) {y : M} (hy : y ∈ V) :
    Set.MapsTo p ({y}ᶜ ∩ V') ({p y} : Set E)ᶜ := fun _ hx hxy ↦
  hx.1 (h.injOn (hV' hx.2) hy hxy)

/-- For a point `y` of an open `V' ⊆ V` without homology in degree `k`, the map
`V' ∖ {y} → E ∖ {p y}` is an isomorphism on `H_k`. -/
theorem isIso_point (h : IsBall p V) {V' : Set M} (hV'o : IsOpen V') (hV' : V' ⊆ V) {y : M}
    (hy : y ∈ V') {k : ℕ} (hk : 1 ≤ k) (h₀ : IsZero (Homology k V'))
    (hm : Set.MapsTo p ({y}ᶜ ∩ V') ({p y} : Set E)ᶜ) : IsIso (setMap k p hm) := by
  have hemb : IsOpenEmbedding (V'.domRestrict p) :=
    h.emb.comp (IsOpenEmbedding.inclusion hV' (hV'o.preimage continuous_subtypeVal))
  exact isIso_setMap_compl hemb (Set.singleton_subset_iff.2 hy) Set.image_singleton
    isClosed_singleton hk h₀ hm

/-- The homology of a ball without a point. -/
theorem nonempty_iso_int [FiniteDimensional ℝ E] {k : ℕ} (hk : 1 ≤ k)
    (hE : Module.finrank ℝ E = k + 1) (h : IsBall p V) {y : M} (hy : y ∈ V) :
    Nonempty (Homology k ↥({y}ᶜ ∩ V) ≅ ModuleCat.of ℤ ℤ) := by
  have e₁ := h.isIso_point h.isOpen subset_rfl hy hk (h.isZero hk) (h.mapsTo_point subset_rfl hy)
  obtain ⟨e₂⟩ := nonempty_iso_int_compl_singleton hk hE (p y)
  exact ⟨asIso (setMap k p (h.mapsTo_point subset_rfl hy)) ≪≫ e₂⟩

theorem mapsTo_inner {C : Set M} {y : M} (hy : y ∈ C) :
    Set.MapsTo (ContinuousMap.id M) Cᶜ ({y}ᶜ : Set M) :=
  mapsTo_id_of_subset (compl_subset_compl_singleton hy)

/-- For a compact `C` in the ball with convex image and `y ∈ C`, the inclusion `V ∖ C → V ∖ {y}` is
an isomorphism on `H_k`. -/
theorem isIso_inner (h : IsBall p V) {C : Set M} (hCV : C ⊆ V) (hC : IsCompact C)
    (hconv : Convex ℝ (p '' C)) {y : M} (hy : y ∈ C) {k : ℕ} (hk : 1 ≤ k) :
    IsIso (setMap k (ContinuousMap.id M)
      ((mapsTo_inner hy).inter_inter (mapsTo_id_of_subset (subset_rfl : V ⊆ V)))) := by
  have my := h.mapsTo_point (subset_rfl : V ⊆ V) (hCV hy)
  have hpy : p y ∈ p '' C := Set.mem_image_of_mem p hy
  have e₁ := h.isIso_compl hCV hC hk
  have e₂ := h.isIso_point h.isOpen subset_rfl (hCV hy) hk (h.isZero hk) my
  have e₃ : IsIso (setIncl k (compl_subset_compl_singleton hpy)) :=
    isIso_setIncl_compl_convex k hconv (hC.image p.continuous).isBounded hpy
  exact isIso_first (setMap_comp k (.id M) p
      ((mapsTo_inner hy).inter_inter (mapsTo_id_of_subset (subset_rfl : V ⊆ V))) my) e₂
    (isIso_third (setMap_comp k p (.id E) (h.mapsTo_compl hCV)
      (mapsTo_id_of_subset (compl_subset_compl_singleton hpy))) e₁ e₃)

end IsBall

/-! ## 5. The local class at a point -/

theorem compl_union_ball {X : Type} {C V : Set X} (hCV : C ⊆ V) : Cᶜ ∪ V = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ by
    by_cases hx : x ∈ C
    · exact Or.inr (hCV hx)
    · exact Or.inl hx

section Local

variable [T1Space M] {p p' : C(M, E)} {V V' : Set M} {k : ℕ}

/-- The local class at `y`, an element of `H_k(V ∖ {y})`. -/
def loc (k : ℕ) {V : Set M} (hV : IsOpen V) {y : M} (hy : y ∈ V) :
    Homology (k + 1) M ⟶ Homology k ↥({y}ᶜ ∩ V) :=
  bd k isOpen_compl_singleton hV (compl_singleton_union hy)

/-- The boundary at a compact set with convex image is like the local class at each of its
points. -/
theorem IsBall.alike_compl (h : IsBall p V) (hk : 1 ≤ k) {C : Set M} (hCV : C ⊆ V)
    (hC : IsCompact C) (hCo : IsOpen Cᶜ) (hconv : Convex ℝ (p '' C)) {y : M} (hy : y ∈ C) :
    Alike (bd k hCo h.isOpen (compl_union_ball hCV)) (loc k h.isOpen (hCV hy)) := by
  have e := bd_natural k (ContinuousMap.id M) hCo h.isOpen (compl_union_ball hCV)
    isOpen_compl_singleton h.isOpen (compl_singleton_union (hCV hy)) (IsBall.mapsTo_inner hy)
    (mapsTo_id_of_subset (subset_rfl : V ⊆ V))
  rw [homologyMap_id, Category.id_comp] at e
  exact ⟨_, h.isIso_inner hCV hC hconv hy hk, e.symm⟩

/-- Two points of one ball. -/
theorem IsBall.alike_same [T2Space M] (h : IsBall p V) (hk : 1 ≤ k) {y y' : M} (hy : y ∈ V)
    (hy' : y' ∈ V) : Alike (loc k h.isOpen hy) (loc k h.isOpen hy') := by
  have hK : IsCompact (convexHull ℝ ({p y, p y'} : Set E)) :=
    (Set.toFinite ({p y, p y'} : Set E)).isCompact_convexHull ℝ
  have hKV : convexHull ℝ ({p y, p y'} : Set E) ⊆ p '' V := by
    refine convexHull_min ?_ h.convex
    rintro z (rfl | rfl)
    · exact Set.mem_image_of_mem p hy
    · exact Set.mem_image_of_mem p hy'
  obtain ⟨C, hCV, hC, hpC, hmem⟩ := h.exists_lift hK hKV
  have hconv : Convex ℝ (p '' C) := by
    rw [hpC]
    exact convex_convexHull ℝ _
  have hyC : y ∈ C := hmem y hy (subset_convexHull ℝ _ (Set.mem_insert _ _))
  have hyC' : y' ∈ C :=
    hmem y' hy' (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  exact (h.alike_compl hk hCV hC hC.isClosed.isOpen_compl hconv hyC).symm.trans
    (h.alike_compl hk hCV hC hC.isClosed.isOpen_compl hconv hyC')

/-- A ball inside another one. -/
theorem IsBall.alike_mono (h : IsBall p V) (h' : IsBall p' V') (hk : 1 ≤ k) (hV : V ⊆ V') {y : M}
    (hy : y ∈ V) : Alike (loc k h.isOpen hy) (loc k h'.isOpen (hV hy)) := by
  have h₁ : Set.MapsTo (ContinuousMap.id M) ({y}ᶜ : Set M) {y}ᶜ := fun _ hx ↦ hx
  have h₂ : Set.MapsTo (ContinuousMap.id M) V V' := mapsTo_id_of_subset hV
  have my := h'.mapsTo_point (subset_rfl : V' ⊆ V') (hV hy)
  have my' := h'.mapsTo_point hV (hV hy)
  have e₁ := h'.isIso_point h'.isOpen subset_rfl (hV hy) hk (h'.isZero hk) my
  have e₂ := h'.isIso_point h.isOpen hV hy hk (h.isZero hk) my'
  have e₃ : IsIso (setMap k (ContinuousMap.id M) (h₁.inter_inter h₂)) :=
    isIso_first (setMap_comp k (.id M) p' (h₁.inter_inter h₂) my) e₁ e₂
  have e := bd_natural k (ContinuousMap.id M) isOpen_compl_singleton h.isOpen
    (compl_singleton_union hy) isOpen_compl_singleton h'.isOpen (compl_singleton_union (hV hy))
    h₁ h₂
  rw [homologyMap_id, Category.id_comp] at e
  exact ⟨_, e₃, e.symm⟩

/-- **The local classes at any two points, for any two balls, are alike.** -/
theorem alike_all [T2Space M] [PreconnectedSpace M] (hM : HasBalls E M) (hk : 1 ≤ k)
    (h : IsBall p V) (h' : IsBall p' V') {y y' : M} (hy : y ∈ V) (hy' : y' ∈ V') :
    Alike (loc k h.isOpen hy) (loc k h'.isOpen hy') := by
  -- one point, two balls
  have key : ∀ (z : M) (q q' : C(M, E)) (W W' : Set M) (hW : IsBall q W) (hW' : IsBall q' W')
      (hz : z ∈ W) (hz' : z ∈ W'), Alike (loc k hW.isOpen hz) (loc k hW'.isOpen hz') := by
    intro z q q' W W' hW hW' hz hz'
    obtain ⟨q₀, W₀, hW₀, hz₀, hsub⟩ := hM z (W ∩ W') (hW.isOpen.inter hW'.isOpen) ⟨hz, hz'⟩
    exact (hW₀.alike_mono hW hk (hsub.trans Set.inter_subset_left) hz₀).symm.trans
      (hW₀.alike_mono hW' hk (hsub.trans Set.inter_subset_right) hz₀)
  let P : M → M → Prop := fun z z' ↦ ∀ (q q' : C(M, E)) (W W' : Set M) (hW : IsBall q W)
    (hW' : IsBall q' W') (hz : z ∈ W) (hz' : z' ∈ W'),
      Alike (loc k hW.isOpen hz) (loc k hW'.isOpen hz')
  have hnear : ∀ z, ∀ᶠ z' in 𝓝 z, P z z' ∧ P z' z := by
    intro z
    obtain ⟨q₀, W₀, hW₀, hz₀, -⟩ := hM z Set.univ isOpen_univ (Set.mem_univ z)
    filter_upwards [hW₀.isOpen.mem_nhds hz₀] with z' hz'₀
    exact ⟨fun q q' W W' hW hW' hz hz' ↦ (key z q q₀ W W₀ hW hW₀ hz hz₀).trans
        ((hW₀.alike_same hk hz₀ hz'₀).trans (key z' q₀ q' W₀ W' hW₀ hW' hz'₀ hz')),
      fun q q' W W' hW hW' hz hz' ↦ (key z' q q₀ W W₀ hW hW₀ hz hz'₀).trans
        ((hW₀.alike_same hk hz'₀ hz₀).trans (key z q₀ q' W₀ W' hW₀ hW' hz₀ hz'))⟩
  have htrans : IsTrans M P := ⟨fun z₁ z₂ z₃ h₁₂ h₂₃ q q' W W' hW hW' hz hz' ↦ by
    obtain ⟨q₀, W₀, hW₀, hz₀, -⟩ := hM z₂ Set.univ isOpen_univ (Set.mem_univ z₂)
    exact (h₁₂ q q₀ W W₀ hW hW₀ hz hz₀).trans (h₂₃ q₀ q' W₀ W' hW₀ hW' hz₀ hz')⟩
  exact PreconnectedSpace.induction₂' P hnear htrans y y' p p' V V' h h' hy hy'

end Local

/-! ## 6. A class with local class zero at one point is zero -/

section Injective

variable [T2Space M] [CompactSpace M] [PreconnectedSpace M] [FiniteDimensional ℝ E] {k : ℕ}

/-- **A class of degree `k + 1 = dim M` is zero if its local class at one point is zero.** -/
theorem eq_zero_of_loc_eq_zero (hM : HasBalls E M) (hk : 1 ≤ k) (hE : Module.finrank ℝ E = k + 1)
    {p : C(M, E)} {V : Set M} (h : IsBall p V) {y : M} (hy : y ∈ V) {a : Homology (k + 1) M}
    (ha : (loc k h.isOpen hy).hom a = 0) : a = 0 := by
  -- every point has a compact neighbourhood in a ball such that `a` comes from the complement
  have h₁ : ∀ z : M, ∃ (C W : Set M) (q : C(M, E)), IsBall q W ∧ C ⊆ W ∧ IsCompact C ∧ C ∈ 𝓝 z ∧
      Comes a Cᶜ := by
    intro z
    obtain ⟨q, W, hW, hz, -⟩ := hM z Set.univ isOpen_univ (Set.mem_univ z)
    obtain ⟨r, hr, hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (hW.isOpen_image.mem_nhds (Set.mem_image_of_mem q hz))
    obtain ⟨C, hCW, hC, hqC, hmem⟩ := hW.exists_lift (isCompact_closedBall (q z) r) hrW
    have hzC : z ∈ C := hmem z hz (Metric.mem_closedBall_self hr.le)
    have hconv : Convex ℝ (q '' C) := by
      rw [hqC]
      exact convex_closedBall (q z) r
    refine ⟨C, W, q, hW, hCW, hC, ?_, ?_⟩
    · filter_upwards [hW.isOpen.mem_nhds hz, q.continuous.continuousAt.preimage_mem_nhds
        (Metric.closedBall_mem_nhds (q z) hr)] with x hx hx'
      exact hmem x hx hx'
    · have hCo : IsOpen Cᶜ := hC.isClosed.isOpen_compl
      have hloc : (loc k hW.isOpen (hCW hzC)).hom a = 0 :=
        (alike_all hM hk h hW hy (hCW hzC)).eq_zero ha
      exact comes_of_bd_eq_zero hCo hW.isOpen (compl_union_ball hCW) (hW.isZero (by omega))
        ((hW.alike_compl hk hCW hC hCo hconv hzC).symm.eq_zero hloc)
  choose C W q hW hCW hC hCn hCa using h₁
  -- so `a` comes from the complement of every finite union of these neighbourhoods
  have h₂ : ∀ t : Finset M, Comes a (⋃ z ∈ t, C z)ᶜ := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty =>
      have e : (⋃ z ∈ (∅ : Finset M), C z)ᶜ = Set.univ := by simp
      rw [e]
      exact comes_univ a
    | insert x s _ ih =>
      obtain ⟨D, hD⟩ : ∃ D : Set M, (⋃ z ∈ s, C z) = D := ⟨_, rfl⟩
      have hDc : IsCompact D := by
        rw [← hD]
        exact s.isCompact_biUnion fun z _ ↦ hC z
      rw [hD] at ih
      have e : (⋃ z ∈ insert x s, C z)ᶜ = (C x)ᶜ ∩ Dᶜ := by
        rw [Finset.set_biUnion_insert, hD, Set.compl_union]
      rw [e]
      have hCo : IsOpen (C x)ᶜ := (hC x).isClosed.isOpen_compl
      have hDo : IsOpen Dᶜ := hDc.isClosed.isOpen_compl
      refine Comes.inter hCo hDo (fun w hw ↦ ?_) (hCa x) ih
      -- the complement of the compact subset `C x ∩ D` of a ball
      have hsub : C x ∩ D ⊆ W x := Set.inter_subset_left.trans (hCW x)
      have h₀ : IsZero (Homology (k + 1) ↥(((C x)ᶜ ∪ Dᶜ) ∩ W x)) :=
        isZero_homology_congr (by rw [Set.compl_inter])
          ((hW x).isZero_compl_inter hk hE hsub ((hC x).inter hDc))
      have hcov : ((C x)ᶜ ∪ Dᶜ) ∪ W x = Set.univ := by
        rw [← Set.compl_inter]
        exact compl_union_ball hsub
      exact eq_zero_of_valMap_eq_zero (hCo.union hDo) (hW x).isOpen hcov h₀ hw
  -- finitely many of them cover `M`
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover C hCn
  have h₃ := h₂ t
  have e : (⋃ z ∈ t, C z)ᶜ = (∅ : Set M) := by
    rw [ht]
    exact Set.compl_univ
  rw [e] at h₃
  exact h₃.eq_zero (by omega)

end Injective

end

end AsphericalHopfQuestion.ManifoldDegree
