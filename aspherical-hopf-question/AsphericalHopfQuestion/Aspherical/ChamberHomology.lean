/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Inclusions
public import AsphericalHopfQuestion.Aspherical.SingularChains

/-!
# Homology after the exchange of a piece

Let a space `Z` without homology in positive degrees be the union of two open sets, a common part
`X` and a piece `S`.  Take `S` out and glue in another piece `S'` along the same intersection.  If
neither `S` nor `S'` has homology in positive degrees, then the new space has no homology in degrees
at least two (`isZero_homology_exchange`).  No duality is used, only Mayer-Vietoris twice.  In
degree one there is no such statement: it depends on how many components the intersection has.

In the application both pieces are disjoint unions of infinitely many copies of one space, which are
permuted by a group.  For this there are two lemmas.

* `isZero_homology_of_disjoint`: a disjoint union of open sets has no homology in degree `n + 1` if
  none of the sets has.  A chain is a finite sum of simplices, and each of them lies in one set.
* `IsSheet C S`: the set `S` is the disjoint union of the translates of the open set `C`.
  `IsSheet.isZero_homology`: then `S` has no homology if `C` has none.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

-- The older description of the standard simplex, as a set of functions, is used on purpose.
set_option linter.deprecated false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory CategoryTheory.Limits Set Topology
open AsphericalHopfQuestion.Construction AsphericalHopfQuestion.ZeroHomology

noncomputable section

/-! ## 1. Disjoint unions of open sets -/

/-- The inclusion of a subset. -/
def subMap {Z : Type} [TopologicalSpace Z] (S : Set Z) : C(S, Z) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

section Disjoint

variable {Z ι : Type} [TopologicalSpace Z] {C : ι → Set Z} {n : ℕ}

/-- Every simplex lies in one of the sets, and its faces in the same one. -/
theorem exists_index (hC : ∀ i, IsOpen (C i)) (hcov : ∀ z, ∃ i, z ∈ C i)
    (hdis : ∀ i j z, z ∈ C i → z ∈ C j → i = j) :
    ∃ κ : ∀ m, C(Simp m, Z) → ι, (∀ m σ u, σ u ∈ C (κ m σ)) ∧
      ∀ m (w : C(Simp (m + 1), Z)) j, κ m (face j w) = κ (m + 1) w := by
  choose k hk using hcov
  have hloc : IsLocallyConstant k := (IsLocallyConstant.iff_exists_open k).2 fun z ↦
    ⟨C (k z), hC _, hk z, fun z' hz' ↦ hdis _ _ z' (hk z') hz'⟩
  have hsame : ∀ (m : ℕ) (σ : C(Simp m, Z)) (u v : Simp m), k (σ u) = k (σ v) := fun m σ u v ↦ by
    haveI : PreconnectedSpace (Simp m) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin (m + 1))).isPreconnected
    exact (hloc.comp_continuous σ.continuous).apply_eq_of_preconnectedSpace u v
  obtain ⟨o⟩ : Nonempty (∀ m, Simp m) := ⟨fun m ↦ ⟨_, single_mem_stdSimplex ℝ 0⟩⟩
  refine ⟨fun m σ ↦ k (σ (o m)), fun m σ u ↦ ?_,
    fun m w j ↦ hsame (m + 1) w (δ j (o m)) (o (m + 1))⟩
  have h1 := hk (σ u)
  rwa [hsame m σ u (o m)] at h1

/-- A chain whose simplices all lie in `S` is a chain of `S`. -/
theorem exists_pushChain {S : Set Z} (c : Chain n Z) (h : ∀ σ ∈ c.support, ∀ u, σ u ∈ S) :
    ∃ c' : Chain n S, pushChain n (subMap S) c' = c := by
  refine ⟨∑ σ ∈ c.support.attach, Finsupp.single
    (⟨fun u ↦ ⟨σ.1 u, h σ.1 σ.2 u⟩, σ.1.continuous.subtype_mk _⟩ : C(Simp n, S)) (c σ.1), ?_⟩
  rw [map_sum]
  have h1 : ∀ σ ∈ c.support.attach, pushChain n (subMap S) (Finsupp.single
      (⟨fun u ↦ ⟨σ.1 u, h σ.1 σ.2 u⟩, σ.1.continuous.subtype_mk _⟩ : C(Simp n, S)) (c σ.1)) =
      Finsupp.single σ.1 (c σ.1) := fun σ _ ↦
    (pushChain_single _ _ _).trans (congrArg (fun τ ↦ Finsupp.single τ (c σ.1))
      (ContinuousMap.ext fun _ ↦ rfl))
  exact (Finset.sum_congr rfl h1).trans
    ((Finset.sum_attach c.support fun σ ↦ Finsupp.single σ (c σ)).trans (Finsupp.sum_single c))

theorem pushChain_subMap_injective (S : Set Z) : Function.Injective (pushChain n (subMap S)) := by
  have h : Function.Injective fun σ : C(Simp n, S) ↦ (subMap S).comp σ := fun _ _ h ↦
    ContinuousMap.ext fun u ↦ Subtype.ext (DFunLike.congr_fun h u)
  exact Finsupp.mapDomain_injective h

/-- **Homology of a disjoint union of open sets.** -/
theorem isZero_homology_of_disjoint (hC : ∀ i, IsOpen (C i)) (hcov : ∀ z, ∃ i, z ∈ C i)
    (hdis : ∀ i j z, z ∈ C i → z ∈ C j → i = j) (h : ∀ i, IsZero (Homology (n + 1) (C i))) :
    IsZero (Homology (n + 1) Z) := by
  classical
  obtain ⟨κ, hκ, hface⟩ := exists_index hC hcov hdis
  -- the part of a chain in the set with the number `i`, and its boundary
  have hpart : ∀ (i : ι) (c : Chain (n + 1) Z),
      bdry n (Finsupp.filter (fun σ ↦ κ (n + 1) σ = i) c) =
        Finsupp.filter (fun σ ↦ κ n σ = i) (bdry n c) := by
    intro i c
    have h1 : (bdry n).toAddMonoidHom.comp (Finsupp.filterAddHom fun σ ↦ κ (n + 1) σ = i) =
        (Finsupp.filterAddHom fun σ ↦ κ n σ = i).comp
          (bdry n : Chain (n + 1) Z →ₗ[ℤ] Chain n Z).toAddMonoidHom := by
      refine Chain.addHom_ext fun w ↦ ?_
      change bdry n (Finsupp.filter (fun σ ↦ κ (n + 1) σ = i) (Finsupp.single w 1)) =
        Finsupp.filter (fun σ ↦ κ n σ = i) (bdry n (Finsupp.single w 1))
      by_cases hw : κ (n + 1) w = i
      · rw [Finsupp.filter_single_of_pos (fun σ ↦ κ (n + 1) σ = i) hw, bdry_single, bdryOne,
          Finsupp.filter_sum]
        exact Finset.sum_congr rfl fun j _ ↦
          (Finsupp.filter_single_of_pos (fun σ ↦ κ n σ = i) ((hface n w j).trans hw)).symm
      · rw [Finsupp.filter_single_of_neg (fun σ ↦ κ (n + 1) σ = i) hw, map_zero, bdry_single,
          bdryOne, Finsupp.filter_sum]
        exact (Finset.sum_eq_zero fun j _ ↦
          Finsupp.filter_single_of_neg (fun σ ↦ κ n σ = i)
            fun h ↦ hw ((hface n w j).symm.trans h)).symm
    exact DFunLike.congr_fun h1 c
  rw [isZero_homology_iff]
  intro c hc
  have h2 : ∀ i, ∃ b, bdry (n + 1) b = Finsupp.filter (fun σ ↦ κ (n + 1) σ = i) c := by
    intro i
    obtain ⟨c', hc'⟩ := exists_pushChain (S := C i) (Finsupp.filter (fun σ ↦ κ (n + 1) σ = i) c)
      fun σ hσ u ↦ by
        have hi : κ (n + 1) σ = i := by
          by_contra hne
          exact Finsupp.mem_support_iff.1 hσ (Finsupp.filter_apply_neg _ _ hne)
        have h3 := hκ (n + 1) σ u
        rwa [hi] at h3
    have h3 : bdry n c' = 0 := pushChain_subMap_injective (C i) (by
      rw [pushChain_bdry, hc', hpart, hc, Finsupp.filter_zero, map_zero])
    obtain ⟨b, hb⟩ := (isZero_homology_iff n).1 (h i) c' h3
    exact ⟨pushChain (n + 2) (subMap (C i)) b, by rw [← pushChain_bdry, hb, hc']⟩
  choose b hb using h2
  refine ⟨∑ i ∈ c.support.image (κ (n + 1)), b i, ?_⟩
  rw [map_sum, Finset.sum_congr rfl fun i _ ↦ hb i]
  refine Finsupp.ext fun σ ↦ ?_
  have h4 := map_sum (Finsupp.applyAddHom σ : Chain (n + 1) Z →+ ℤ)
    (fun i ↦ Finsupp.filter (fun σ ↦ κ (n + 1) σ = i) c) (c.support.image (κ (n + 1)))
  refine h4.trans ?_
  refine (Finset.sum_eq_single (κ (n + 1) σ) (fun i _ hi ↦ ?_) fun hσ ↦ ?_).trans ?_
  · exact Finsupp.filter_apply_neg (a := σ) (fun τ ↦ κ (n + 1) τ = i) c (Ne.symm hi)
  · have h3 : σ ∉ c.support := fun h' ↦ hσ (Finset.mem_image_of_mem _ h')
    exact (Finsupp.filter_apply_pos (a := σ) (fun τ ↦ κ (n + 1) τ = κ (n + 1) σ) c rfl).trans
      (Finsupp.notMem_support_iff.1 h3)
  · exact Finsupp.filter_apply_pos (a := σ) (fun τ ↦ κ (n + 1) τ = κ (n + 1) σ) c rfl

end Disjoint

/-- Homeomorphic spaces: one has no homology in degree `i` if the other has none. -/
theorem isZero_homology_of_homeomorph {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) {i : ℕ} (h : IsZero (Homology i B)) : IsZero (Homology i A) :=
  haveI := isIso_homologyMap_of_homeomorph i e
  h.of_iso (asIso (homologyMap i (⟨e, e.continuous⟩ : C(A, B))))

/-! ## 2. The translates of one set -/

section Sheet

variable {Q Z : Type} [Group Q] [TopologicalSpace Z] [MulAction Q Z] {C S : Set Z}

variable (Q) in
/-- The set `S` is the disjoint union of the translates of the open set `C`: a translate of `C` that
meets `C` is equal to `C`. -/
structure IsSheet (C S : Set Z) : Prop where
  isOpen : IsOpen C
  mem_iff : ∀ z, z ∈ S ↔ ∃ q : Q, q • z ∈ C
  same : ∀ (q : Q) (z : Z), z ∈ C → q • z ∈ C → ∀ w ∈ C, q • w ∈ C

/-- The points that `q` moves into `C`. -/
def moved (C : Set Z) (q : Q) : Set Z := {z | q • z ∈ C}

theorem IsSheet.moved_subset (h : IsSheet Q C S) (q : Q) : moved C q ⊆ S :=
  fun z hz ↦ (h.mem_iff z).2 ⟨q, hz⟩

theorem IsSheet.subset (h : IsSheet Q C S) : C ⊆ S := fun z hz ↦
  (h.mem_iff z).2 ⟨1, by rwa [one_smul]⟩

/-- Two translates that meet are equal. -/
theorem IsSheet.moved_eq (h : IsSheet Q C S) {q q' : Q} {z : Z} (hz : z ∈ moved C q)
    (hz' : z ∈ moved C q') : moved C q = moved C q' := by
  have key : ∀ (a b : Q), z ∈ moved C a → z ∈ moved C b → moved C a ⊆ moved C b := by
    intro a b ha hb w hw
    have e : ∀ v : Z, (b * a⁻¹) • a • v = b • v := fun v ↦ by
      rw [smul_smul, inv_mul_cancel_right]
    have h1 := h.same (b * a⁻¹) (a • z) ha (by
      rw [e]
      exact hb) (a • w) hw
    rw [e] at h1
    exact h1
  exact (key q q' hz hz').antisymm (key q' q hz' hz)

theorem IsSheet.isOpen_moved [ContinuousConstSMul Q Z] (h : IsSheet Q C S) (q : Q) :
    IsOpen (moved C q) := h.isOpen.preimage (continuous_const_smul q)

theorem IsSheet.isOpen_total [ContinuousConstSMul Q Z] (h : IsSheet Q C S) : IsOpen S := by
  have e : S = ⋃ q : Q, moved C q := by
    ext z
    rw [mem_iUnion]
    exact h.mem_iff z
  rw [e]
  exact isOpen_iUnion h.isOpen_moved

omit [TopologicalSpace Z] in
theorem smul_inv_smul_mem (q : Q) (w : C) : q • q⁻¹ • (w : Z) ∈ C := by
  rw [smul_inv_smul]
  exact w.2

/-- A translate, as a subset of `S`, is homeomorphic to `C`. -/
def IsSheet.homeo [ContinuousConstSMul Q Z] (h : IsSheet Q C S) (q : Q) :
    {z : S | (z : Z) ∈ moved C q} ≃ₜ C where
  toFun z := ⟨q • (z.1 : Z), z.2⟩
  invFun w := ⟨⟨q⁻¹ • (w : Z), h.moved_subset q (smul_inv_smul_mem q w)⟩, smul_inv_smul_mem q w⟩
  left_inv z := Subtype.ext (Subtype.ext (inv_smul_smul q (z.1 : Z)))
  right_inv w := Subtype.ext (smul_inv_smul q (w : Z))
  continuous_toFun := ((continuous_const_smul q).comp
    (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  continuous_invFun :=
    (((continuous_const_smul q⁻¹).comp continuous_subtypeVal).subtype_mk _).subtype_mk _

/-- **The union of the translates has no homology if `C` has none.** -/
theorem IsSheet.isZero_homology [ContinuousConstSMul Q Z] (h : IsSheet Q C S) {n : ℕ}
    (hC : IsZero (Homology (n + 1) C)) : IsZero (Homology (n + 1) S) := by
  refine isZero_homology_of_disjoint (ι := range (moved C : Q → Set Z))
    (C := fun T ↦ {z : S | (z : Z) ∈ T.1}) ?_ ?_ ?_ ?_
  · rintro ⟨_, q, rfl⟩
    exact (h.isOpen_moved q).preimage continuous_subtypeVal
  · intro z
    obtain ⟨q, hq⟩ := (h.mem_iff z).1 z.2
    exact ⟨⟨_, q, rfl⟩, hq⟩
  · rintro ⟨_, q, rfl⟩ ⟨_, q', rfl⟩ z hz hz'
    exact Subtype.ext (h.moved_eq hz hz')
  · rintro ⟨_, q, rfl⟩
    exact isZero_homology_of_homeomorph (h.homeo q) hC

end Sheet

/-! ## 3. Two pieces with the same boundary -/

section Exchange

variable {X Z Z' : Type} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace Z']

theorem apply_toHomeomorph_symm {j : X → Z} (hj : IsEmbedding j) (z : range j) :
    j (hj.toHomeomorph.symm z) = z :=
  congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply z)

theorem symm_mem_preimage {j : X → Z} (hj : IsEmbedding j) {S : Set Z} (z : ↥(range j ∩ S)) :
    hj.toHomeomorph.symm ⟨z, inter_subset_left z.2⟩ ∈ j ⁻¹' S := by
  have h := apply_toHomeomorph_symm hj ⟨z, inter_subset_left z.2⟩
  change j _ ∈ S
  rw [h]
  exact inter_subset_right z.2

/-- The intersection of the two sets, seen in `X`. -/
def interHomeo {j : X → Z} (hj : IsOpenEmbedding j) (S : Set Z) :
    (j ⁻¹' S : Set X) ≃ₜ ↥(range j ∩ S) where
  toFun x := ⟨j x.1, mem_range_self _, x.2⟩
  invFun z := ⟨hj.isEmbedding.toHomeomorph.symm ⟨z, inter_subset_left z.2⟩,
    symm_mem_preimage hj.isEmbedding z⟩
  left_inv x := Subtype.ext (hj.isEmbedding.toHomeomorph.symm_apply_apply x.1)
  right_inv z :=
    Subtype.ext (apply_toHomeomorph_symm hj.isEmbedding ⟨z, inter_subset_left z.2⟩)
  continuous_toFun := (hj.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (hj.isEmbedding.toHomeomorph.symm.continuous.comp
    (continuous_subtypeVal.subtype_mk _)).subtype_mk _

/-- The square of the inclusion of the intersection in `X`, seen in `X` and in `Z`. -/
theorem setIncl_interHomeo {j : X → Z} (hj : IsOpenEmbedding j) (S : Set Z) (i : ℕ)
    (x : Homology i (j ⁻¹' S : Set X)) :
    (setIncl i (inter_subset_left : range j ∩ S ⊆ range j)).hom
      ((homologyMap i (⟨interHomeo hj S, (interHomeo hj S).continuous⟩ :
        C((j ⁻¹' S : Set X), ↥(range j ∩ S)))).hom x) =
    (homologyMap i (⟨hj.isEmbedding.toHomeomorph, hj.isEmbedding.toHomeomorph.continuous⟩ :
      C(X, range j))).hom ((homologyMap i (subMap (j ⁻¹' S))).hom x) := by
  have e0 : (restrictMap (ContinuousMap.id Z)
        (mapsTo_id_of_subset (inter_subset_left : range j ∩ S ⊆ range j))).comp
      (⟨interHomeo hj S, (interHomeo hj S).continuous⟩ : C((j ⁻¹' S : Set X), ↥(range j ∩ S))) =
      (⟨hj.isEmbedding.toHomeomorph, hj.isEmbedding.toHomeomorph.continuous⟩ :
        C(X, range j)).comp (subMap (j ⁻¹' S)) := ContinuousMap.ext fun _ ↦ Subtype.ext rfl
  have e := (homologyMap_comp i (⟨interHomeo hj S, (interHomeo hj S).continuous⟩ :
      C((j ⁻¹' S : Set X), ↥(range j ∩ S))) (restrictMap (ContinuousMap.id Z)
        (mapsTo_id_of_subset (inter_subset_left : range j ∩ S ⊆ range j)))).symm.trans
    ((congrArg (homologyMap i) e0).trans (homologyMap_comp i (subMap (j ⁻¹' S))
      (⟨hj.isEmbedding.toHomeomorph, hj.isEmbedding.toHomeomorph.continuous⟩ : C(X, range j))))
  exact congrArg (fun m ↦ m.hom x) e

/-- **Taking a piece out.**  If `Z` and the piece `S` have no homology in positive degrees, then the
rest has the homology of the intersection. -/
theorem bijective_inter_of_isZero {j : X → Z} (hj : IsOpenEmbedding j) {S : Set Z} (hS : IsOpen S)
    (hcov : range j ∪ S = univ) (hZ : ∀ i, 0 < i → IsZero (Homology i Z))
    (hS0 : ∀ i, 0 < i → IsZero (Homology i S)) {i : ℕ} (hi : 0 < i) :
    Function.Bijective (homologyMap i (subMap (j ⁻¹' S))).hom := by
  haveI := ModuleCat.subsingleton_of_isZero (hS0 i hi)
  haveI := ModuleCat.subsingleton_of_isZero (isZero_homology_of_eq_univ (hZ i hi) hcov)
  have hU := hj.isOpen_range
  have h1 := bijective_of_isIso _ (isIso_homologyMap_of_homeomorph i (interHomeo hj S))
  have h2 := bijective_of_isIso _ (isIso_homologyMap_of_homeomorph i hj.isEmbedding.toHomeomorph)
  constructor
  · refine (injective_iff_map_eq_zero (homologyMap i (subMap (j ⁻¹' S))).hom).2 fun x hx ↦ ?_
    have h3 := setIncl_interHomeo hj S i x
    rw [hx, map_zero] at h3
    have h4 := eq_zero_of_setIncl_eq_zero i hU hS
      (isZero_homology_of_eq_univ (hZ (i + 1) i.succ_pos) hcov) _ h3 (Subsingleton.elim _ _)
    exact h1.1 (h4.trans (map_zero _).symm)
  · intro y
    obtain ⟨w, hw, -⟩ := exists_of_setIncl_eq i hU hS ((homologyMap i
      (⟨hj.isEmbedding.toHomeomorph, hj.isEmbedding.toHomeomorph.continuous⟩ :
        C(X, range j))).hom y) 0 (Subsingleton.elim _ _)
    obtain ⟨x, rfl⟩ := h1.2 w
    rw [setIncl_interHomeo hj S i x] at hw
    exact ⟨x, h2.1 hw⟩

/-- **Putting a piece in.**  If the piece `S` has no homology in degree `i + 1`, and the rest has
the homology of the intersection in the degrees `i` and `i + 1`, then `Z` has none in degree
`i + 1`. -/
theorem isZero_homology_of_bijective_inter {j : X → Z} (hj : IsOpenEmbedding j) {S : Set Z}
    (hS : IsOpen S) (hcov : range j ∪ S = univ) {i : ℕ} (hS0 : IsZero (Homology (i + 1) S))
    (hinj : Function.Injective (homologyMap i (subMap (j ⁻¹' S))).hom)
    (hsurj : Function.Surjective (homologyMap (i + 1) (subMap (j ⁻¹' S))).hom) :
    IsZero (Homology (i + 1) Z) := by
  haveI := ModuleCat.subsingleton_of_isZero hS0
  have hU := hj.isOpen_range
  have h1 := bijective_of_isIso _ (isIso_homologyMap_of_homeomorph i (interHomeo hj S))
  have h2 := bijective_of_isIso _ (isIso_homologyMap_of_homeomorph i hj.isEmbedding.toHomeomorph)
  have h2' := bijective_of_isIso _
    (isIso_homologyMap_of_homeomorph (i + 1) hj.isEmbedding.toHomeomorph)
  have h : ∀ a : Homology (i + 1) ↥(range j ∪ S), a = 0 := by
    intro a
    -- the boundary dies in the rest, so it is zero
    have h3 : (mvδ i hU hS).hom a = 0 := by
      obtain ⟨x, hx⟩ := h1.2 ((mvδ i hU hS).hom a)
      have h4 := setIncl_interHomeo hj S i x
      rw [hx, setIncl_mvδ_left] at h4
      have h5 : (homologyMap i (subMap (j ⁻¹' S))).hom x = 0 :=
        h2.1 (h4.symm.trans (map_zero _).symm)
      have h6 : x = 0 := hinj (h5.trans (map_zero _).symm)
      rw [← hx, h6, map_zero]
    obtain ⟨u, v, rfl⟩ := exists_of_mvδ_eq_zero i hU hS a h3
    -- the class in the rest comes from the intersection, so it dies in the piece
    obtain ⟨y, rfl⟩ := h2'.2 u
    obtain ⟨x, rfl⟩ := hsurj y
    have h7 : ∀ w : Homology (i + 1) S,
        (setIncl (i + 1) (subset_union_right : S ⊆ range j ∪ S)).hom w = 0 := fun w ↦ by
      rw [Subsingleton.elim w 0, map_zero]
    rw [h7 v, add_zero, ← setIncl_interHomeo hj S (i + 1) x, setIncl_setIncl,
      ← setIncl_setIncl (i + 1) (inter_subset_right : range j ∩ S ⊆ S)
        (subset_union_right : S ⊆ range j ∪ S)]
    exact h7 _
  haveI : Subsingleton (Homology (i + 1) ↥(range j ∪ S)) := ⟨fun a b ↦ (h a).trans (h b).symm⟩
  exact isZero_homology_of_homeomorph
    ((Homeomorph.setCongr hcov).trans (Homeomorph.Set.univ Z)).symm
    (ModuleCat.isZero_of_subsingleton _)

/-- **The exchange.**  The spaces `Z` and `Z'` have an open part `X` in common, and the rest is
filled by open pieces `S` and `S'` with the same intersection with `X`.  If `Z`, `S` and `S'` have
no homology in positive degrees, then `Z'` has none in degrees at least two. -/
theorem isZero_homology_exchange {j : X → Z} {j' : X → Z'} (hj : IsOpenEmbedding j)
    (hj' : IsOpenEmbedding j') {S : Set Z} {S' : Set Z'} (hS : IsOpen S) (hS' : IsOpen S')
    (hcov : range j ∪ S = univ) (hcov' : range j' ∪ S' = univ) (hL : j ⁻¹' S = j' ⁻¹' S')
    (hZ : ∀ i, 0 < i → IsZero (Homology i Z)) (hS0 : ∀ i, 0 < i → IsZero (Homology i S))
    (hS0' : ∀ i, 0 < i → IsZero (Homology i S')) {i : ℕ} (hi : 0 < i) :
    IsZero (Homology (i + 1) Z') := by
  refine isZero_homology_of_bijective_inter hj' hS' hcov' (hS0' (i + 1) i.succ_pos) ?_ ?_
  · rw [← hL]
    exact (bijective_inter_of_isZero hj hS hcov hZ hS0 hi).1
  · rw [← hL]
    exact (bijective_inter_of_isZero hj hS hcov hZ hS0 i.succ_pos).2

end Exchange

end

end AsphericalHopfQuestion.Aspherical
