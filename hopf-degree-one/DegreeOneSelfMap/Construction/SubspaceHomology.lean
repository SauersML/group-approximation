/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Construction.Definitions
public import DegreeOneSelfMap.Topology.MayerVietoris
public import DegreeOneSelfMap.Topology.Homotopy

/-!
# Singular homology of subspaces: Mayer-Vietoris with a natural boundary map

For subsets `S`, `T` of spaces and a continuous map `f` with `f(S) ⊆ T`, `setMap i f h` is the
induced map `H_i(S; ℤ) → H_i(T; ℤ)`, and `setIncl i h` is the one of an inclusion.

* `isIso_homologyMap_of_homotopic`: homotopy equivalences induce isomorphisms.
* `mvδ`: the boundary map `H_{i+1}(U ∪ V) → H_i(U ∩ V)` of Mayer-Vietoris for two open sets,
  which need not cover the space; exactness is `exists_of_mvδ_eq_zero`, `exists_mvδ_eq` and
  `exists_of_setIncl_eq`; naturality is `mvδ_natural`.
* `isIso_excision`: for `A` closed in `X`, inside an open `V`, the map
  `H_k(V ∩ Aᶜ) → H_k(Aᶜ)` is an isomorphism if `H_k(V)`, `H_k(X)`, `H_{k+1}(X)` vanish.

The small-simplices theorem and Mayer-Vietoris for a cover of the whole space are in
`DegreeOneSelfMap.Topology.SmallSimplices` and `DegreeOneSelfMap.Topology.MayerVietoris`.
-/

@[expose] public section

set_option autoImplicit false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace DegreeOneSelfMap.Construction

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DegreeOneSelfMap.Singular
open DegreeOneSelfMap.Singular.AffineBarycentricSubdivision

noncomputable section

/-! ## 1. Maps between homology groups of subspaces -/

section Maps

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem homologyMap_comp (n : ℕ) (f : C(X, Y)) (g : C(Y, Z)) :
    homologyMap n (g.comp f) = homologyMap n f ≫ homologyMap n g :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
    (ModuleCat.of ℤ ℤ)).map_comp (TopCat.ofHom f) (TopCat.ofHom g)

theorem homologyMap_id (n : ℕ) : homologyMap n (ContinuousMap.id X) = 𝟙 (Homology n X) :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
    (ModuleCat.of ℤ ℤ)).map_id (TopCat.of X)

/-- Homotopic maps induce the same map on homology. -/
theorem homologyMap_eq_of_homotopic (n : ℕ) {f g : C(X, Y)} (h : f.Homotopic g) :
    homologyMap n f = homologyMap n g := by
  obtain ⟨H⟩ := h
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (show TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) from H) (ModuleCat.of ℤ ℤ) n

/-- A map with a homotopy inverse induces an isomorphism on homology. -/
theorem isIso_homologyMap_of_homotopic (n : ℕ) (f : C(X, Y)) (g : C(Y, X))
    (h₁ : (g.comp f).Homotopic (ContinuousMap.id X))
    (h₂ : (f.comp g).Homotopic (ContinuousMap.id Y)) : IsIso (homologyMap n f) :=
  ⟨homologyMap n g, by
    rw [← homologyMap_comp, homologyMap_eq_of_homotopic n h₁, homologyMap_id], by
    rw [← homologyMap_comp, homologyMap_eq_of_homotopic n h₂, homologyMap_id]⟩

theorem homotopic_of_eq {f g : C(X, Y)} (h : f = g) : f.Homotopic g := by
  subst h
  exact ContinuousMap.Homotopic.refl f

theorem isIso_homologyMap_of_homeomorph (n : ℕ) (e : X ≃ₜ Y) :
    IsIso (homologyMap n (⟨e, e.continuous⟩ : C(X, Y))) :=
  isIso_homologyMap_of_homotopic n ⟨e, e.continuous⟩ ⟨e.symm, e.symm.continuous⟩
    (homotopic_of_eq (ContinuousMap.ext e.symm_apply_apply))
    (homotopic_of_eq (ContinuousMap.ext e.apply_symm_apply))

/-- The restriction of `f` to a map `S → T`. -/
def restrictMap (f : C(X, Y)) {S : Set X} {T : Set Y} (h : Set.MapsTo f S T) : C(S, T) :=
  ⟨h.restrict f S T, f.continuous.restrict h⟩

@[simp] theorem restrictMap_coe (f : C(X, Y)) {S : Set X} {T : Set Y} (h : Set.MapsTo f S T)
    (x : S) : ((restrictMap f h x : T) : Y) = f x := rfl

/-- The map `H_i(S) → H_i(T)` induced by `f` with `f(S) ⊆ T`. -/
def setMap (i : ℕ) (f : C(X, Y)) {S : Set X} {T : Set Y} (h : Set.MapsTo f S T) :
    Homology i S ⟶ Homology i T :=
  homologyMap i (restrictMap f h)

/-- An inclusion, as a statement about the identity map. -/
theorem mapsTo_id_of_subset {S T : Set X} (h : S ⊆ T) :
    Set.MapsTo (ContinuousMap.id X) S T := fun _ hx => h hx

/-- The map `H_i(S) → H_i(T)` for `S ⊆ T`. -/
def setIncl (i : ℕ) {S T : Set X} (h : S ⊆ T) : Homology i S ⟶ Homology i T :=
  setMap i (ContinuousMap.id X) (mapsTo_id_of_subset h)

theorem setMap_comp (i : ℕ) (f : C(X, Y)) (g : C(Y, Z)) {S : Set X} {T : Set Y} {R : Set Z}
    (h : Set.MapsTo f S T) (h' : Set.MapsTo g T R) :
    setMap i f h ≫ setMap i g h' = setMap i (g.comp f) (h'.comp h) :=
  (homologyMap_comp i (restrictMap f h) (restrictMap g h')).symm

theorem setIncl_comp (i : ℕ) {S T R : Set X} (h : S ⊆ T) (h' : T ⊆ R) :
    setIncl i h ≫ setIncl i h' = setIncl i (h.trans h') :=
  setMap_comp i _ _ _ _

theorem setIncl_setIncl (i : ℕ) {S T R : Set X} (h : S ⊆ T) (h' : T ⊆ R) (x : Homology i S) :
    (setIncl i h').hom ((setIncl i h).hom x) = (setIncl i (h.trans h')).hom x :=
  congrArg (fun m => m.hom x) (setIncl_comp i h h')

theorem isZero_homology_congr {i : ℕ} {S T : Set X} (h : S = T) (hS : IsZero (Homology i S)) :
    IsZero (Homology i T) := by
  subst h
  exact hS

/-- If the restriction `S → T` of `f` has a homotopy inverse, `setMap` is an isomorphism. -/
theorem isIso_setMap (i : ℕ) (f : C(X, Y)) {S : Set X} {T : Set Y} (h : Set.MapsTo f S T)
    (g : C(T, S)) (h₁ : (g.comp (restrictMap f h)).Homotopic (ContinuousMap.id S))
    (h₂ : ((restrictMap f h).comp g).Homotopic (ContinuousMap.id T)) : IsIso (setMap i f h) :=
  isIso_homologyMap_of_homotopic i _ g h₁ h₂

/-- The inclusion of a subset that is the whole space. -/
theorem isIso_homologyMap_val (i : ℕ) {W : Set X} (hW : W = Set.univ) :
    IsIso (homologyMap i (⟨Subtype.val, continuous_subtypeVal⟩ : C(W, X))) :=
  isIso_homologyMap_of_homeomorph i ((Homeomorph.setCongr hW).trans (Homeomorph.Set.univ X))

theorem isZero_homology_of_eq_univ {i : ℕ} (h : IsZero (Homology i X)) {W : Set X}
    (hW : W = Set.univ) : IsZero (Homology i W) :=
  have := isIso_homologyMap_val i hW
  h.of_iso (asIso (homologyMap i (⟨Subtype.val, continuous_subtypeVal⟩ : C(W, X))))

/-- A contractible space has no homology in positive degrees. -/
theorem isZero_homology_of_contractible [ContractibleSpace X] {i : ℕ} (hi : 1 ≤ i) :
    IsZero (Homology i X) :=
  isZero_singularHomologyℤ_of_contractibleSpace i hi X

/-- The empty space has no homology in positive degrees. -/
theorem isZero_homology_of_isEmpty [IsEmpty X] {i : ℕ} (hi : 1 ≤ i) : IsZero (Homology i X) :=
  have : IsEmpty (TopCat.of X) := ‹IsEmpty X›
  AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{0} ℤ) i (ModuleCat.of ℤ ℤ) (TopCat.of X) (by omega)

/-- A convex set, empty or not, has no homology in positive degrees. -/
theorem isZero_homology_of_convex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {i : ℕ} (hi : 1 ≤ i) : IsZero (Homology i S) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact isZero_homology_of_isEmpty hi
  · have := hS.contractibleSpace hne
    exact isZero_homology_of_contractible hi

end Maps

/-! ## 2. Linear maps on the homology of complexes -/

section Complexes

variable {K L M : ChainComplex (ModuleCat.{0} ℤ) ℕ}

/-- The linear map induced by a chain map. -/
abbrev hc (i : ℕ) (φ : K ⟶ L) : K.homology i →ₗ[ℤ] L.homology i :=
  (HomologicalComplex.homologyMap φ i).hom

theorem hc_comp (i : ℕ) (φ : K ⟶ L) (ψ : L ⟶ M) (x : K.homology i) :
    hc i (φ ≫ ψ) x = hc i ψ (hc i φ x) := by
  have h : HomologicalComplex.homologyMap (φ ≫ ψ) i
      = HomologicalComplex.homologyMap φ i ≫ HomologicalComplex.homologyMap ψ i :=
    HomologicalComplex.homologyMap_comp ..
  exact congrArg (fun m => m.hom x) h

theorem hc_id (i : ℕ) (x : K.homology i) : hc i (𝟙 K) x = x := by
  have h : HomologicalComplex.homologyMap (𝟙 K) i = 𝟙 _ :=
    HomologicalComplex.homologyMap_id ..
  exact congrArg (fun m => m.hom x) h

theorem hc_zero (i : ℕ) (x : K.homology i) : hc i (0 : K ⟶ L) x = 0 := by
  have h : HomologicalComplex.homologyMap (0 : K ⟶ L) i = 0 :=
    HomologicalComplex.homologyMap_zero ..
  exact congrArg (fun m => m.hom x) h

theorem hc_add (i : ℕ) (φ ψ : K ⟶ L) (x : K.homology i) :
    hc i (φ + ψ) x = hc i φ x + hc i ψ x := by
  have h : HomologicalComplex.homologyMap (φ + ψ) i
      = HomologicalComplex.homologyMap φ i + HomologicalComplex.homologyMap ψ i :=
    HomologicalComplex.homologyMap_add ..
  exact congrArg (fun m => m.hom x) h

theorem hc_neg (i : ℕ) (φ : K ⟶ L) (x : K.homology i) : hc i (-φ) x = -hc i φ x := by
  have h : HomologicalComplex.homologyMap (-φ) i = -HomologicalComplex.homologyMap φ i :=
    HomologicalComplex.homologyMap_neg ..
  exact congrArg (fun m => m.hom x) h

theorem hc_inv_hom (i : ℕ) (e : K ≅ L) (x : L.homology i) : hc i e.hom (hc i e.inv x) = x := by
  rw [← hc_comp, e.inv_hom_id, hc_id]

theorem hc_hom_inv (i : ℕ) (e : K ≅ L) (x : K.homology i) : hc i e.inv (hc i e.hom x) = x := by
  rw [← hc_comp, e.hom_inv_id, hc_id]

theorem hc_iso_injective (i : ℕ) (e : K ≅ L) : Function.Injective (hc i e.hom) :=
  Function.LeftInverse.injective (hc_hom_inv i e)

/-- A homology class of a direct sum is the sum of its two components. -/
theorem hc_biprod (i : ℕ) (x : (K ⊞ L).homology i) :
    hc i biprod.inl (hc i biprod.fst x) + hc i biprod.inr (hc i biprod.snd x) = x := by
  rw [← hc_comp, ← hc_comp, ← hc_add, biprod.total, hc_id]

end Complexes

/-! ## 3. Chains supported in a subset, pushed forward -/

/-- Two chain maps agree because they agree on every chain, by computation. -/
local macro "degreewise" : tactic => `(tactic|
  (refine HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => ?_)
   first
   | rfl
   | exact Subtype.ext rfl))

section Supported

variable {R : Type} [CommRing R] {X Y Z : TopCat.{0}}

variable (R) in
/-- The chain map of a continuous map. -/
abbrev chMap (f : X ⟶ Y) : singularChainComplex R X ⟶ singularChainComplex R Y :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).map f

theorem chMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) : chMap R (f ≫ g) = chMap R f ≫ chMap R g :=
  Functor.map_comp _ _ _

theorem setMap_hom {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (i : ℕ) (f : C(A, B))
    {S : Set A} {T : Set B} (h : Set.MapsTo f S T) (x : Homology i S) :
    (setMap i f h).hom x = hc i (chMap ℤ (TopCat.ofHom (restrictMap f h))) x := rfl

theorem setIncl_hom {A : Type} [TopologicalSpace A] (i : ℕ) {S T : Set A} (h : S ⊆ T)
    (x : Homology i S) : (setIncl i h).hom x = hc i
      (chMap ℤ (TopCat.ofHom (restrictMap (ContinuousMap.id A) (mapsTo_id_of_subset h)))) x :=
  rfl

variable (R) in
/-- The inclusion of the chains supported in `S` into all chains. -/
def suppι (X : TopCat.{0}) (S : Set X) :
    subChainComplex R X S ⟶ singularChainComplex R X where
  f n := ModuleCat.ofHom (subChainSubmodule R X S n).subtype
  comm' i j hij := by
    have hij' : j + 1 = i := hij
    subst hij'
    rw [subChainComplex_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

instance suppι_mono (S : Set X) : Mono (suppι R X S) :=
  HomologicalComplex.mono_of_mono_f _ fun n =>
    (ModuleCat.mono_iff_injective _).2 (Subtype.val_injective
      (p := fun c : singularChainGroup R X n => c ∈ subChainSubmodule R X S n))

theorem isSubordinate_push (f : X ⟶ Y) {S : Set X} {T : Set Y}
    (h : ∀ x ∈ S, (ConcreteCategory.hom f) x ∈ T) (n : ℕ) {σ : singularSimplices X n}
    (hσ : IsSubordinate S σ) : IsSubordinate T (pushSimplex f n σ) := by
  have hσ' : Set.range (singularSimplexAsContinuousMap X n σ) ⊆ S := hσ
  show Set.range (singularSimplexAsContinuousMap Y n (pushSimplex f n σ)) ⊆ T
  rw [pushSimplex_continuousMap f n σ, ContinuousMap.coe_comp, Set.range_comp]
  rintro _ ⟨x, hx, rfl⟩
  exact h x (hσ' hx)

theorem push_mem_sub (f : X ⟶ Y) {S : Set X} {T : Set Y}
    (h : ∀ x ∈ S, (ConcreteCategory.hom f) x ∈ T) (n : ℕ) :
    ∀ c ∈ subChainSubmodule R X S n,
      (singularChainMap R f n).hom c ∈ subChainSubmodule R Y T n := by
  have hle : subChainSubmodule R X S n
      ≤ Submodule.comap (singularChainMap R f n).hom (subChainSubmodule R Y T n) := by
    rw [subChainSubmodule, Submodule.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, singularChainMap_generator]
    exact chainGenerator_mem_subChainSubmodule (isSubordinate_push f h n hσ)
  exact fun c hc => hle hc

variable (R) in
/-- The push-forward of chains supported in `S` to chains supported in `T`. -/
def suppMap (f : X ⟶ Y) {S : Set X} {T : Set Y}
    (h : ∀ x ∈ S, (ConcreteCategory.hom f) x ∈ T) :
    subChainComplex R X S ⟶ subChainComplex R Y T where
  f n := ModuleCat.ofHom ((singularChainMap R f n).hom.restrict (push_mem_sub f h n))
  comm' i j hij := by
    have hij' : j + 1 = i := hij
    subst hij'
    rw [subChainComplex_d, subChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact singularChainMap_boundary_apply R f j (Subtype.val
      (p := fun c : singularChainGroup R X (j + 1) => c ∈ subChainSubmodule R X S (j + 1)) c)

theorem suppMap_ι (f : X ⟶ Y) {S : Set X} {T : Set Y}
    (h : ∀ x ∈ S, (ConcreteCategory.hom f) x ∈ T) :
    suppMap R f h ≫ suppι R Y T = suppι R X S ≫ chMap R f := by
  degreewise

theorem subChainInclusion_ι {S T : Set X} (h : S ⊆ T) :
    subChainInclusion (R := R) S T h ≫ suppι R X T = suppι R X S := by
  degreewise

theorem corestrict_ι (S : Set X) :
    subChainCorestrict R X S ≫ suppι R X S = chMap R (sInclusion S) := by
  degreewise

theorem toSmall_ι (𝒰 : OpenCoverData X) (S : Set X) (hS : S ∈ 𝒰.sets) :
    subChainToSmall (R := R) 𝒰 S hS ≫ smallChainsInclusion R X 𝒰 = suppι R X S := by
  degreewise

end Supported

/-! ## 4. The map of Mayer-Vietoris sequences of a map of covers -/

section Covers

variable {R : Type} [CommRing R] {X Y : TopCat.{0}} (f : X ⟶ Y) {U V : Opens X} (hUV : U ⊔ V = ⊤)
  {U' V' : Opens Y} (hUV' : U' ⊔ V' = ⊤)

theorem push_mem_small (hU : ∀ x ∈ (U : Set X), (ConcreteCategory.hom f) x ∈ (U' : Set Y))
    (hV : ∀ x ∈ (V : Set X), (ConcreteCategory.hom f) x ∈ (V' : Set Y)) (n : ℕ) :
    ∀ c ∈ smallChainSubmodule R X (twoSetCover U V hUV) n,
      (singularChainMap R f n).hom c ∈ smallChainSubmodule R Y (twoSetCover U' V' hUV') n := by
  have hle : smallChainSubmodule R X (twoSetCover U V hUV) n
      ≤ Submodule.comap (singularChainMap R f n).hom
        (smallChainSubmodule R Y (twoSetCover U' V' hUV') n) := by
    rw [smallChainSubmodule, Submodule.span_le]
    rintro _ ⟨σ, ⟨S, hS, hσ⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, singularChainMap_generator]
    apply chainGenerator_mem_smallChainSubmodule
    rcases hS with rfl | rfl
    · exact (isSubordinate_push f hU n hσ).isSmallSimplex (twoSetCover_memU U' V' hUV')
    · exact (isSubordinate_push f hV n hσ).isSmallSimplex (twoSetCover_memV U' V' hUV')
  exact fun c hc => hle hc

variable (R) in
/-- The push-forward of small chains. -/
def smallMap (hU : ∀ x ∈ (U : Set X), (ConcreteCategory.hom f) x ∈ (U' : Set Y))
    (hV : ∀ x ∈ (V : Set X), (ConcreteCategory.hom f) x ∈ (V' : Set Y)) :
    twoOpenCoverSmallChains R U V hUV ⟶ twoOpenCoverSmallChains R U' V' hUV' where
  f n := ModuleCat.ofHom
    ((singularChainMap R f n).hom.restrict (push_mem_small f hUV hUV' hU hV n))
  comm' i j hij := by
    have hij' : j + 1 = i := hij
    subst hij'
    unfold twoOpenCoverSmallChains
    rw [smallChainComplex_d, smallChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact singularChainMap_boundary_apply R f j (Subtype.val
      (p := fun c : singularChainGroup R X (j + 1) =>
        c ∈ smallChainSubmodule R X (twoSetCover U V hUV) (j + 1)) c)

theorem smallMap_ι (hU : ∀ x ∈ (U : Set X), (ConcreteCategory.hom f) x ∈ (U' : Set Y))
    (hV : ∀ x ∈ (V : Set X), (ConcreteCategory.hom f) x ∈ (V' : Set Y)) :
    smallMap R f hUV hUV' hU hV ≫ smallChainsInclusion R Y (twoSetCover U' V' hUV')
      = smallChainsInclusion R X (twoSetCover U V hUV) ≫ chMap R f := by
  degreewise

variable (R) in
/-- The map of short exact sequences. -/
def mvMap (hU : ∀ x ∈ (U : Set X), (ConcreteCategory.hom f) x ∈ (U' : Set Y))
    (hV : ∀ x ∈ (V : Set X), (ConcreteCategory.hom f) x ∈ (V' : Set Y)) :
    mvShortComplex R U V hUV ⟶ mvShortComplex R U' V' hUV' where
  τ₁ := suppMap R f (S := (U : Set X) ∩ (V : Set X)) (T := (U' : Set Y) ∩ (V' : Set Y))
    fun x hx => ⟨hU x hx.1, hV x hx.2⟩
  τ₂ := biprod.map (suppMap R f hU) (suppMap R f hV)
  τ₃ := smallMap R f hUV hUV' hU hV
  comm₁₂ := by
    have h₁ : suppMap R f (S := (U : Set X) ∩ (V : Set X)) (T := (U' : Set Y) ∩ (V' : Set Y))
        (fun x hx => ⟨hU x hx.1, hV x hx.2⟩) ≫ mvInclUV_U R U' V'
        = mvInclUV_U R U V ≫ suppMap R f hU := by
      degreewise
    have h₂ : suppMap R f (S := (U : Set X) ∩ (V : Set X)) (T := (U' : Set Y) ∩ (V' : Set Y))
        (fun x hx => ⟨hU x hx.1, hV x hx.2⟩) ≫ mvInclUV_V R U' V'
        = mvInclUV_V R U V ≫ suppMap R f hV := by
      degreewise
    show _ ≫ biprod.lift (mvInclUV_U R U' V') (-(mvInclUV_V R U' V'))
      = biprod.lift (mvInclUV_U R U V) (-(mvInclUV_V R U V)) ≫ _
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.map_fst,
        biprod.lift_fst_assoc, h₁]
    · rw [Category.assoc, biprod.lift_snd, Category.assoc, biprod.map_snd,
        biprod.lift_snd_assoc, Preadditive.comp_neg, Preadditive.neg_comp, h₂]
  comm₂₃ := by
    have h₁ : suppMap R f hU ≫ mvInclU_small R U' V' hUV'
        = mvInclU_small R U V hUV ≫ smallMap R f hUV hUV' hU hV := by
      degreewise
    have h₂ : suppMap R f hV ≫ mvInclV_small R U' V' hUV'
        = mvInclV_small R U V hUV ≫ smallMap R f hUV hUV' hU hV := by
      degreewise
    show _ ≫ biprod.desc (mvInclU_small R U' V' hUV') (mvInclV_small R U' V' hUV')
      = biprod.desc (mvInclU_small R U V hUV) (mvInclV_small R U V hUV) ≫ _
    apply biprod.hom_ext'
    · rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc, h₁]
    · rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc, h₂]

end Covers

/-! ## 5. A subset of `X` inside another one -/

section Pieces

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The part of `S` in the subspace `W`, as a subset of `W`. -/
abbrev inside (W S : Set X) : Set (TopCat.of W) := (Subtype.val ⁻¹' S : Set W)

/-- For `S ⊆ W`, the subspace `S` of `X` is the subspace `inside W S` of `W`. -/
def pieceHomeo {S W : Set X} (h : S ⊆ W) : S ≃ₜ (inside W S : Set (TopCat.of W)) where
  toFun x := ⟨⟨x.1, h x.2⟩, x.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

/-- The chains of `S` are the chains of `W` supported in `S`. -/
def piece {S W : Set X} (h : S ⊆ W) :
    singularChainComplex ℤ (TopCat.of S) ≅ subChainComplex ℤ (TopCat.of W) (inside W S) :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ ℤ)).mapIso (TopCat.isoOfHomeo (X := TopCat.of S)
        (Y := TopCat.of ↥(inside W S)) (pieceHomeo h)) ≪≫
    asIso (subChainCorestrict ℤ (TopCat.of W) (inside W S))

theorem piece_ι {S W : Set X} (h : S ⊆ W) :
    (piece h).hom ≫ suppι ℤ (TopCat.of W) (inside W S)
      = chMap ℤ (TopCat.ofHom (restrictMap (ContinuousMap.id X) (mapsTo_id_of_subset h))) := by
  show (chMap ℤ (TopCat.isoOfHomeo (X := TopCat.of S) (Y := TopCat.of ↥(inside W S))
      (pieceHomeo h)).hom
    ≫ subChainCorestrict ℤ (TopCat.of W) (inside W S)) ≫ suppι ℤ (TopCat.of W) (inside W S) = _
  rw [Category.assoc, corestrict_ι, ← chMap_comp]
  rfl

/-- `piece` commutes with the map induced by `f : X → Y`. -/
theorem piece_natural (f : C(X, Y)) {S W : Set X} {S' W' : Set Y} (h : S ⊆ W) (h' : S' ⊆ W')
    (hS : Set.MapsTo f S S') (hW : Set.MapsTo f W W') :
    (piece h).hom ≫ suppMap ℤ (TopCat.ofHom (restrictMap f hW)) (S := inside W S)
        (T := inside W' S') (fun _ hx => hS hx)
      = chMap ℤ (TopCat.ofHom (restrictMap f hS)) ≫ (piece h').hom := by
  rw [← cancel_mono (suppι ℤ (TopCat.of W') (inside W' S')), Category.assoc, Category.assoc,
    suppMap_ι, ← Category.assoc, piece_ι, piece_ι, ← chMap_comp, ← chMap_comp]
  rfl

/-- `piece` commutes with inclusions. -/
theorem piece_incl {S T W : Set X} (hST : S ⊆ T) (hT : T ⊆ W) :
    (piece (hST.trans hT)).hom ≫ subChainInclusion (R := ℤ) (X := TopCat.of W) (inside W S)
        (inside W T) (fun _ hx => hST hx)
      = chMap ℤ (TopCat.ofHom (restrictMap (ContinuousMap.id X) (mapsTo_id_of_subset hST)))
        ≫ (piece hT).hom := by
  rw [← cancel_mono (suppι ℤ (TopCat.of W) (inside W T)), Category.assoc, Category.assoc,
    subChainInclusion_ι, piece_ι, piece_ι, ← chMap_comp]
  rfl

end Pieces

/-! ## 6. Mayer-Vietoris for two open subsets -/

section MayerVietoris

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {U V : Set X} {U' V' : Set Y}

/-- An open subset, seen in the subspace `W`. -/
abbrev insideOpen (W : Set X) {U : Set X} (hU : IsOpen U) : Opens (TopCat.of W) :=
  ⟨inside W U, hU.preimage continuous_subtypeVal⟩

theorem insideOpen_sup (hU : IsOpen U) (hV : IsOpen V) :
    insideOpen (U ∪ V) hU ⊔ insideOpen (U ∪ V) hV = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  rcases (show ↥(U ∪ V) from x).2 with h | h
  · exact (le_sup_left : insideOpen (U ∪ V) hU ≤ _) h
  · exact (le_sup_right : insideOpen (U ∪ V) hV ≤ _) h

/-- The chains of `U ∩ V`, as the first term of the Mayer-Vietoris sequence of `U ∪ V`. -/
def interPiece (hU : IsOpen U) (hV : IsOpen V) :
    singularChainComplex ℤ (TopCat.of ↥(U ∩ V)) ≅
      subChainComplex ℤ (TopCat.of ↥(U ∪ V)) ((insideOpen (U ∪ V) hU : Set (TopCat.of ↥(U ∪ V)))
        ∩ (insideOpen (U ∪ V) hV : Set (TopCat.of ↥(U ∪ V)))) :=
  piece (S := U ∩ V) (W := U ∪ V) fun _ hx => Or.inl hx.1

/-- The inclusion of the small chains of `U ∪ V` into its chains. -/
abbrev smallι (hU : IsOpen U) (hV : IsOpen V) :
    twoOpenCoverSmallChains ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
      (insideOpen_sup hU hV) ⟶ singularChainComplex ℤ (TopCat.of ↥(U ∪ V)) :=
  smallChainsInclusion ℤ (TopCat.of ↥(U ∪ V))
    (twoSetCover (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV) (insideOpen_sup hU hV))

theorem smallι_bijective (hU : IsOpen U) (hV : IsOpen V) (i : ℕ) :
    Function.Bijective (hc i (smallι hU hV)) := by
  have h : IsIso (HomologicalComplex.homologyMap (smallι hU hV) i) :=
    smallChains_inclusion_homology_iso ℤ (TopCat.of ↥(U ∪ V))
      (twoSetCover (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV) (insideOpen_sup hU hV)) i
  exact (ConcreteCategory.isIso_iff_bijective
    (HomologicalComplex.homologyMap (smallι hU hV) i)).1 h

theorem down_rel (i : ℕ) : (ComplexShape.down ℕ).Rel (i + 1) i := by
  simp [ComplexShape.down_Rel]

/-- The boundary map on small chains. -/
abbrev smallδ (hU : IsOpen U) (hV : IsOpen V) (i : ℕ) :
    (twoOpenCoverSmallChains ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
      (insideOpen_sup hU hV)).homology (i + 1) →ₗ[ℤ]
    (subChainComplex ℤ (TopCat.of ↥(U ∪ V))
      ((insideOpen (U ∪ V) hU : Set (TopCat.of ↥(U ∪ V)))
        ∩ (insideOpen (U ∪ V) hV : Set (TopCat.of ↥(U ∪ V))))).homology i :=
  ((mvShortExact ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
    (insideOpen_sup hU hV)).δ (i + 1) i (down_rel i)).hom

/-- **The boundary map of Mayer-Vietoris**, `H_{i+1}(U ∪ V) → H_i(U ∩ V)`. -/
def mvδ (i : ℕ) (hU : IsOpen U) (hV : IsOpen V) :
    Homology (i + 1) ↥(U ∪ V) ⟶ Homology i ↥(U ∩ V) :=
  ModuleCat.ofHom ((hc i (interPiece hU hV).inv).comp ((smallδ hU hV i).comp
    (LinearEquiv.ofBijective _ (smallι_bijective hU hV (i + 1))).symm.toLinearMap))

/-- The description of `mvδ` by a small representative. -/
theorem mvδ_spec (i : ℕ) (hU : IsOpen U) (hV : IsOpen V)
    (b : (twoOpenCoverSmallChains ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
      (insideOpen_sup hU hV)).homology (i + 1)) :
    hc i (interPiece hU hV).hom ((mvδ i hU hV).hom (hc (i + 1) (smallι hU hV) b))
      = smallδ hU hV i b := by
  have h : (LinearEquiv.ofBijective _ (smallι_bijective hU hV (i + 1))).symm
      (hc (i + 1) (smallι hU hV) b) = b :=
    (LinearEquiv.ofBijective _ (smallι_bijective hU hV (i + 1))).symm_apply_apply b
  show hc i (interPiece hU hV).hom (hc i (interPiece hU hV).inv (smallδ hU hV i
    ((LinearEquiv.ofBijective _ (smallι_bijective hU hV (i + 1))).symm
      (hc (i + 1) (smallι hU hV) b)))) = _
  rw [h, hc_inv_hom]

/-- The inclusion `U → U ∪ V` through small chains. -/
theorem setIncl_left_eq (i : ℕ) (hU : IsOpen U) (hV : IsOpen V) (u : Homology i U) :
    (setIncl i (Set.subset_union_left : U ⊆ U ∪ V)).hom u
      = hc i (smallι hU hV) (hc i (mvInclU_small ℤ (insideOpen (U ∪ V) hU)
        (insideOpen (U ∪ V) hV) (insideOpen_sup hU hV))
        (hc i (piece (Set.subset_union_left : U ⊆ U ∪ V)).hom u)) := by
  have e : chMap ℤ (TopCat.ofHom (restrictMap (ContinuousMap.id X)
      (mapsTo_id_of_subset (Set.subset_union_left : U ⊆ U ∪ V))))
      = (piece (Set.subset_union_left : U ⊆ U ∪ V)).hom
        ≫ (mvInclU_small ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
          (insideOpen_sup hU hV) ≫ smallι hU hV) := by
    rw [← piece_ι]
    exact congrArg (fun φ => (piece (Set.subset_union_left : U ⊆ U ∪ V)).hom ≫ φ)
      (toSmall_ι _ _ _).symm
  rw [setIncl_hom, e]
  exact (hc_comp i _ _ u).trans (hc_comp i _ _ _)

/-- The inclusion `V → U ∪ V` through small chains. -/
theorem setIncl_right_eq (i : ℕ) (hU : IsOpen U) (hV : IsOpen V) (v : Homology i V) :
    (setIncl i (Set.subset_union_right : V ⊆ U ∪ V)).hom v
      = hc i (smallι hU hV) (hc i (mvInclV_small ℤ (insideOpen (U ∪ V) hU)
        (insideOpen (U ∪ V) hV) (insideOpen_sup hU hV))
        (hc i (piece (Set.subset_union_right : V ⊆ U ∪ V)).hom v)) := by
  have e : chMap ℤ (TopCat.ofHom (restrictMap (ContinuousMap.id X)
      (mapsTo_id_of_subset (Set.subset_union_right : V ⊆ U ∪ V))))
      = (piece (Set.subset_union_right : V ⊆ U ∪ V)).hom
        ≫ (mvInclV_small ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
          (insideOpen_sup hU hV) ≫ smallι hU hV) := by
    rw [← piece_ι]
    exact congrArg (fun φ => (piece (Set.subset_union_right : V ⊆ U ∪ V)).hom ≫ φ)
      (toSmall_ι _ _ _).symm
  rw [setIncl_hom, e]
  exact (hc_comp i _ _ v).trans (hc_comp i _ _ _)

/-- The inclusion `U ∩ V → U` in the Mayer-Vietoris sequence. -/
theorem piece_setIncl_inter_left (i : ℕ) (hU : IsOpen U) (hV : IsOpen V)
    (w : Homology i ↥(U ∩ V)) :
    hc i (piece (Set.subset_union_left : U ⊆ U ∪ V)).hom
        ((setIncl i (Set.inter_subset_left : U ∩ V ⊆ U)).hom w)
      = hc i (mvInclUV_U ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV))
        (hc i (interPiece hU hV).hom w) := by
  rw [setIncl_hom, ← hc_comp, ← hc_comp]
  exact congrArg (fun φ => hc i φ w)
    (piece_incl (Set.inter_subset_left : U ∩ V ⊆ U) (Set.subset_union_left : U ⊆ U ∪ V)).symm

/-- The inclusion `U ∩ V → V` in the Mayer-Vietoris sequence. -/
theorem piece_setIncl_inter_right (i : ℕ) (hU : IsOpen U) (hV : IsOpen V)
    (w : Homology i ↥(U ∩ V)) :
    hc i (piece (Set.subset_union_right : V ⊆ U ∪ V)).hom
        ((setIncl i (Set.inter_subset_right : U ∩ V ⊆ V)).hom w)
      = hc i (mvInclUV_V ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV))
        (hc i (interPiece hU hV).hom w) := by
  rw [setIncl_hom, ← hc_comp, ← hc_comp]
  exact congrArg (fun φ => hc i φ w)
    (piece_incl (Set.inter_subset_right : U ∩ V ⊆ V) (Set.subset_union_right : V ⊆ U ∪ V)).symm

/-- **Exactness at `H_{i+1}(U ∪ V)`**: a class with boundary `0` comes from the two pieces. -/
theorem exists_of_mvδ_eq_zero (i : ℕ) (hU : IsOpen U) (hV : IsOpen V)
    (a : Homology (i + 1) ↥(U ∪ V)) (ha : (mvδ i hU hV).hom a = 0) :
    ∃ (u : Homology (i + 1) U) (v : Homology (i + 1) V),
      (setIncl (i + 1) (Set.subset_union_left : U ⊆ U ∪ V)).hom u
        + (setIncl (i + 1) (Set.subset_union_right : V ⊆ U ∪ V)).hom v = a := by
  obtain ⟨b, rfl⟩ := (smallι_bijective hU hV (i + 1)).2 a
  have hb : smallδ hU hV i b = 0 := by
    rw [← mvδ_spec, ha, map_zero]
  obtain ⟨y, hy'⟩ : ∃ y : (subChainComplex ℤ (TopCat.of ↥(U ∪ V))
      (insideOpen (U ∪ V) hU : Set (TopCat.of ↥(U ∪ V))) ⊞ subChainComplex ℤ (TopCat.of ↥(U ∪ V))
      (insideOpen (U ∪ V) hV : Set (TopCat.of ↥(U ∪ V)))).homology (i + 1),
      hc (i + 1) (mvRightChainMap ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
        (insideOpen_sup hU hV)) y = b :=
    (ShortComplex.moduleCat_exact_iff _).1
      (mvHomology_exact_X ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
        (insideOpen_sup hU hV) (i + 1) i (down_rel i)) b hb
  refine ⟨hc (i + 1) (piece (Set.subset_union_left : U ⊆ U ∪ V)).inv (hc (i + 1) biprod.fst y),
    hc (i + 1) (piece (Set.subset_union_right : V ⊆ U ∪ V)).inv (hc (i + 1) biprod.snd y), ?_⟩
  rw [setIncl_left_eq (i + 1) hU hV, setIncl_right_eq (i + 1) hU hV, hc_inv_hom, hc_inv_hom,
    ← map_add (hc (i + 1) (smallι hU hV))]
  refine congrArg (hc (i + 1) (smallι hU hV)) ?_
  rw [← hy']
  conv_rhs => rw [← hc_biprod (i + 1) y]
  rw [map_add, ← hc_comp (i + 1) biprod.inl, ← hc_comp (i + 1) biprod.inr]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact congrArg (fun φ => hc (i + 1) φ _) (biprod.inl_desc _ _).symm
  · exact congrArg (fun φ => hc (i + 1) φ _) (biprod.inr_desc _ _).symm

/-- **Exactness at `H_i(U ∩ V)`**: a class that dies in `U` and in `V` is a boundary. -/
theorem exists_mvδ_eq (i : ℕ) (hU : IsOpen U) (hV : IsOpen V) (w : Homology i ↥(U ∩ V))
    (h₁ : (setIncl i (Set.inter_subset_left : U ∩ V ⊆ U)).hom w = 0)
    (h₂ : (setIncl i (Set.inter_subset_right : U ∩ V ⊆ V)).hom w = 0) :
    ∃ a : Homology (i + 1) ↥(U ∪ V), (mvδ i hU hV).hom a = w := by
  have e₁ := piece_setIncl_inter_left i hU hV w
  have e₂ := piece_setIncl_inter_right i hU hV w
  rw [h₁, map_zero] at e₁
  rw [h₂, map_zero] at e₂
  have h0 : hc i (mvLeftChainMap ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
      (insideOpen_sup hU hV)) (hc i (interPiece hU hV).hom w) = 0 := by
    rw [← hc_biprod i (hc i (mvLeftChainMap ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
      (insideOpen_sup hU hV)) (hc i (interPiece hU hV).hom w)),
      ← hc_comp i _ biprod.fst, ← hc_comp i _ biprod.snd]
    have f₁ : mvLeftChainMap ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
        (insideOpen_sup hU hV) ≫ biprod.fst
        = mvInclUV_U ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV) := biprod.lift_fst _ _
    have f₂ : mvLeftChainMap ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
        (insideOpen_sup hU hV) ≫ biprod.snd
        = -mvInclUV_V ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV) := biprod.lift_snd _ _
    rw [f₁, f₂, hc_neg, ← e₁, ← e₂, neg_zero, map_zero, map_zero, add_zero]
  obtain ⟨b, hb'⟩ : ∃ b : (twoOpenCoverSmallChains ℤ (insideOpen (U ∪ V) hU)
      (insideOpen (U ∪ V) hV) (insideOpen_sup hU hV)).homology (i + 1),
      smallδ hU hV i b = hc i (interPiece hU hV).hom w :=
    (ShortComplex.moduleCat_exact_iff _).1
      (mvHomology_exact_inter ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
        (insideOpen_sup hU hV) (i + 1) i (down_rel i)) (hc i (interPiece hU hV).hom w) h0
  refine ⟨hc (i + 1) (smallι hU hV) b, hc_iso_injective i (interPiece hU hV) ?_⟩
  rw [mvδ_spec, hb']

/-- **Exactness at `H_i(U) ⊕ H_i(V)`**: classes that agree in `U ∪ V` come from `U ∩ V`. -/
theorem exists_of_setIncl_eq (i : ℕ) (hU : IsOpen U) (hV : IsOpen V) (u : Homology i U)
    (v : Homology i V)
    (h : (setIncl i (Set.subset_union_left : U ⊆ U ∪ V)).hom u
      = (setIncl i (Set.subset_union_right : V ⊆ U ∪ V)).hom v) :
    ∃ w : Homology i ↥(U ∩ V), (setIncl i (Set.inter_subset_left : U ∩ V ⊆ U)).hom w = u ∧
      (setIncl i (Set.inter_subset_right : U ∩ V ⊆ V)).hom w = v := by
  obtain ⟨p, hp⟩ : ∃ p : (subChainComplex ℤ (TopCat.of ↥(U ∪ V))
      (insideOpen (U ∪ V) hU : Set (TopCat.of ↥(U ∪ V)))).homology i,
      p = hc i (piece (Set.subset_union_left : U ⊆ U ∪ V)).hom u := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : (subChainComplex ℤ (TopCat.of ↥(U ∪ V))
      (insideOpen (U ∪ V) hV : Set (TopCat.of ↥(U ∪ V)))).homology i,
      q = hc i (piece (Set.subset_union_right : V ⊆ U ∪ V)).hom v := ⟨_, rfl⟩
  rw [setIncl_left_eq i hU hV, setIncl_right_eq i hU hV, ← hp, ← hq] at h
  have h' := (smallι_bijective hU hV i).1 h
  have h0 : hc i (mvRightChainMap ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
      (insideOpen_sup hU hV)) (hc i biprod.inl p - hc i biprod.inr q) = 0 := by
    have f₁ : biprod.inl ≫ mvRightChainMap ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
        (insideOpen_sup hU hV) = mvInclU_small ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
        (insideOpen_sup hU hV) := biprod.inl_desc _ _
    have f₂ : biprod.inr ≫ mvRightChainMap ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
        (insideOpen_sup hU hV) = mvInclV_small ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
        (insideOpen_sup hU hV) := biprod.inr_desc _ _
    rw [map_sub, ← hc_comp, ← hc_comp, f₁, f₂]
    exact sub_eq_zero.2 h'
  obtain ⟨w', hw⟩ : ∃ w' : (subChainComplex ℤ (TopCat.of ↥(U ∪ V))
      ((insideOpen (U ∪ V) hU : Set (TopCat.of ↥(U ∪ V)))
        ∩ (insideOpen (U ∪ V) hV : Set (TopCat.of ↥(U ∪ V))))).homology i,
      hc i (mvLeftChainMap ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
        (insideOpen_sup hU hV)) w' = hc i biprod.inl p - hc i biprod.inr q :=
    (ShortComplex.moduleCat_exact_iff _).1
      (mvHomology_exact_sum ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
        (insideOpen_sup hU hV) i) (hc i biprod.inl p - hc i biprod.inr q) h0
  have k₁ : hc i (mvInclUV_U ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)) w' = p := by
    have f₁ : mvLeftChainMap ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
        (insideOpen_sup hU hV) ≫ biprod.fst
        = mvInclUV_U ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV) := biprod.lift_fst _ _
    rw [← f₁, hc_comp, hw, map_sub, ← hc_comp, ← hc_comp, biprod.inl_fst, biprod.inr_fst, hc_id,
      hc_zero, sub_zero]
  have k₂ : hc i (mvInclUV_V ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)) w' = q := by
    have f₂ : mvLeftChainMap ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
        (insideOpen_sup hU hV) ≫ biprod.snd
        = -mvInclUV_V ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV) := biprod.lift_snd _ _
    have k : -hc i (mvInclUV_V ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)) w' = -q := by
      rw [← hc_neg, ← f₂, hc_comp, hw, map_sub, ← hc_comp, ← hc_comp, biprod.inl_snd,
        biprod.inr_snd, hc_id, hc_zero, zero_sub]
    exact neg_injective k
  refine ⟨hc i (interPiece hU hV).inv w', ?_, ?_⟩
  · apply hc_iso_injective i (piece (Set.subset_union_left : U ⊆ U ∪ V))
    rw [piece_setIncl_inter_left i hU hV, hc_inv_hom, k₁, hp]
  · apply hc_iso_injective i (piece (Set.subset_union_right : V ⊆ U ∪ V))
    rw [piece_setIncl_inter_right i hU hV, hc_inv_hom, k₂, hq]

/-- **Naturality of the boundary map.** -/
theorem mvδ_natural (i : ℕ) (f : C(X, Y)) (hU : IsOpen U) (hV : IsOpen V) (hU' : IsOpen U')
    (hV' : IsOpen V') (h₁ : Set.MapsTo f U U') (h₂ : Set.MapsTo f V V') :
    setMap (i + 1) f (h₁.union_union h₂) ≫ mvδ i hU' hV'
      = mvδ i hU hV ≫ setMap i f (h₁.inter_inter h₂) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  obtain ⟨b, rfl⟩ := (smallι_bijective hU hV (i + 1)).2 a
  apply hc_iso_injective i (interPiece hU' hV')
  let F : TopCat.of ↥(U ∪ V) ⟶ TopCat.of ↥(U' ∪ V') :=
    TopCat.ofHom (restrictMap f (h₁.union_union h₂))
  have hFU : ∀ x ∈ (insideOpen (U ∪ V) hU : Set (TopCat.of ↥(U ∪ V))),
      (ConcreteCategory.hom F) x ∈ (insideOpen (U' ∪ V') hU' : Set (TopCat.of ↥(U' ∪ V'))) :=
    fun _ hx => h₁ hx
  have hFV : ∀ x ∈ (insideOpen (U ∪ V) hV : Set (TopCat.of ↥(U ∪ V))),
      (ConcreteCategory.hom F) x ∈ (insideOpen (U' ∪ V') hV' : Set (TopCat.of ↥(U' ∪ V'))) :=
    fun _ hx => h₂ hx
  have e₁ : (setMap (i + 1) f (h₁.union_union h₂)).hom (hc (i + 1) (smallι hU hV) b)
      = hc (i + 1) (smallι hU' hV') (hc (i + 1) (smallMap ℤ F (insideOpen_sup hU hV)
        (insideOpen_sup hU' hV') hFU hFV) b) := by
    calc (setMap (i + 1) f (h₁.union_union h₂)).hom (hc (i + 1) (smallι hU hV) b)
        = hc (i + 1) (smallι hU hV ≫ chMap ℤ F) b := (hc_comp (i + 1) _ (chMap ℤ F) b).symm
      _ = hc (i + 1) (smallMap ℤ F (insideOpen_sup hU hV) (insideOpen_sup hU' hV') hFU hFV
            ≫ smallι hU' hV') b := congrArg (fun φ => hc (i + 1) φ b)
          (smallMap_ι F (insideOpen_sup hU hV) (insideOpen_sup hU' hV') hFU hFV).symm
      _ = _ := hc_comp (i + 1) _ _ b
  have e₂ : smallδ hU' hV' i (hc (i + 1) (smallMap ℤ F (insideOpen_sup hU hV)
      (insideOpen_sup hU' hV') hFU hFV) b)
      = hc i (mvMap ℤ F (insideOpen_sup hU hV) (insideOpen_sup hU' hV') hFU hFV).τ₁
        (smallδ hU hV i b) :=
    (congrArg (fun m => m.hom b) (HomologicalComplex.HomologySequence.δ_naturality
      (mvMap ℤ F (insideOpen_sup hU hV) (insideOpen_sup hU' hV') hFU hFV)
      (mvShortExact ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV) (insideOpen_sup hU hV))
      (mvShortExact ℤ (insideOpen (U' ∪ V') hU') (insideOpen (U' ∪ V') hV')
        (insideOpen_sup hU' hV')) (i + 1) i (down_rel i))).symm
  have e₃ : ∀ w : Homology i ↥(U ∩ V),
      hc i (interPiece hU' hV').hom ((setMap i f (h₁.inter_inter h₂)).hom w)
        = hc i (mvMap ℤ F (insideOpen_sup hU hV) (insideOpen_sup hU' hV') hFU hFV).τ₁
          (hc i (interPiece hU hV).hom w) := by
    intro w
    have e := piece_natural f (S := U ∩ V) (W := U ∪ V) (S' := U' ∩ V') (W' := U' ∪ V')
      (fun _ hx => Or.inl hx.1) (fun _ hx => Or.inl hx.1) (h₁.inter_inter h₂)
      (h₁.union_union h₂)
    rw [setMap_hom]
    refine (hc_comp i _ _ w).symm.trans ((congrArg (fun φ => hc i φ w) e.symm).trans ?_)
    exact hc_comp i _ _ w
  show hc i (interPiece hU' hV').hom ((mvδ i hU' hV').hom
      ((setMap (i + 1) f (h₁.union_union h₂)).hom (hc (i + 1) (smallι hU hV) b)))
    = hc i (interPiece hU' hV').hom ((setMap i f (h₁.inter_inter h₂)).hom
      ((mvδ i hU hV).hom (hc (i + 1) (smallι hU hV) b)))
  rw [e₁, mvδ_spec, e₂, e₃, mvδ_spec]

/-! ## 7. Consequences -/

theorem isZero_homology_union (i : ℕ) (hU : IsOpen U) (hV : IsOpen V)
    (h₁ : IsZero (Homology (i + 1) U)) (h₂ : IsZero (Homology (i + 1) V))
    (h₀ : IsZero (Homology i ↥(U ∩ V))) : IsZero (Homology (i + 1) ↥(U ∪ V)) := by
  have := ModuleCat.subsingleton_of_isZero h₁
  have := ModuleCat.subsingleton_of_isZero h₂
  have := ModuleCat.subsingleton_of_isZero h₀
  have h : ∀ a : Homology (i + 1) ↥(U ∪ V), a = 0 := fun a => by
    obtain ⟨u, v, rfl⟩ := exists_of_mvδ_eq_zero i hU hV a (Subsingleton.elim _ _)
    rw [Subsingleton.elim u 0, Subsingleton.elim v 0, map_zero, map_zero, add_zero]
  have : Subsingleton (Homology (i + 1) ↥(U ∪ V)) := ⟨fun a b => (h a).trans (h b).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- If `H_{i+1}(U ∪ V) = 0`, a class of `U ∩ V` that dies in `U` and in `V` is `0`. -/
theorem eq_zero_of_setIncl_eq_zero (i : ℕ) (hU : IsOpen U) (hV : IsOpen V)
    (h : IsZero (Homology (i + 1) ↥(U ∪ V))) (w : Homology i ↥(U ∩ V))
    (h₁ : (setIncl i (Set.inter_subset_left : U ∩ V ⊆ U)).hom w = 0)
    (h₂ : (setIncl i (Set.inter_subset_right : U ∩ V ⊆ V)).hom w = 0) : w = 0 := by
  have := ModuleCat.subsingleton_of_isZero h
  obtain ⟨a, rfl⟩ := exists_mvδ_eq i hU hV w h₁ h₂
  rw [Subsingleton.elim a 0, map_zero]

theorem isZero_homology_inter (i : ℕ) (hU : IsOpen U) (hV : IsOpen V)
    (h : IsZero (Homology (i + 1) ↥(U ∪ V))) (h₁ : IsZero (Homology i U))
    (h₂ : IsZero (Homology i V)) : IsZero (Homology i ↥(U ∩ V)) := by
  have := ModuleCat.subsingleton_of_isZero h₁
  have := ModuleCat.subsingleton_of_isZero h₂
  have h : ∀ a : Homology i ↥(U ∩ V), a = 0 := fun a =>
    eq_zero_of_setIncl_eq_zero i hU hV h a (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have : Subsingleton (Homology i ↥(U ∩ V)) := ⟨fun a b => (h a).trans (h b).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- If `U`, `V` have no homology in degrees `i` and `i + 1`, the boundary map is an isomorphism. -/
theorem isIso_mvδ (i : ℕ) (hU : IsOpen U) (hV : IsOpen V) (hU₁ : IsZero (Homology (i + 1) U))
    (hV₁ : IsZero (Homology (i + 1) V)) (hU₀ : IsZero (Homology i U))
    (hV₀ : IsZero (Homology i V)) : IsIso (mvδ i hU hV) := by
  have := ModuleCat.subsingleton_of_isZero hU₁
  have := ModuleCat.subsingleton_of_isZero hV₁
  have := ModuleCat.subsingleton_of_isZero hU₀
  have := ModuleCat.subsingleton_of_isZero hV₀
  refine (ConcreteCategory.isIso_iff_bijective (mvδ i hU hV)).2 ⟨?_, fun w => ?_⟩
  · refine (injective_iff_map_eq_zero (mvδ i hU hV).hom).2 fun a ha => ?_
    obtain ⟨u, v, rfl⟩ := exists_of_mvδ_eq_zero i hU hV a ha
    rw [Subsingleton.elim u 0, Subsingleton.elim v 0, map_zero, map_zero, add_zero]
  · exact exists_mvδ_eq i hU hV w (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- **Excision** in the form that is needed: for a closed `A` inside an open `V`, the inclusion
`V ∩ Aᶜ → Aᶜ` is an isomorphism on `H_k` if `H_k(V)`, `H_k(X)` and `H_{k+1}(X)` vanish. -/
theorem isIso_excision (k : ℕ) {V A : Set X} (hV : IsOpen V) (hA : IsClosed A) (hAV : A ⊆ V)
    (h₁ : IsZero (Homology (k + 1) X)) (h₀ : IsZero (Homology k X))
    (hVk : IsZero (Homology k V)) :
    IsIso (setIncl k (Set.inter_subset_right : V ∩ Aᶜ ⊆ Aᶜ)) := by
  have hW : V ∪ Aᶜ = Set.univ :=
    Set.eq_univ_of_forall fun x => (em (x ∈ A)).imp (fun h => hAV h) id
  have := ModuleCat.subsingleton_of_isZero (isZero_homology_of_eq_univ h₀ hW)
  have := ModuleCat.subsingleton_of_isZero hVk
  refine (ConcreteCategory.isIso_iff_bijective
    (setIncl k (Set.inter_subset_right : V ∩ Aᶜ ⊆ Aᶜ))).2 ⟨?_, fun b => ?_⟩
  · exact (injective_iff_map_eq_zero
      (setIncl k (Set.inter_subset_right : V ∩ Aᶜ ⊆ Aᶜ)).hom).2 fun w hw =>
        eq_zero_of_setIncl_eq_zero k hV hA.isOpen_compl (isZero_homology_of_eq_univ h₁ hW) w
          (Subsingleton.elim _ _) hw
  · obtain ⟨w, -, hw⟩ := exists_of_setIncl_eq k hV hA.isOpen_compl 0 b (Subsingleton.elim _ _)
    exact ⟨w, hw⟩

end MayerVietoris

end

end DegreeOneSelfMap.Construction
