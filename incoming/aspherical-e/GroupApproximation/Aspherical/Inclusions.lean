import GroupApproximation.HopfDegreeOne.SubspaceHomology

/-!
# Inclusions that are isomorphisms on homology

`InclIso i S T` says that `S ⊆ T` and that the inclusion is an isomorphism `H_i(S; ℤ) → H_i(T; ℤ)`.

* `InclIso.of_map`, `InclIso.of_homeo`: such a statement can be pulled back along a map that is an
  isomorphism on homology.
* `InclIso.of_chain`: if `S₁ ⊆ S₂ ⊆ S₃ ⊆ S₄` and the inclusions `S₁ → S₃` and `S₂ → S₄` are
  isomorphisms, then so is `S₃ → S₄`.
* `InclIso.union`: if `U`, `V` and `U ∩ V` have the homology of `P`, then so has `U ∪ V`.
* `isZero_of_excision`: if `U ⊆ P` and `P` has no homology, and `U` and `P` differ only inside an
  open set `O` without homology, in which they have the same homology, then `U` has no homology.
-/

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace GroupApproximation.Aspherical

open CategoryTheory CategoryTheory.Limits
open GroupApproximation.HopfDegreeOne
open GroupApproximation.ThirdParty.HamSandwich.SphereOddDegree
open scoped unitInterval

noncomputable section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-! ## 1. Maps between subspaces -/

theorem bijective_of_isIso {M N : ModuleCat.{0} ℤ} (m : M ⟶ N) (h : IsIso m) :
    Function.Bijective m.hom :=
  (ConcreteCategory.isIso_iff_bijective m).1 h

theorem setMap_setMap (i : ℕ) (f : C(X, Y)) (g : C(Y, Z)) {S : Set X} {T : Set Y} {R : Set Z}
    (h : Set.MapsTo f S T) (h' : Set.MapsTo g T R) (x : Homology i S) :
    (setMap i g h').hom ((setMap i f h).hom x) = (setMap i (g.comp f) (h'.comp h)).hom x :=
  congrArg (fun m => m.hom x) (setMap_comp i f g h h')

/-- The inclusion of a set in itself. -/
theorem setIncl_self (i : ℕ) {S : Set X} (h : S ⊆ S) (x : Homology i S) :
    (setIncl i h).hom x = x := by
  have e : setIncl i h = 𝟙 (Homology i S) := homologyMap_id i
  rw [e]
  rfl

/-- A homotopy that keeps `S` inside `T` does not change the map `H_i(S) → H_i(T)`. -/
theorem setMap_eq_of_homotopy (i : ℕ) {f g : C(X, Y)} {S : Set X} {T : Set Y}
    (hf : Set.MapsTo f S T) (hg : Set.MapsTo g S T) (H : I × X → Y) (hH : Continuous H)
    (h₀ : ∀ x, H (0, x) = f x) (h₁ : ∀ x, H (1, x) = g x)
    (hm : ∀ t, ∀ x ∈ S, H (t, x) ∈ T) : setMap i f hf = setMap i g hg :=
  homologyMap_eq_of_homotopic i (Nonempty.intro {
    toFun := fun p : I × S => (⟨H (p.1, (p.2 : X)), hm p.1 p.2 p.2.2⟩ : T)
    continuous_toFun := (hH.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun x => Subtype.ext (h₀ x)
    map_one_left := fun x => Subtype.ext (h₁ x) })

/-- A homeomorphism of the spaces that takes `S` onto `T`. -/
theorem bijective_setMap_homeo (i : ℕ) (e : X ≃ₜ Y) {S : Set X} {T : Set Y}
    (h : ∀ x, x ∈ S ↔ e x ∈ T) :
    Function.Bijective
      (setMap i (⟨e, e.continuous⟩ : C(X, Y)) (S := S) (T := T) fun x hx => (h x).1 hx).hom := by
  have hinv : ∀ y : T, e.symm (y : Y) ∈ S := fun y =>
    (h _).2 (by rw [e.apply_symm_apply]; exact y.2)
  refine bijective_of_isIso _ (isIso_setMap i _ _
    (⟨fun y : T => (⟨e.symm (y : Y), hinv y⟩ : S),
      (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(T, S)) ?_ ?_)
  · exact homotopic_of_eq (ContinuousMap.ext fun x => Subtype.ext (e.symm_apply_apply (x : X)))
  · exact homotopic_of_eq (ContinuousMap.ext fun y => Subtype.ext (e.apply_symm_apply (y : Y)))

/-! ## 2. The predicate -/

/-- `S ⊆ T`, and the inclusion is an isomorphism on homology in degree `i`. -/
structure InclIso (i : ℕ) (S T : Set X) : Prop where
  subset : S ⊆ T
  bijective : Function.Bijective (setIncl i subset).hom

theorem InclIso.isIso {i : ℕ} {S T : Set X} (h : InclIso i S T) : IsIso (setIncl i h.1) :=
  (ConcreteCategory.isIso_iff_bijective (setIncl i h.1)).2 h.2

theorem InclIso.of_isIso {i : ℕ} {S T : Set X} {h : S ⊆ T} (hi : IsIso (setIncl i h)) :
    InclIso i S T := ⟨h, bijective_of_isIso _ hi⟩

/-- `InclIso` can be pulled back along a map that is an isomorphism on both sets. -/
theorem InclIso.of_map {i : ℕ} (f : C(X, Y)) {S T : Set X} {S' T' : Set Y} (hST : S ⊆ T)
    (hS : Set.MapsTo f S S') (hT : Set.MapsTo f T T')
    (bS : Function.Bijective (setMap i f hS).hom) (bT : Function.Bijective (setMap i f hT).hom)
    (h : InclIso i S' T') : InclIso i S T := by
  obtain ⟨h', b⟩ := h
  refine ⟨hST, ?_⟩
  have e : (setMap i f hT).hom ∘ (setIncl i hST).hom = (setIncl i h').hom ∘ (setMap i f hS).hom :=
    funext fun x => (setMap_setMap i (ContinuousMap.id X) f (mapsTo_id_of_subset hST) hT x).trans
      (setMap_setMap i f (ContinuousMap.id Y) hS (mapsTo_id_of_subset h') x).symm
  refine (Function.Bijective.of_comp_iff' bT _).1 ?_
  rw [e]
  exact b.comp bS

theorem InclIso.of_homeo {i : ℕ} (e : X ≃ₜ Y) {S T : Set X} {S' T' : Set Y}
    (hS : ∀ x, x ∈ S ↔ e x ∈ S') (hT : ∀ x, x ∈ T ↔ e x ∈ T') (h : InclIso i S' T') :
    InclIso i S T :=
  h.of_map (⟨e, e.continuous⟩ : C(X, Y)) (fun x hx => (hT x).2 (h.1 ((hS x).1 hx)))
    (fun x hx => (hS x).1 hx) (fun x hx => (hT x).1 hx) (bijective_setMap_homeo i e hS)
    (bijective_setMap_homeo i e hT)

/-- Four sets, two isomorphisms that overlap. -/
theorem InclIso.of_chain {i : ℕ} {S₁ S₂ S₃ S₄ : Set X} (h₁₂ : S₁ ⊆ S₂) (h₂₃ : S₂ ⊆ S₃)
    (h₃₄ : S₃ ⊆ S₄) (h₁₃ : InclIso i S₁ S₃) (h₂₄ : InclIso i S₂ S₄) : InclIso i S₃ S₄ := by
  obtain ⟨h, b⟩ := h₁₃
  obtain ⟨h', b'⟩ := h₂₄
  refine ⟨h₃₄, ?_, fun z => ?_⟩
  · refine (injective_iff_map_eq_zero (setIncl i h₃₄).hom).2 fun y hy => ?_
    obtain ⟨a, rfl⟩ := b.2 y
    have e₁ : (setIncl i h₂₃).hom ((setIncl i h₁₂).hom a) = (setIncl i h).hom a :=
      setIncl_setIncl i h₁₂ h₂₃ a
    have e₂ : (setIncl i h').hom ((setIncl i h₁₂).hom a) = 0 := by
      refine (setIncl_setIncl i h₂₃ h₃₄ _).symm.trans ?_
      rw [e₁]
      exact hy
    have e₃ : (setIncl i h₁₂).hom a = 0 := b'.1 (e₂.trans (map_zero _).symm)
    rw [← e₁, e₃, map_zero]
  · obtain ⟨y, hy⟩ := b'.2 z
    exact ⟨(setIncl i h₂₃).hom y, (setIncl_setIncl i h₂₃ h₃₄ y).trans hy⟩

/-! ## 3. Mayer-Vietoris: boundaries die in both pieces -/

section MayerVietoris

variable {U V P O : Set X}

theorem setIncl_mvδ_left (i : ℕ) (hU : IsOpen U) (hV : IsOpen V)
    (a : Homology (i + 1) ↥(U ∪ V)) :
    (setIncl i (Set.inter_subset_left : U ∩ V ⊆ U)).hom ((mvδ i hU hV).hom a) = 0 := by
  obtain ⟨b, rfl⟩ := (smallι_bijective hU hV (i + 1)).2 a
  have h₀ : hc i (mvLeftChainMap ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
      (insideOpen_sup hU hV)) (smallδ hU hV i b) = 0 :=
    congrArg (fun m => m.hom b) ((mvShortExact ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
      (insideOpen_sup hU hV)).δ_comp (i + 1) i (down_rel i))
  have f₁ : mvLeftChainMap ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
      (insideOpen_sup hU hV) ≫ biprod.fst
      = mvInclUV_U ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV) := biprod.lift_fst _ _
  have h₁ : hc i (mvInclUV_U ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV))
      (smallδ hU hV i b) = 0 := by
    rw [← f₁, hc_comp, h₀, map_zero]
  apply hc_iso_injective i (piece (Set.subset_union_left : U ⊆ U ∪ V))
  rw [piece_setIncl_inter_left i hU hV, mvδ_spec, h₁, map_zero]

theorem setIncl_mvδ_right (i : ℕ) (hU : IsOpen U) (hV : IsOpen V)
    (a : Homology (i + 1) ↥(U ∪ V)) :
    (setIncl i (Set.inter_subset_right : U ∩ V ⊆ V)).hom ((mvδ i hU hV).hom a) = 0 := by
  obtain ⟨b, rfl⟩ := (smallι_bijective hU hV (i + 1)).2 a
  have h₀ : hc i (mvLeftChainMap ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
      (insideOpen_sup hU hV)) (smallδ hU hV i b) = 0 :=
    congrArg (fun m => m.hom b) ((mvShortExact ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
      (insideOpen_sup hU hV)).δ_comp (i + 1) i (down_rel i))
  have f₂ : mvLeftChainMap ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV)
      (insideOpen_sup hU hV) ≫ biprod.snd
      = -mvInclUV_V ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV) := biprod.lift_snd _ _
  have h₁ : hc i (mvInclUV_V ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV))
      (smallδ hU hV i b) = 0 := by
    have k : -hc i (mvInclUV_V ℤ (insideOpen (U ∪ V) hU) (insideOpen (U ∪ V) hV))
        (smallδ hU hV i b) = 0 := by
      rw [← hc_neg, ← f₂, hc_comp, h₀, map_zero]
    exact neg_eq_zero.1 k
  apply hc_iso_injective i (piece (Set.subset_union_right : V ⊆ U ∪ V))
  rw [piece_setIncl_inter_right i hU hV, mvδ_spec, h₁, map_zero]

/-- Naturality of the boundary map for inclusions. -/
theorem setIncl_mvδ {U' V' : Set X} (i : ℕ) (hU : IsOpen U) (hV : IsOpen V) (hU' : IsOpen U')
    (hV' : IsOpen V') (h₁ : U ⊆ U') (h₂ : V ⊆ V') (a : Homology (i + 1) ↥(U ∪ V)) :
    (setIncl i (Set.inter_subset_inter h₁ h₂)).hom ((mvδ i hU hV).hom a)
      = (mvδ i hU' hV').hom ((setIncl (i + 1) (Set.union_subset_union h₁ h₂)).hom a) :=
  (congrArg (fun m => m.hom a) (mvδ_natural i (ContinuousMap.id X) hU hV hU' hV'
    (mapsTo_id_of_subset h₁) (mapsTo_id_of_subset h₂))).symm

/-! ## 4. Two consequences -/

/-- If `U`, `V` and `U ∩ V` have the homology of `P`, then so has `U ∪ V`. -/
theorem InclIso.union {i : ℕ} (hU : IsOpen U) (hV : IsOpen V) (hP : IsOpen P)
    (h₁ : InclIso (i + 1) U P) (h₂ : InclIso (i + 1) V P) (h₃ : InclIso (i + 1) (U ∩ V) P)
    (h₀ : InclIso i (U ∩ V) P) : InclIso (i + 1) (U ∪ V) P := by
  obtain ⟨hUP, b₁⟩ := h₁
  obtain ⟨hVP, b₂⟩ := h₂
  obtain ⟨hIP, b₃⟩ := h₃
  obtain ⟨hIP', b₀⟩ := h₀
  refine ⟨Set.union_subset hUP hVP, ?_, fun p => ?_⟩
  · refine (injective_iff_map_eq_zero (setIncl (i + 1) (Set.union_subset hUP hVP)).hom).2
      fun a ha => ?_
    -- the boundary of `a` vanishes, because it vanishes in `P`
    have z₁ : (setIncl (i + 1) (Set.union_subset_union hUP hVP)).hom a = 0 :=
      (setIncl_setIncl (i + 1) (Set.union_subset hUP hVP)
        (Set.subset_union_left : P ⊆ P ∪ P) a).symm.trans (by rw [ha, map_zero])
    have z₂ : (setIncl i (Set.inter_subset_inter hUP hVP)).hom ((mvδ i hU hV).hom a) = 0 := by
      rw [setIncl_mvδ i hU hV hP hP hUP hVP a, z₁, map_zero]
    have z₃ : (mvδ i hU hV).hom a = 0 := by
      refine b₀.1 (Eq.trans ?_ (map_zero (setIncl i hIP').hom).symm)
      exact (setIncl_setIncl i (Set.inter_subset_inter hUP hVP)
        (Set.inter_subset_left : P ∩ P ⊆ P) _).symm.trans (by rw [z₂, map_zero])
    obtain ⟨u, v, rfl⟩ := exists_of_mvδ_eq_zero i hU hV a z₃
    -- the two parts of `a` come from one class of `U ∩ V`
    have huv : (setIncl (i + 1) hUP).hom u + (setIncl (i + 1) hVP).hom v = 0 := by
      have e := ha
      rw [map_add, setIncl_setIncl, setIncl_setIncl] at e
      exact e
    obtain ⟨w, hw⟩ := b₃.2 ((setIncl (i + 1) hUP).hom u)
    have w₁ : (setIncl (i + 1) (Set.inter_subset_left : U ∩ V ⊆ U)).hom w = u :=
      b₁.1 ((setIncl_setIncl (i + 1) _ hUP w).trans hw)
    have w₂ : (setIncl (i + 1) (Set.inter_subset_right : U ∩ V ⊆ V)).hom w = -v := by
      refine b₂.1 ((setIncl_setIncl (i + 1) _ hVP w).trans (hw.trans ?_))
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left huv
    have hI : U ∩ V ⊆ U ∪ V := fun _ hx => Or.inl hx.1
    have e₁ : (setIncl (i + 1) (Set.subset_union_left : U ⊆ U ∪ V)).hom u
        = (setIncl (i + 1) hI).hom w :=
      (congrArg (setIncl (i + 1) (Set.subset_union_left : U ⊆ U ∪ V)).hom w₁.symm).trans
        (setIncl_setIncl (i + 1) _ _ w)
    have e₂ : (setIncl (i + 1) (Set.subset_union_right : V ⊆ U ∪ V)).hom v
        = -(setIncl (i + 1) hI).hom w := by
      have e := setIncl_setIncl (i + 1) (Set.inter_subset_right : U ∩ V ⊆ V)
        (Set.subset_union_right : V ⊆ U ∪ V) w
      rw [w₂, map_neg] at e
      exact neg_eq_iff_eq_neg.1 e
    rw [e₁, e₂, add_neg_cancel]
  · obtain ⟨u, hu⟩ := b₁.2 p
    exact ⟨(setIncl (i + 1) (Set.subset_union_left : U ⊆ U ∪ V)).hom u,
      (setIncl_setIncl (i + 1) _ _ u).trans hu⟩

/-- Let `U ⊆ P` be open sets that differ only inside the open set `O`.  If `P` and `O` have no
homology in degree `j`, and `U ∩ O → P ∩ O` is an isomorphism, then `U` has no homology in degree
`j`. -/
theorem isZero_of_excision {j : ℕ} (hU : IsOpen U) (hP : IsOpen P) (hO : IsOpen O) (hUP : U ⊆ P)
    (hcov : P ∪ O ⊆ U ∪ O) (hPz : IsZero (Homology j P)) (hOz : IsZero (Homology j O))
    (hi : InclIso j (U ∩ O) (P ∩ O)) : IsZero (Homology j U) := by
  haveI := ModuleCat.subsingleton_of_isZero hPz
  haveI := ModuleCat.subsingleton_of_isZero hOz
  obtain ⟨hI, b⟩ := hi
  have h : ∀ q : Homology j U, q = 0 := fun q => by
    have hPU : P ⊆ U ∪ O := Set.subset_union_left.trans hcov
    have q₀ : (setIncl j hUP).hom q = 0 := Subsingleton.elim _ _
    have q₁ : (setIncl j (Set.subset_union_left : U ⊆ U ∪ O)).hom q
        = (setIncl j (Set.subset_union_right : O ⊆ U ∪ O)).hom 0 :=
      (setIncl_setIncl j hUP hPU q).symm.trans (by rw [q₀, map_zero, map_zero])
    obtain ⟨w, hwU, -⟩ := exists_of_setIncl_eq j hU hO q 0 q₁
    -- the image of `w` in `P ∩ O` is a boundary, and it comes from a boundary in `U ∩ O`
    obtain ⟨s, hs⟩ := exists_mvδ_eq j hP hO ((setIncl j hI).hom w) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _)
    have hs₀ : (setIncl (j + 1) (Set.union_subset_union hUP (Set.Subset.refl O))).hom
        ((setIncl (j + 1) hcov).hom s) = s :=
      (setIncl_setIncl (j + 1) hcov _ s).trans (setIncl_self (j + 1) _ s)
    have e : (mvδ j hU hO).hom ((setIncl (j + 1) hcov).hom s) = w := by
      refine b.1 ?_
      refine (setIncl_mvδ j hU hO hP hO hUP (Set.Subset.refl O) _).trans ?_
      rw [hs₀, hs]
    rw [← hwU, ← e]
    exact setIncl_mvδ_left j hU hO _
  haveI : Subsingleton (Homology j U) := ⟨fun a b => (h a).trans (h b).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

end MayerVietoris

end

end GroupApproximation.Aspherical
