import GroupApproximation.HopfDegreeOne.Basic
import GroupApproximation.HopfDegreeOne.Boxes

/-!
# The top homology of the double, and maps that cover the open top once

Let `D` be a compact connected domain in `ℝ^(k+1)` that is a union of at most `k` boxes, `k ≥ 1`,
and let `M` be its double, a closed manifold of dimension `k + 1`.

* `Domain.homology_double`: `H_(k+1)(M; ℤ) ≅ ℤ`.
* `Domain.isIso_of_coversTopOnce`: if `f : M → M` takes a part of the open top homeomorphically onto
  the open top, and nothing else lands there, then `f` is an isomorphism on `H_(k+1)(M; ℤ)`.
* `Domain.hasDegreeOne_comp_self`: then `f ∘ f` has degree one.

No relative homology is used.  For a point `y` of the open top `V` the boundary map of
Mayer-Vietoris for `M = (M ∖ {y}) ∪ V` is an isomorphism `H_(k+1)(M) → H_k(V ∖ {y})`
(`isIso_mvδ_point`).  It commutes with `f`, and `f` is a homeomorphism near the one preimage of `y`
(`isIso_of_onePreimage`).  That `V`, and `M` without a large closed part of `V`, have no homology in
degrees `k` and `k + 1` follows by pushing them along the field `D.dir` into a union of at most `k`
open convex sets (`Domain.isZero_openTop`, `Domain.isZero_compl_topCore`).

The number of boxes enters only through these open sets.  `Domain.AcyclicFrom d` says that there are
such sets without homology from degree `d` on, and `Domain.AcyclicFrom.homology_double` and its
neighbours are the three results with `d` in place of the number of boxes.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Topology

namespace GroupApproximation.HopfDegreeOne

/-! ## Isomorphisms in commutative triangles -/

section Triangles

variable {C : Type*} [Category C] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}

theorem isIso_first (w : f ≫ g = h) (hg : IsIso g) (hh : IsIso h) : IsIso f := by
  have hf : f = h ≫ inv g := by rw [← w, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [hf]
  infer_instance

theorem isIso_second (w : f ≫ g = h) (hf : IsIso f) (hh : IsIso h) : IsIso g := by
  have hg : g = inv f ≫ h := by rw [← w, IsIso.inv_hom_id_assoc]
  rw [hg]
  infer_instance

theorem isIso_third (w : f ≫ g = h) (hf : IsIso f) (hg : IsIso g) : IsIso h := by
  rw [← w]
  infer_instance

end Triangles

/-! ## Maps on homology -/

theorem compl_singleton_union {X : Type} {V : Set X} {y : X} (hy : y ∈ V) :
    ({y}ᶜ : Set X) ∪ V = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  rcases eq_or_ne x y with rfl | hx
  · exact Or.inr hy
  · exact Or.inl hx

section Homology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- If the identity of `X` factors up to homotopy through a space without homology in degree `i`,
then `X` has none. -/
theorem isZero_of_factor (r : C(X, Y)) (s : C(Y, X)) (h : (s.comp r).Homotopic (.id X)) {i : ℕ}
    (hY : IsZero (Homology i Y)) : IsZero (Homology i X) := by
  have h₁ : homologyMap i r ≫ homologyMap i s = 𝟙 (Homology i X) := by
    rw [← homologyMap_comp, homologyMap_eq_of_homotopic i h, homologyMap_id]
  rw [IsZero.iff_id_eq_zero, ← h₁, hY.eq_zero_of_tgt (homologyMap i r), zero_comp]

/-- A map `S → T` with a continuous inverse is an isomorphism on homology. -/
theorem isIso_setMap_of_inverse {f : C(X, Y)} {S : Set X} {T : Set Y} (h : Set.MapsTo f S T)
    (g : C(T, S)) (hfg : ∀ t : T, f (g t) = t) (hgf : ∀ s : S, g ⟨f s, h s.2⟩ = s) (i : ℕ) :
    IsIso (setMap i f h) :=
  isIso_setMap i f h g (homotopic_of_eq (ContinuousMap.ext hgf))
    (homotopic_of_eq (ContinuousMap.ext fun t ↦ Subtype.ext (hfg t)))

/-- An embedding `S → T` that is onto is an isomorphism on homology. -/
theorem isIso_setMap_of_isEmbedding {f : C(X, Y)} {S : Set X} {T : Set Y} (h : Set.MapsTo f S T)
    (hf : IsEmbedding (S.restrict f)) (hsurj : Set.SurjOn f S T) (i : ℕ) :
    IsIso (setMap i f h) := by
  have he : IsEmbedding (h.restrict f S T) := hf.codRestrict T fun x ↦ h x.2
  let e : S ≃ₜ T := he.toHomeomorphOfSurjective fun t ↦ by
    obtain ⟨s, hs, hst⟩ := hsurj t.2
    exact ⟨⟨s, hs⟩, Subtype.ext hst⟩
  exact isIso_setMap_of_inverse h ⟨e.symm, e.symm.continuous⟩
    (fun t ↦ congrArg Subtype.val (e.apply_symm_apply t)) (fun s ↦ e.symm_apply_apply s) i

theorem isIso_setMap_id_of_eq_univ {S T : Set X} (h : Set.MapsTo (ContinuousMap.id X) S T)
    (hS : S = Set.univ) (i : ℕ) : IsIso (setMap i (.id X) h) := by
  subst hS
  obtain rfl : T = Set.univ := Set.eq_univ_of_forall fun x ↦ h (Set.mem_univ x)
  exact isIso_setMap_of_inverse h (.id _) (fun _ ↦ rfl) (fun _ ↦ rfl) i

/-- The inclusion of a subset, as a continuous map. -/
def valMap (S : Set X) : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩

theorem setMap_comp_valMap (f : C(X, Y)) {S : Set X} {T : Set Y} (h : Set.MapsTo f S T) (i : ℕ) :
    setMap i f h ≫ homologyMap i (valMap T) = homologyMap i (valMap S) ≫ homologyMap i f :=
  (homologyMap_comp i (restrictMap f h) (valMap T)).symm.trans (homologyMap_comp i (valMap S) f)

end Homology

/-! ## The square of an automorphism of `ℤ` -/

theorem apply_apply_of_surjective (L : ℤ →ₗ[ℤ] ℤ) (h : Function.Surjective L) (x : ℤ) :
    L (L x) = x := by
  have hlin : ∀ x : ℤ, L x = x * L 1 := fun x ↦ by
    have h₁ := L.map_smul x 1
    rwa [smul_eq_mul, mul_one, smul_eq_mul] at h₁
  obtain ⟨u, hu⟩ := h 1
  rw [hlin, mul_comm] at hu
  rw [hlin (L x), hlin x]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hu with h₁ | h₁ <;> rw [h₁] <;> ring

theorem comp_self_of_iso {A : ModuleCat.{0} ℤ} (e : A ≅ ModuleCat.of ℤ ℤ) (φ : A ⟶ A)
    (hφ : IsIso φ) : φ ≫ φ = 𝟙 A := by
  let ψ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := e.inv ≫ φ ≫ e.hom
  have hψ : IsIso ψ := inferInstanceAs (IsIso (e.inv ≫ φ ≫ e.hom))
  have h₁ : ψ ≫ ψ = 𝟙 (ModuleCat.of ℤ ℤ) := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    exact apply_apply_of_surjective ψ.hom ((ConcreteCategory.isIso_iff_bijective ψ).1 hψ).2 x
  have h₂ : φ ≫ φ = e.hom ≫ (ψ ≫ ψ) ≫ e.inv := by simp [ψ]
  rw [h₂, h₁, Category.id_comp, e.hom_inv_id]

/-! ## The boundary map at a point -/

section Chart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type} [TopologicalSpace M]

/-- Let `p : M → E` be an open embedding on the open set `V`, and let `V` have no homology in degree
`k`.  For `A ⊆ V` with closed image `B` the map `V ∖ A → E ∖ B` is an isomorphism on `H_k`. -/
theorem isIso_setMap_compl {V A : Set M} {B : Set E} {p : C(M, E)}
    (hp : IsOpenEmbedding (V.restrict p)) (hAV : A ⊆ V) (hB : p '' A = B) (hBc : IsClosed B)
    {k : ℕ} (hk : 1 ≤ k) (hV₀ : IsZero (Homology k V)) (h : Set.MapsTo p (Aᶜ ∩ V) Bᶜ) :
    IsIso (setMap k p h) := by
  subst hB
  have hopen : IsOpen (p '' V) := by
    rw [← Set.range_restrict]
    exact hp.isOpen_range
  have hV₁ : IsZero (Homology k ↥(p '' V)) := by
    have h₁ := isIso_setMap_of_isEmbedding (Set.mapsTo_image p V) hp.isEmbedding
      (Set.surjOn_image p V) k
    exact hV₀.of_iso (asIso (setMap k p (Set.mapsTo_image p V))).symm
  have h₁ : Set.MapsTo p (Aᶜ ∩ V) (p '' V ∩ (p '' A)ᶜ) := fun x hx ↦ ⟨⟨x, hx.2, rfl⟩, h hx⟩
  have h₂ : IsEmbedding ((Aᶜ ∩ V).restrict p) :=
    hp.isEmbedding.comp (IsEmbedding.inclusion Set.inter_subset_right)
  have h₃ : Set.SurjOn p (Aᶜ ∩ V) (p '' V ∩ (p '' A)ᶜ) := by
    rintro _ ⟨⟨x, hx, rfl⟩, hxA⟩
    exact ⟨x, ⟨fun hA ↦ hxA ⟨x, hA, rfl⟩, hx⟩, rfl⟩
  exact isIso_third (setMap_comp k p (.id E) h₁ (mapsTo_id_of_subset Set.inter_subset_right))
    (isIso_setMap_of_isEmbedding h₁ h₂ h₃ k)
    (isIso_excision k hopen hBc (Set.image_mono hAV)
      (isZero_homology_of_contractible (by omega)) (isZero_homology_of_contractible hk) hV₁)

variable [T1Space M]

/-- **The boundary map at a point `y ∈ A ⊆ V`.**  If `V` and `M ∖ A` have no homology in degrees `k`
and `k + 1`, and `E ∖ p(A) → E ∖ {p y}` is an isomorphism on `H_k`, then so is
`δ : H_(k+1)(M) → H_k(V ∖ {y})`. -/
theorem isIso_mvδ_point {V A : Set M} {B : Set E} {p : C(M, E)} (hV : IsOpen V) (hA : IsClosed A)
    (hp : IsOpenEmbedding (V.restrict p)) (hAV : A ⊆ V) (hB : p '' A = B) (hBc : IsClosed B)
    {k : ℕ} (hk : 1 ≤ k) (hV₀ : IsZero (Homology k V)) (hV₁ : IsZero (Homology (k + 1) V))
    (hA₀ : IsZero (Homology k ↥(Aᶜ))) (hA₁ : IsZero (Homology (k + 1) ↥(Aᶜ))) {y : M} (hy : y ∈ A)
    (hBy : Bᶜ ⊆ ({p y} : Set E)ᶜ) (hiso : IsIso (setIncl k hBy)) :
    IsIso (mvδ k (isOpen_compl_singleton (x := y)) hV) := by
  have hinj : Set.InjOn p V := Set.injOn_iff_injective.2 hp.injective
  have h₁ : Set.MapsTo (ContinuousMap.id M) Aᶜ {y}ᶜ := by
    intro x hx hxy
    have hxy' : x = y := hxy
    exact hx (hxy'.symm ▸ hy)
  have h₂ : Set.MapsTo (ContinuousMap.id M) V V := fun _ hx ↦ hx
  have hcov : Aᶜ ∪ V = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    by_cases hx : x ∈ A
    · exact Or.inr (hAV hx)
    · exact Or.inl hx
  have mA : Set.MapsTo p (Aᶜ ∩ V) Bᶜ := by
    rintro x ⟨hxA, hxV⟩ hxB
    rw [← hB] at hxB
    obtain ⟨z, hz, hzx⟩ := hxB
    have hzx' : z = x := hinj (hAV hz) hxV hzx
    exact hxA (hzx' ▸ hz)
  have my : Set.MapsTo p ({y}ᶜ ∩ V) ({p y} : Set E)ᶜ := fun x hx hxy ↦
    hx.1 (hinj hx.2 (hAV hy) hxy)
  have e₁ := isIso_setMap_compl hp hAV hB hBc hk hV₀ mA
  have e₂ := isIso_setMap_compl hp (Set.singleton_subset_iff.2 (hAV hy)) Set.image_singleton
    isClosed_singleton hk hV₀ my
  have e₃ : IsIso (setMap k (ContinuousMap.id M) (h₁.inter_inter h₂)) :=
    isIso_first (setMap_comp k (.id M) p (h₁.inter_inter h₂) my) e₂
      (isIso_third (setMap_comp k p (.id E) mA (mapsTo_id_of_subset hBy)) e₁ hiso)
  exact isIso_second (mvδ_natural k (.id M) hA.isOpen_compl hV isOpen_compl_singleton hV h₁ h₂)
    (isIso_setMap_id_of_eq_univ _ hcov _)
    (isIso_third rfl (isIso_mvδ k hA.isOpen_compl hV hA₁ hV₁ hA₀ hV₀) e₃)

/-- **A map that covers `V` once.**  Let the preimage of `V` under `f` lie in `V`, let `f` have a
continuous inverse `g` over `V`, and let all boundary maps at points of `V` be isomorphisms.  Then
`f` is an isomorphism on `H_(k+1)(M)`. -/
theorem isIso_of_onePreimage {V : Set M} {p : C(M, E)} (hV : IsOpen V)
    (hp : IsOpenEmbedding (V.restrict p)) {k : ℕ} (hk : 1 ≤ k) (hV₀ : IsZero (Homology k V))
    (hδ : ∀ y ∈ V, IsIso (mvδ k (isOpen_compl_singleton (x := y)) hV))
    (f : C(M, M)) (hsub : f ⁻¹' V ⊆ V) (g : C(V, M)) (hfg : ∀ x : V, f (g x) = x)
    (hgf : ∀ q (hq : f q ∈ V), g ⟨f q, hq⟩ = q) (hne : V.Nonempty) :
    IsIso (homologyMap (k + 1) f) := by
  have hinj : Set.InjOn p V := Set.injOn_iff_injective.2 hp.injective
  obtain ⟨y, hy⟩ := hne
  obtain ⟨y', hgy⟩ : ∃ y', g ⟨y, hy⟩ = y' := ⟨_, rfl⟩
  have hfy : f y' = y := by
    rw [← hgy]
    exact hfg ⟨y, hy⟩
  obtain ⟨V', hV'def⟩ : ∃ V', f ⁻¹' V = V' := ⟨_, rfl⟩
  have hV' : IsOpen V' := by
    rw [← hV'def]
    exact hV.preimage f.continuous
  have mf : Set.MapsTo f V' V := fun x hx ↦ by
    rw [← hV'def] at hx
    exact hx
  have mf' : ∀ x, f x ∈ V → x ∈ V' := fun x hx ↦ by
    rw [← hV'def]
    exact hx
  have hsub' : V' ⊆ V := by
    rw [← hV'def]
    exact hsub
  have hy' : y' ∈ V' := mf' y' (by rw [hfy]; exact hy)
  -- `V'` is a copy of `V`, so it has no homology in degree `k`
  have hmem : ∀ x : V, g x ∈ V' := fun x ↦ mf' _ (by rw [hfg x]; exact x.2)
  have hV'₀ : IsZero (Homology k V') := by
    have h₁ := isIso_setMap_of_inverse mf ⟨fun x ↦ ⟨g x, hmem x⟩, g.continuous.subtype_mk hmem⟩ hfg
      (fun s ↦ Subtype.ext (hgf s (mf s.2))) k
    exact hV₀.of_iso (asIso (setMap k f mf))
  have hp' : IsOpenEmbedding (V'.restrict p) :=
    hp.comp (IsOpenEmbedding.inclusion hsub' (hV'.preimage continuous_subtype_val))
  -- the boundary map at `y'` for the smaller open set `V'`
  have my : Set.MapsTo p ({y'}ᶜ ∩ V) ({p y'} : Set E)ᶜ := fun x hx hxy ↦
    hx.1 (hinj hx.2 (hsub' hy') hxy)
  have my' : Set.MapsTo p ({y'}ᶜ ∩ V') ({p y'} : Set E)ᶜ := fun x hx ↦ my ⟨hx.1, hsub' hx.2⟩
  have h₁ : Set.MapsTo (ContinuousMap.id M) ({y'}ᶜ : Set M) {y'}ᶜ := fun _ hx ↦ hx
  have h₂ : Set.MapsTo (ContinuousMap.id M) V' V := mapsTo_id_of_subset hsub'
  have hcov : ({y'}ᶜ : Set M) ∪ V' = Set.univ := compl_singleton_union hy'
  have hcov' : ({y}ᶜ : Set M) ∪ V = Set.univ := compl_singleton_union hy
  have e₁ : IsIso (setMap k (ContinuousMap.id M) (h₁.inter_inter h₂)) :=
    isIso_first (setMap_comp k (.id M) p (h₁.inter_inter h₂) my)
      (isIso_setMap_compl hp (Set.singleton_subset_iff.2 (hsub' hy')) Set.image_singleton
        isClosed_singleton hk hV₀ my)
      (isIso_setMap_compl hp' (Set.singleton_subset_iff.2 hy') Set.image_singleton
        isClosed_singleton hk hV'₀ my')
  have e₂ : IsIso (mvδ k (isOpen_compl_singleton (x := y')) hV') :=
    isIso_first (mvδ_natural k (.id M) isOpen_compl_singleton hV' isOpen_compl_singleton hV
      h₁ h₂).symm e₁
      (isIso_third rfl (isIso_setMap_id_of_eq_univ _ hcov _) (hδ y' (hsub' hy')))
  -- `f` is a homeomorphism from `V' ∖ {y'}` to `V ∖ {y}`
  have m₁ : Set.MapsTo f ({y'}ᶜ : Set M) {y}ᶜ := by
    intro x hx hxy
    have hxy' : f x = y := hxy
    have hxV : f x ∈ V := by rw [hxy']; exact hy
    have h₃ : (⟨f x, hxV⟩ : V) = ⟨y, hy⟩ := Subtype.ext hxy'
    exact hx (((hgf x hxV).symm.trans (congrArg g h₃)).trans hgy)
  have hmem' : ∀ x : ({y}ᶜ ∩ V : Set M), g ⟨x, x.2.2⟩ ∈ ({y'}ᶜ ∩ V' : Set M) := fun x ↦ by
    refine ⟨fun hx ↦ x.2.1 ?_, hmem _⟩
    have hx' : g ⟨x, x.2.2⟩ = y' := hx
    exact (hfg ⟨x, x.2.2⟩).symm.trans ((congrArg f hx').trans hfy)
  have e₃ : IsIso (setMap k f (m₁.inter_inter mf)) :=
    isIso_setMap_of_inverse (m₁.inter_inter mf)
      ⟨fun x ↦ ⟨g ⟨x, x.2.2⟩, hmem' x⟩,
        (g.continuous.comp (continuous_subtype_val.subtype_mk fun x ↦ x.2.2)).subtype_mk hmem'⟩
      (fun x ↦ hfg ⟨x, x.2.2⟩) (fun s ↦ Subtype.ext (hgf s (mf s.2.2))) k
  have e₄ : IsIso (setMap (k + 1) f (m₁.union_union mf)) :=
    isIso_first (mvδ_natural k f isOpen_compl_singleton hV' isOpen_compl_singleton hV m₁ mf)
      (hδ y hy) (isIso_third rfl e₂ e₃)
  exact isIso_second (setMap_comp_valMap f (m₁.union_union mf) (k + 1)).symm
    (isIso_homologyMap_val _ hcov) (isIso_third rfl e₄ (isIso_homologyMap_val _ hcov'))

/-- If the boundary map at some point of `V` is an isomorphism, `H_(k+1)(M) ≅ ℤ`. -/
theorem nonempty_iso_of_mvδ [FiniteDimensional ℝ E] {V : Set M} {p : C(M, E)} (hV : IsOpen V)
    (hp : IsOpenEmbedding (V.restrict p)) {k : ℕ} (hE : Module.finrank ℝ E = k + 1) (hk : 1 ≤ k)
    (hV₀ : IsZero (Homology k V)) {y : M} (hy : y ∈ V)
    (hδ : IsIso (mvδ k (isOpen_compl_singleton (x := y)) hV)) :
    Nonempty (Homology (k + 1) M ≅ ModuleCat.of ℤ ℤ) := by
  have hinj : Set.InjOn p V := Set.injOn_iff_injective.2 hp.injective
  have my : Set.MapsTo p ({y}ᶜ ∩ V) ({p y} : Set E)ᶜ := fun x hx hxy ↦
    hx.1 (hinj hx.2 hy hxy)
  have e₁ : IsIso (homologyMap (k + 1) (valMap ({y}ᶜ ∪ V))) :=
    isIso_homologyMap_val _ (compl_singleton_union hy)
  have e₂ := isIso_setMap_compl hp (Set.singleton_subset_iff.2 hy) Set.image_singleton
    isClosed_singleton hk hV₀ my
  obtain ⟨e₃⟩ := nonempty_iso_int_compl_singleton hk hE (p y)
  exact ⟨(asIso (homologyMap (k + 1) (valMap ({y}ᶜ ∪ V)))).symm ≪≫
    asIso (mvδ k (isOpen_compl_singleton (x := y)) hV) ≪≫ asIso (setMap k p my) ≪≫ e₃⟩

end Chart

/-! ## The double of a domain -/

namespace Domain

variable {ι : Type} [Fintype ι] (D : Domain ι)

theorem double_cases (p : D.double) :
    D.H p.1.1 ≤ 0 ∧ |p.1.2| ≤ 1 ∧ (D.H p.1.1 = 0 ∨ p.1.2 = 1 ∨ p.1.2 = -1) := by
  have h : max (D.H p.1.1) (|p.1.2| - 1) = 0 := p.2
  have h₁ : D.H p.1.1 ≤ 0 := (le_max_left _ _).trans_eq h
  have h₂ : |p.1.2| - 1 ≤ 0 := (le_max_right _ _).trans_eq h
  refine ⟨h₁, by linarith, ?_⟩
  rcases le_total (|p.1.2| - 1) (D.H p.1.1) with h₃ | h₃
  · rw [max_eq_left h₃] at h
    exact Or.inl h
  · rw [max_eq_right h₃] at h
    exact Or.inr (eq_or_eq_neg_of_abs_eq (by linarith))

theorem top_mem {z : ι → ℝ} (hz : D.H z ≤ 0) : (z, (1 : ℝ)) ∈ D.double := by
  show max (D.H z) (|(1 : ℝ)| - 1) = 0
  rw [abs_one, sub_self, max_eq_right hz]

theorem bottom_mem {z : ι → ℝ} (hz : D.H z ≤ 0) : (z, (-1 : ℝ)) ∈ D.double := by
  show max (D.H z) (|(-1 : ℝ)| - 1) = 0
  rw [abs_neg, abs_one, sub_self, max_eq_right hz]

theorem side_mem {z : ι → ℝ} {y : ℝ} (hz : D.H z = 0) (hy : |y| ≤ 1) : (z, y) ∈ D.double := by
  show max (D.H z) (|y| - 1) = 0
  rw [hz, max_eq_left (show |y| - 1 ≤ 0 by linarith)]

/-- The projection of the double to `ℝ^(k+1)`. -/
def proj : C(D.double, ι → ℝ) where
  toFun p := p.1.1
  continuous_toFun := by fun_prop

/-- The part of the open top that lies over `{H ≤ -a}`. -/
def topCore (a : ℝ) : Set D.double := {p | D.H p.1.1 ≤ -a ∧ p.1.2 = 1}

theorem isOpen_openTop : IsOpen D.openTop := by
  have h : D.openTop = {p | D.H p.1.1 < 0} ∩ {p | 0 < p.1.2} := by
    ext p
    refine ⟨fun hp ↦ ⟨hp.1, ?_⟩, fun hp ↦ ⟨hp.1, ?_⟩⟩
    · show 0 < p.1.2
      rw [hp.2]
      exact one_pos
    · have h₁ : D.H p.1.1 < 0 := hp.1
      have h₂ : 0 < p.1.2 := hp.2
      rcases (D.double_cases p).2.2 with h₃ | h₃ | h₃
      · exact absurd h₃ h₁.ne
      · exact h₃
      · rw [h₃] at h₂
        linarith
  rw [h]
  exact IsOpen.inter (isOpen_lt (by fun_prop) continuous_const)
    (isOpen_lt continuous_const (by fun_prop))

theorem isClosed_topCore (a : ℝ) : IsClosed (D.topCore a) :=
  (isClosed_le (f := fun p : D.double ↦ D.H p.1.1) (by fun_prop) continuous_const).inter
    (isClosed_eq (f := fun p : D.double ↦ p.1.2) (by fun_prop) continuous_const)

theorem topCore_subset {a : ℝ} (ha : 0 < a) : D.topCore a ⊆ D.openTop := fun _ hp ↦
  ⟨lt_of_le_of_lt hp.1 (neg_lt_zero.2 ha), hp.2⟩

theorem proj_image_topCore {a : ℝ} (ha : 0 < a) : D.proj '' D.topCore a = {x | D.H x ≤ -a} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp.1
  · intro hx
    have hx' : D.H x ≤ -a := hx
    exact ⟨⟨(x, 1), D.top_mem (by linarith)⟩, ⟨hx', rfl⟩, rfl⟩

theorem isOpenEmbedding_proj : IsOpenEmbedding (D.openTop.restrict D.proj) := by
  refine ⟨IsEmbedding.of_comp (g := fun x : ι → ℝ ↦ (x, (1 : ℝ)))
    (D.proj.continuous.comp continuous_subtype_val) (by fun_prop) ?_, ?_⟩
  · have h : (fun x : ι → ℝ ↦ (x, (1 : ℝ))) ∘ D.openTop.restrict D.proj
        = Subtype.val ∘ (Subtype.val : D.openTop → D.double) :=
      funext fun p ↦ Prod.ext rfl p.2.2.symm
    rw [h]
    exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  · have h : Set.range (D.openTop.restrict D.proj) = {x | D.H x < 0} := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact p.2.1
      · intro hx
        exact ⟨⟨⟨(x, 1), D.top_mem (le_of_lt hx)⟩, hx, rfl⟩, rfl⟩
    rw [h]
    exact isOpen_lt D.H.continuous continuous_const

/-! ### Pushing inwards and outwards -/

/-- Pushing a point of the domain inwards along `dir`, until `H ≤ -a`. -/
theorem H_push {a s : ℝ} (ha : 0 < a) (hac : a ≤ D.c) (hs : 0 ≤ s) (hs₁ : s ≤ 1) {x : ι → ℝ}
    (hx : D.H x ≤ 0) : D.H (x + (-(s * max (D.H x + a) 0)) • D.dir x)
      = D.H x - s * max (D.H x + a) 0 := by
  rcases le_total (D.H x + a) 0 with h | h
  · rw [max_eq_right h, mul_zero, neg_zero, zero_smul, add_zero, sub_zero]
  · have h₁ := mul_le_of_le_one_left h hs₁
    have h₂ := mul_nonneg hs h
    have hc := D.c_pos
    rw [max_eq_left h, D.H_add_dir x (-(s * (D.H x + a))) (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩)]
    ring

theorem isConnected_le {a : ℝ} (ha : 0 < a) (hac : a ≤ D.c) (hD : _root_.IsConnected D.carrier) :
    _root_.IsConnected {x | D.H x ≤ -a} := by
  have h : (fun x ↦ x + (-(1 * max (D.H x + a) 0)) • D.dir x) '' D.carrier
      = {x | D.H x ≤ -a} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      show D.H (x + (-(1 * max (D.H x + a) 0)) • D.dir x) ≤ -a
      rw [D.H_push ha hac zero_le_one le_rfl hx]
      linarith [le_max_left (D.H x + a) 0]
    · intro hy
      have hy' : D.H y ≤ -a := hy
      refine ⟨y, show D.H y ≤ 0 by linarith, ?_⟩
      show y + (-(1 * max (D.H y + a) 0)) • D.dir y = y
      rw [max_eq_right (show D.H y + a ≤ 0 by linarith), mul_zero, neg_zero, zero_smul, add_zero]
  rw [← h]
  exact hD.image _ (Continuous.continuousOn (by fun_prop))

/-- `{H ≤ a}` lies in a union of `num` open convex sets inside `{H < a'}`, for `a < a'`. -/
theorem exists_open_boxes {a a' : ℝ} (ha : |a| ≤ D.c) (haa : a < a') :
    ∃ U : Fin D.num → Set (ι → ℝ), (∀ j, IsOpen (U j)) ∧ (∀ j, Convex ℝ (U j)) ∧
      (∀ x, D.H x ≤ a → x ∈ ⋃ j, U j) ∧ ∀ x ∈ ⋃ j, U j, D.H x < a' := by
  obtain ⟨l, u, hlu⟩ := D.boxes a ha
  have hopen : IsOpen {x | D.H x < a'} := isOpen_lt D.H.continuous continuous_const
  have h₁ : ∀ j, ∃ δ, 0 < δ ∧ Metric.thickening δ (Set.Icc (l j) (u j)) ⊆ {x | D.H x < a'} := by
    intro j
    refine isCompact_Icc.exists_thickening_subset_open hopen fun x hx ↦ ?_
    have h₂ : x ∈ {x | D.H x ≤ a} := by
      rw [hlu]
      exact Set.mem_iUnion.2 ⟨j, hx⟩
    exact lt_of_le_of_lt h₂ haa
  choose δ hδ hsub using h₁
  refine ⟨fun j ↦ Metric.thickening (δ j) (Set.Icc (l j) (u j)), fun j ↦ Metric.isOpen_thickening,
    fun j ↦ (convex_Icc _ _).thickening _, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h₂ : x ∈ {x | D.H x ≤ a} := hx
    rw [hlu] at h₂
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h₂
    exact Set.mem_iUnion.2 ⟨j, Metric.self_subset_thickening (hδ j) _ hj⟩
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
    exact hsub j hj

/-- Close to `D`, from inside and from outside, there are sets without homology in the positive
degrees from `d` on: one between `{H ≤ -c}` and `{H < 0}`, and one between `{H ≤ 0}` and
`{H < c}`. -/
structure AcyclicFrom (D : Domain ι) (d : ℕ) : Prop where
  inner : ∃ O : Set (ι → ℝ), (∀ x, D.H x ≤ -D.c → x ∈ O) ∧ (∀ x ∈ O, D.H x < 0) ∧
    ∀ i, d ≤ i → 1 ≤ i → IsZero (Homology i O)
  outer : ∃ O : Set (ι → ℝ), (∀ x, D.H x ≤ 0 → x ∈ O) ∧ (∀ x ∈ O, D.H x < D.c) ∧
    ∀ i, d ≤ i → 1 ≤ i → IsZero (Homology i O)

theorem acyclicFrom_num : D.AcyclicFrom D.num := by
  have hc := D.c_pos
  constructor
  · obtain ⟨U, hUo, hUc, hU₁, hU₂⟩ := D.exists_open_boxes (a := -D.c) (a' := 0)
      (by rw [abs_neg, abs_of_pos hc]) (by linarith)
    exact ⟨⋃ j, U j, hU₁, hU₂, fun i hi hi₁ ↦
      isZero_homology_iUnion_open hUo hUc (by rwa [Fintype.card_fin]) hi₁⟩
  · obtain ⟨U, hUo, hUc, hU₁, hU₂⟩ := D.exists_open_boxes (a := 0) (a' := D.c)
      (by rw [abs_zero]; exact hc.le) hc
    exact ⟨⋃ j, U j, hU₁, hU₂, fun i hi hi₁ ↦
      isZero_homology_iUnion_open hUo hUc (by rwa [Fintype.card_fin]) hi₁⟩

/-- The open top has no homology from degree `d` on. -/
theorem AcyclicFrom.isZero_openTop {D : Domain ι} {d : ℕ} (hH : D.AcyclicFrom d) {i : ℕ}
    (hi : d ≤ i) (hi₁ : 1 ≤ i) : IsZero (Homology i D.openTop) := by
  have hc := D.c_pos
  obtain ⟨O, hO₁, hO₂, hO⟩ := hH.inner
  have key : ∀ (s : unitInterval) (p : D.openTop),
      D.H (p.1.1.1 + (-((s : ℝ) * max (D.H p.1.1.1 + D.c) 0)) • D.dir p.1.1.1) < 0 := fun s p ↦ by
    have hp : D.H p.1.1.1 < 0 := p.2.1
    rw [D.H_push hc le_rfl s.2.1 s.2.2 hp.le]
    linarith [mul_nonneg s.2.1 (le_max_right (D.H p.1.1.1 + D.c) 0)]
  have key₁ : ∀ p : D.openTop,
      p.1.1.1 + (-((1 : ℝ) * max (D.H p.1.1.1 + D.c) 0)) • D.dir p.1.1.1 ∈ O := fun p ↦ by
    have hp : D.H p.1.1.1 < 0 := p.2.1
    refine hO₁ _ ?_
    rw [D.H_push hc le_rfl zero_le_one le_rfl hp.le]
    linarith [le_max_left (D.H p.1.1.1 + D.c) 0]
  let r : C(D.openTop, O) :=
    ⟨fun p ↦ ⟨_, key₁ p⟩, Continuous.subtype_mk (by fun_prop) key₁⟩
  let s : C(O, D.openTop) :=
    ⟨fun x ↦ ⟨⟨(x.1, 1), D.top_mem (hO₂ x.1 x.2).le⟩, hO₂ x.1 x.2, rfl⟩,
      Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _⟩
  refine isZero_of_factor r s (ContinuousMap.Homotopic.symm ⟨?_⟩)
    (hO i hi hi₁)
  exact
    { toFun := fun q ↦ ⟨⟨(_, 1), D.top_mem (key q.1 q.2).le⟩, key q.1 q.2, rfl⟩
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _
      map_zero_left := fun p ↦ Subtype.ext (Subtype.ext (Prod.ext (by simp) p.2.2.symm))
      map_one_left := fun _ ↦ rfl }

/-- The open top has no homology from degree `num` on. -/
theorem isZero_openTop {i : ℕ} (hi : D.num ≤ i) (hi₁ : 1 ≤ i) :
    IsZero (Homology i D.openTop) :=
  D.acyclicFrom_num.isZero_openTop hi hi₁

/-- Pushing the top of the double outwards to the side.  Outside `topCore a` the point moves within
the double: either it is on the top and `H` is multiplied by `1 - s`, or it does not move. -/
theorem outward {a s : ℝ} (hac : a ≤ D.c) (hs : 0 ≤ s) (hs₁ : s ≤ 1) {p : D.double}
    (hp : p ∉ D.topCore a) :
    (p.1.2 = 1 ∧ -a < D.H p.1.1 ∧
      D.H (p.1.1 + (-(s * ((1 + p.1.2) / 2 * D.H p.1.1))) • D.dir p.1.1) = (1 - s) * D.H p.1.1) ∨
    (p.1.1 + (-(s * ((1 + p.1.2) / 2 * D.H p.1.1))) • D.dir p.1.1 = p.1.1 ∧
      (D.H p.1.1 = 0 ∨ p.1.2 = -1)) := by
  obtain ⟨h₁, -, h₂⟩ := D.double_cases p
  have hc := D.c_pos
  rcases h₂ with h₂ | h₂ | h₂
  · exact Or.inr ⟨by rw [h₂, mul_zero, mul_zero, neg_zero, zero_smul, add_zero], Or.inl h₂⟩
  · have h₃ : -a < D.H p.1.1 := lt_of_not_ge fun h ↦ hp ⟨h, h₂⟩
    have h₄ : s * (-D.H p.1.1) ≤ -D.H p.1.1 := mul_le_of_le_one_left (by linarith) hs₁
    have h₅ : 0 ≤ s * (-D.H p.1.1) := mul_nonneg hs (by linarith)
    refine Or.inl ⟨h₂, h₃, ?_⟩
    have h₆ : -(s * ((1 + p.1.2) / 2 * D.H p.1.1)) = s * (-D.H p.1.1) := by
      rw [h₂]
      ring
    rw [h₆, D.H_add_dir p.1.1 (s * (-D.H p.1.1)) (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_le.2 ⟨by linarith, by linarith⟩)]
    ring
  · refine Or.inr ⟨?_, Or.inr h₂⟩
    rw [h₂, add_neg_cancel, zero_div, zero_mul, mul_zero, neg_zero, zero_smul, add_zero]

/-- The double without `topCore a` has no homology from degree `d` on: it shrinks to the bottom. -/
theorem AcyclicFrom.isZero_compl_topCore {D : Domain ι} {d : ℕ} (hH : D.AcyclicFrom d) {a : ℝ}
    (ha : 0 < a) (hac : a ≤ D.c) {i : ℕ} (hi : d ≤ i) (hi₁ : 1 ≤ i) :
    IsZero (Homology i ↥(D.topCore a)ᶜ) := by
  have hc := D.c_pos
  obtain ⟨O, hO₁, hO₂, hO⟩ := hH.outer
  -- the outward push
  let ρ : ℝ → D.double → ι → ℝ := fun s p ↦
    p.1.1 + (-(s * ((1 + p.1.2) / 2 * D.H p.1.1))) • D.dir p.1.1
  have hρ : Continuous fun q : ℝ × D.double ↦ ρ q.1 q.2 := by
    show Continuous fun q : ℝ × D.double ↦
      q.2.1.1 + (-(q.1 * ((1 + q.2.1.2) / 2 * D.H q.2.1.1))) • D.dir q.2.1.1
    fun_prop
  have hρ₀ : ∀ p, ρ 0 p = p.1.1 := fun p ↦ by
    show p.1.1 + (-(0 * ((1 + p.1.2) / 2 * D.H p.1.1))) • D.dir p.1.1 = p.1.1
    rw [zero_mul, neg_zero, zero_smul, add_zero]
  have hle : ∀ (s : unitInterval) (p : ↥(D.topCore a)ᶜ), D.H (ρ s p) ≤ 0 := fun s p ↦ by
    have h₀ := (D.double_cases p.1).1
    rcases D.outward hac s.2.1 s.2.2 p.2 with ⟨-, -, h⟩ | ⟨h, -⟩
    · exact h.trans_le (mul_nonpos_of_nonneg_of_nonpos (by linarith [s.2.2]) h₀)
    · exact (congrArg D.H h).trans_le h₀
  have hle₁ : ∀ p : ↥(D.topCore a)ᶜ, D.H (ρ 1 p) ≤ 0 := fun p ↦ hle 1 p
  have hρ₁ : ∀ p : ↥(D.topCore a)ᶜ, D.H (ρ 1 p) = 0 ∨ p.1.1.2 = -1 := fun p ↦ by
    rcases D.outward hac zero_le_one le_rfl p.2 with ⟨-, -, h⟩ | ⟨h, h₁ | h₁⟩
    · exact Or.inl (h.trans (by ring))
    · exact Or.inl ((congrArg D.H h).trans h₁)
    · exact Or.inr h₁
  -- first homotopy: push outwards
  have mem₁ : ∀ (s : unitInterval) (p : ↥(D.topCore a)ᶜ),
      (ρ s p, p.1.1.2) ∈ D.double := fun s p ↦ by
    rcases D.outward hac s.2.1 s.2.2 p.2 with ⟨h, -, -⟩ | ⟨h, -⟩
    · rw [h]
      exact D.top_mem (hle s p)
    · have h₂ : (ρ s p, p.1.1.2) = p.1.1 := Prod.ext h rfl
      rw [h₂]
      exact p.1.2
  have out₁ : ∀ (s : unitInterval) (p : ↥(D.topCore a)ᶜ),
      (⟨(ρ s p, p.1.1.2), mem₁ s p⟩ : D.double) ∈ (D.topCore a)ᶜ := fun s p hp ↦ by
    have hp₁ : D.H (ρ s p) ≤ -a := hp.1
    have h₀ := (D.double_cases p.1).1
    rcases D.outward hac s.2.1 s.2.2 p.2 with ⟨-, h₁, h₂⟩ | ⟨h, -⟩
    · have h₃ : D.H (ρ s p) = (1 - s) * D.H p.1.1.1 := h₂
      have h₄ : (s : ℝ) * (-D.H p.1.1.1) ≥ 0 := mul_nonneg s.2.1 (by linarith)
      rw [h₃] at hp₁
      linarith
    · have h₃ : ρ s p = p.1.1.1 := h
      rw [h₃] at hp₁
      exact p.2 ⟨hp₁, hp.2⟩
  -- second homotopy: move down along the side
  have mem₂ : ∀ (t : unitInterval) (p : ↥(D.topCore a)ᶜ),
      (ρ 1 p, p.1.1.2 - t * (p.1.1.2 + 1)) ∈ D.double := fun t p ↦ by
    obtain ⟨-, h₀, -⟩ := D.double_cases p.1
    obtain ⟨h₂, h₃⟩ := abs_le.1 h₀
    rcases hρ₁ p with h | h
    · have h₄ := mul_le_of_le_one_left (show 0 ≤ p.1.1.2 + 1 by linarith) t.2.2
      have h₅ := mul_nonneg t.2.1 (show 0 ≤ p.1.1.2 + 1 by linarith)
      exact D.side_mem h (abs_le.2 ⟨by linarith, by linarith⟩)
    · rw [h, neg_add_cancel, mul_zero, sub_zero]
      exact D.bottom_mem (hle₁ p)
  have out₂ : ∀ (t : unitInterval) (p : ↥(D.topCore a)ᶜ),
      (⟨(ρ 1 p, p.1.1.2 - t * (p.1.1.2 + 1)), mem₂ t p⟩ : D.double) ∈ (D.topCore a)ᶜ :=
    fun t p hp ↦ by
      have hp₁ : D.H (ρ 1 p) ≤ -a := hp.1
      have hp₂ : p.1.1.2 - t * (p.1.1.2 + 1) = 1 := hp.2
      rcases hρ₁ p with h | h
      · linarith
      · rw [h, neg_add_cancel, mul_zero, sub_zero] at hp₂
        linarith
  -- the way through the boxes
  have hpr : ∀ x ∈ O, D.H (x + (-max (D.H x) 0) • D.dir x) ≤ 0 := fun x hx ↦ by
    have hx₁ := hO₂ x hx
    rcases le_total (D.H x) 0 with h | h
    · rw [max_eq_right h, neg_zero, zero_smul, add_zero]
      exact h
    · rw [max_eq_left h, D.H_add_dir x (-D.H x) (abs_le.2 ⟨by linarith, hx₁.le⟩)
        (by rw [add_neg_cancel, abs_zero]; exact hc.le), add_neg_cancel]
  let r : C(↥(D.topCore a)ᶜ, O) :=
    ⟨fun p ↦ ⟨ρ 1 p, hO₁ _ (hle₁ p)⟩,
      Continuous.subtype_mk (hρ.comp (continuous_const.prodMk continuous_subtype_val)) _⟩
  let s : C(O, ↥(D.topCore a)ᶜ) :=
    ⟨fun x ↦ ⟨⟨(x.1 + (-max (D.H x.1) 0) • D.dir x.1, -1), D.bottom_mem (hpr x.1 x.2)⟩,
        fun hx ↦ by
          have h : (-1 : ℝ) = 1 := hx.2
          linarith⟩,
      Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _⟩
  let m : C(↥(D.topCore a)ᶜ, ↥(D.topCore a)ᶜ) :=
    ⟨fun p ↦ ⟨⟨(ρ 1 p, p.1.1.2), mem₁ 1 p⟩, out₁ 1 p⟩,
      Continuous.subtype_mk (Continuous.subtype_mk
        ((hρ.comp (continuous_const.prodMk continuous_subtype_val)).prodMk (by fun_prop)) _) _⟩
  have H₁ : (ContinuousMap.id ↥(D.topCore a)ᶜ).Homotopic m := ⟨
    { toFun := fun q ↦ ⟨⟨(ρ q.1 q.2, q.2.1.1.2), mem₁ q.1 q.2⟩, out₁ q.1 q.2⟩
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
        ((hρ.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))).prodMk (by fun_prop)) _) _
      map_zero_left := fun p ↦ Subtype.ext (Subtype.ext (Prod.ext (hρ₀ p.1) rfl))
      map_one_left := fun _ ↦ rfl }⟩
  have H₂ : m.Homotopic (s.comp r) := ⟨
    { toFun := fun q ↦ ⟨⟨(ρ 1 q.2, q.2.1.1.2 - q.1 * (q.2.1.1.2 + 1)), mem₂ q.1 q.2⟩, out₂ q.1 q.2⟩
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
        ((hρ.comp (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))).prodMk
          (by fun_prop)) _) _
      map_zero_left := fun p ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (by
        show p.1.1.2 - 0 * (p.1.1.2 + 1) = p.1.1.2
        ring)))
      map_one_left := fun p ↦ Subtype.ext (Subtype.ext (Prod.ext (by
        show ρ 1 p = ρ 1 p + (-max (D.H (ρ 1 p)) 0) • D.dir (ρ 1 p)
        rw [max_eq_right (hle₁ p), neg_zero, zero_smul, add_zero]) (by
        show p.1.1.2 - 1 * (p.1.1.2 + 1) = -1
        ring))) }⟩
  exact isZero_of_factor r s (H₁.trans H₂).symm
    (hO i hi hi₁)

/-- The double without `topCore a` has no homology from degree `num` on: it shrinks to the
bottom. -/
theorem isZero_compl_topCore {a : ℝ} (ha : 0 < a) (hac : a ≤ D.c) {i : ℕ} (hi : D.num ≤ i)
    (hi₁ : 1 ≤ i) : IsZero (Homology i ↥(D.topCore a)ᶜ) :=
  D.acyclicFrom_num.isZero_compl_topCore ha hac hi hi₁

/-! ### The main results -/

section General

variable {D} {k d : ℕ} (hH : D.AcyclicFrom d) (hι : Fintype.card ι = k + 1) (hk : 1 ≤ k)
  (hd : d ≤ k) (hD : _root_.IsConnected D.carrier)

include hD in
theorem openTop_nonempty : D.openTop.Nonempty := by
  have hc := D.c_pos
  obtain ⟨x, hx⟩ := (D.isConnected_le hc le_rfl hD).nonempty
  have hx' : D.H x ≤ -D.c := hx
  exact ⟨⟨(x, 1), D.top_mem (by linarith)⟩, show D.H x < 0 by linarith, rfl⟩

include hH hι hk hd hD in
/-- The boundary map at every point of the open top is an isomorphism. -/
theorem AcyclicFrom.isIso_mvδ_double {y : D.double} (hy : y ∈ D.openTop) :
    IsIso (mvδ k (isOpen_compl_singleton (x := y)) D.isOpen_openTop) := by
  have hE : Module.finrank ℝ (ι → ℝ) = k + 1 := (Module.finrank_fintype_fun_eq_card ℝ).trans hι
  have hy₁ : D.H y.1.1 < 0 := hy.1
  obtain ⟨a, ha, hac, hay⟩ : ∃ a, 0 < a ∧ a ≤ D.c ∧ D.H y.1.1 ≤ -a :=
    ⟨min D.c (-D.H y.1.1), lt_min D.c_pos (by linarith), min_le_left _ _,
      by linarith [min_le_right D.c (-D.H y.1.1)]⟩
  have hya : y ∈ D.topCore a := ⟨hay, hy.2⟩
  obtain ⟨l, u, hlu⟩ := D.boxes (-a) (by rw [abs_neg, abs_of_pos ha]; exact hac)
  have hB : D.proj '' D.topCore a = ⋃ j, Set.Icc (l j) (u j) :=
    (D.proj_image_topCore ha).trans hlu
  have hmem : D.proj y ∈ ⋃ j, Set.Icc (l j) (u j) := by
    rw [← hB]
    exact Set.mem_image_of_mem _ hya
  have hconn : _root_.IsConnected (⋃ j, Set.Icc (l j) (u j)) := by
    rw [← hlu]
    exact D.isConnected_le ha hac hD
  exact isIso_mvδ_point D.isOpen_openTop (D.isClosed_topCore a) D.isOpenEmbedding_proj
    (D.topCore_subset ha) hB (isClosed_iUnion_of_finite fun j ↦ isClosed_Icc) hk
    (hH.isZero_openTop hd hk) (hH.isZero_openTop (by omega) (by omega))
    (hH.isZero_compl_topCore ha hac hd hk) (hH.isZero_compl_topCore ha hac (by omega) (by omega))
    hya (compl_subset_compl_singleton hmem)
    (isIso_setIncl_compl_iUnion hk hE (fun j ↦ isCompact_Icc) (fun j ↦ convex_Icc _ _)
      hconn.isPreconnected hmem)

include hH hι hk hd hD in
/-- **The double is orientable**: `H_(k+1)(M; ℤ) ≅ ℤ`. -/
theorem AcyclicFrom.homology_double : Nonempty (Homology (k + 1) D.double ≅ ModuleCat.of ℤ ℤ) := by
  have hE : Module.finrank ℝ (ι → ℝ) = k + 1 := (Module.finrank_fintype_fun_eq_card ℝ).trans hι
  obtain ⟨y, hy⟩ := openTop_nonempty hD
  exact nonempty_iso_of_mvδ D.isOpen_openTop D.isOpenEmbedding_proj hE hk
    (hH.isZero_openTop hd hk) hy (hH.isIso_mvδ_double hι hk hd hD hy)

include hH hι hk hd hD in
/-- **A map that covers the open top once has degree `±1`**: it is an isomorphism on
`H_(k+1)(M; ℤ)`. -/
theorem AcyclicFrom.isIso_of_coversTopOnce {f : C(D.double, D.double)} (hf : D.CoversTopOnce f) :
    IsIso (homologyMap (k + 1) f) := by
  obtain ⟨hsub, g, hfg, hgf⟩ := hf
  exact isIso_of_onePreimage D.isOpen_openTop D.isOpenEmbedding_proj hk (hH.isZero_openTop hd hk)
    (fun _ hy ↦ hH.isIso_mvδ_double hι hk hd hD hy) f hsub g hfg hgf (openTop_nonempty hD)

include hH hι hk hd hD in
/-- The square of such a map has degree one. -/
theorem AcyclicFrom.hasDegreeOne_comp_self {f : C(D.double, D.double)} (hf : D.CoversTopOnce f) :
    HasDegreeOne (k + 1) (f.comp f) := by
  obtain ⟨e⟩ := hH.homology_double hι hk hd hD
  exact (homologyMap_comp (k + 1) f f).trans
    (comp_self_of_iso e _ (hH.isIso_of_coversTopOnce hι hk hd hD hf))

end General

section Main

variable {D} {k : ℕ} (hι : Fintype.card ι = k + 1) (hk : 1 ≤ k) (hnum : D.num ≤ k)
  (hD : _root_.IsConnected D.carrier)

include hι hk hnum hD in
/-- The boundary map at every point of the open top is an isomorphism. -/
theorem isIso_mvδ_double {y : D.double} (hy : y ∈ D.openTop) :
    IsIso (mvδ k (isOpen_compl_singleton (x := y)) D.isOpen_openTop) :=
  D.acyclicFrom_num.isIso_mvδ_double hι hk hnum hD hy

include hι hk hnum hD in
/-- **The double is orientable**: `H_(k+1)(M; ℤ) ≅ ℤ`. -/
theorem homology_double : Nonempty (Homology (k + 1) D.double ≅ ModuleCat.of ℤ ℤ) :=
  D.acyclicFrom_num.homology_double hι hk hnum hD

include hι hk hnum hD in
/-- **A map that covers the open top once has degree `±1`**: it is an isomorphism on
`H_(k+1)(M; ℤ)`. -/
theorem isIso_of_coversTopOnce {f : C(D.double, D.double)} (hf : D.CoversTopOnce f) :
    IsIso (homologyMap (k + 1) f) :=
  D.acyclicFrom_num.isIso_of_coversTopOnce hι hk hnum hD hf

include hι hk hnum hD in
/-- The square of such a map has degree one. -/
theorem hasDegreeOne_comp_self {f : C(D.double, D.double)} (hf : D.CoversTopOnce f) :
    HasDegreeOne (k + 1) (f.comp f) :=
  D.acyclicFrom_num.hasDegreeOne_comp_self hι hk hnum hD hf

end Main

end Domain

end GroupApproximation.HopfDegreeOne
