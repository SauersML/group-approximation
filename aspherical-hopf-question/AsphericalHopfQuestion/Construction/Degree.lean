/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Construction.Basic
public import AsphericalHopfQuestion.Construction.Boxes

/-!
# The top homology of the double, and maps that cover the open top once

Let `D` be a compact connected domain in `ℝ^(k+1)`, `k ≥ 1`, and let `M` be its double, a closed
manifold of dimension `k + 1`.  Suppose that close to `D`, from inside and from outside, there are
sets without homology from some degree `d ≤ k` on (`Domain.AcyclicFrom`).

* `Domain.AcyclicFrom.homology_double`: `H_(k+1)(M; ℤ) ≅ ℤ`.
* `Domain.AcyclicFrom.isIso_of_coversTopOnce`: if `f : M → M` takes a part of the open top
  homeomorphically onto the open top, and nothing else lands there, then `f` is an isomorphism on
  `H_(k+1)(M; ℤ)`.
* `Domain.AcyclicFrom.hasDegreeOne_comp_self`: then `f ∘ f` has degree one.

No relative homology is used.  For a point `y` of the open top `V` the boundary map of
Mayer-Vietoris for `M = (M ∖ {y}) ∪ V` is an isomorphism `H_(k+1)(M) → H_k(V ∖ {y})`
(`isIso_mvδ_point`).  It commutes with `f`, and `f` is a homeomorphism near the one preimage of `y`
(`isIso_of_onePreimage`).  That `V`, and `M` without a large closed part of `V`, have no homology in
degrees `k` and `k + 1` follows by pushing them along the field `D.dir` into the sets without
homology (`Domain.AcyclicFrom.isZero_openTop`, `Domain.AcyclicFrom.isZero_compl_topCore`).

`CubeDegree` finds such sets for the product of a domain with a cube.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits Topology

namespace AsphericalHopfQuestion.Construction

section Triangles

variable {C : Type*} [Category C] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}

theorem isIso_first (w : f ≫ g = h) (hg : IsIso g) (hh : IsIso h) : IsIso f := by
  have hf : f = h ≫ inv g := by rw [← w, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [hf]
  infer_instance

theorem isIso_third (w : f ≫ g = h) (hf : IsIso f) (hg : IsIso g) : IsIso h := by
  rw [← w]
  infer_instance

end Triangles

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
    (hf : IsEmbedding (S.domRestrict f)) (hsurj : Set.SurjOn f S T) (i : ℕ) :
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
def valMap (S : Set X) : C(S, X) := ⟨Subtype.val, continuous_subtypeVal⟩

theorem setMap_comp_valMap (f : C(X, Y)) {S : Set X} {T : Set Y} (h : Set.MapsTo f S T) (i : ℕ) :
    setMap i f h ≫ homologyMap i (valMap T) = homologyMap i (valMap S) ≫ homologyMap i f :=
  (homologyMap_comp i (restrictMap f h) (valMap T)).symm.trans (homologyMap_comp i (valMap S) f)

end Homology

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

section Chart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type} [TopologicalSpace M]

/-- Let `p : M → E` be an open embedding on the open set `V`, and let `V` have no homology in degree
`k`.  For `A ⊆ V` with closed image `B` the map `V ∖ A → E ∖ B` is an isomorphism on `H_k`. -/
theorem isIso_setMap_compl {V A : Set M} {B : Set E} {p : C(M, E)}
    (hp : IsOpenEmbedding (V.domRestrict p)) (hAV : A ⊆ V) (hB : p '' A = B) (hBc : IsClosed B)
    {k : ℕ} (hk : 1 ≤ k) (hV₀ : IsZero (Homology k V)) (h : Set.MapsTo p (Aᶜ ∩ V) Bᶜ) :
    IsIso (setMap k p h) := by
  subst hB
  have hopen : IsOpen (p '' V) := by
    rw [← Set.range_domRestrict]
    exact hp.isOpen_range
  have hV₁ : IsZero (Homology k ↥(p '' V)) := by
    have h₁ := isIso_setMap_of_isEmbedding (Set.mapsTo_image p V) hp.isEmbedding
      (Set.surjOn_image p V) k
    exact hV₀.of_iso (asIso (setMap k p (Set.mapsTo_image p V))).symm
  have h₁ : Set.MapsTo p (Aᶜ ∩ V) (p '' V ∩ (p '' A)ᶜ) := fun x hx ↦ ⟨⟨x, hx.2, rfl⟩, h hx⟩
  have h₂ : IsEmbedding ((Aᶜ ∩ V).domRestrict p) :=
    hp.isEmbedding.comp (IsEmbedding.inclusion Set.inter_subset_right)
  have h₃ : Set.SurjOn p (Aᶜ ∩ V) (p '' V ∩ (p '' A)ᶜ) := by
    rintro _ ⟨⟨x, hx, rfl⟩, hxA⟩
    exact ⟨x, ⟨fun hA ↦ hxA ⟨x, hA, rfl⟩, hx⟩, rfl⟩
  exact isIso_third (setMap_comp k p (.id E) h₁ (mapsTo_id_of_subset Set.inter_subset_right))
    (isIso_setMap_of_isEmbedding h₁ h₂ h₃ k)
    (isIso_excision k hopen hBc (Set.image_mono hAV)
      (isZero_homology_of_contractible (by omega)) (isZero_homology_of_contractible hk) hV₁)

variable [T1Space M]

end Chart

namespace Domain

variable {ι : Type} [Fintype ι] (D : Domain ι)

/-- The projection of the double to `ℝ^(k+1)`. -/
def proj : C(D.double, ι → ℝ) where
  toFun p := p.1.1
  continuous_toFun := by fun_prop

section General

variable {D} {k d : ℕ} (hH : D.AcyclicFrom d) (hι : Fintype.card ι = k + 1) (hk : 1 ≤ k)
  (hd : d ≤ k) (hD : _root_.IsConnected D.carrier)

end General

end Domain

end AsphericalHopfQuestion.Construction
