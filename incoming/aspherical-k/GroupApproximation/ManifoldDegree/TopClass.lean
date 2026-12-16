import GroupApproximation.ManifoldDegree.ChartBalls

/-!
# The top homology of a closed manifold, and the degree of a map read off from one open set

Let `M` be a closed connected topological manifold of dimension `n ≥ 2`: a compact connected
Hausdorff space with charts in `ℝⁿ`.  It need not be smooth, and no orientation is chosen.

* `isZero_or_nonempty_iso_int`: `H_n(M; ℤ)` is `0` or isomorphic to `ℤ`.
* `injective_of_coversOnce`: let `f : M → N` be a map to another such manifold, and `U ≠ ∅` an open
  set in `N` such that every point of `U` has exactly one preimage. Then `f` is injective on
  `H_n( ; ℤ)`.
* `isIso_of_coversOnce`, `hasDegreeOne_comp_self`: if moreover `N = M`, then `f` is an isomorphism
  on `H_n(M; ℤ)`, and `f ∘ f` is the identity on it. So `f` has degree `1` or `-1` if `M` is
  orientable.

The first statement is Hatcher, *Algebraic Topology*, Theorem 3.26 (b), (c), for integer
coefficients.

The proof of the last one. Over `U` the map `f` has a continuous inverse, because `M` is compact
(`coversOnce_of_existsUnique`). Let `V ⊆ U` be a ball around `y`. Then `V' = f⁻¹(V)` is a ball
around the one preimage `y'` of `y`, and the local class of `f_* a` at `y` is the image of the
local class of `a` at `y'` under an isomorphism. The two local classes of `a` itself, at `y` and at
`y'`, also differ by an isomorphism (`alike_all`). So the local class at `y` turns `f_*` into an
automorphism `ψ` of `H_{n-1}(V ∖ {y}) ≅ ℤ`. Now `ψ ∘ ψ = 1`, and a class is determined by its local
class at `y`.

No human expert has reviewed this.
-/

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Topology

namespace GroupApproximation.ManifoldDegree

open GroupApproximation.HopfDegreeOne

noncomputable section

/-! ## 1. A group that embeds in `ℤ` -/

theorem isZero_or_nonempty_iso_of_injective {A : ModuleCat.{0} ℤ} (L : A →ₗ[ℤ] ℤ)
    (hL : ∀ a, L a = 0 → a = 0) : IsZero A ∨ Nonempty (A ≅ ModuleCat.of ℤ ℤ) := by
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 hL
  have hN : (LinearMap.range L).IsPrincipal := IsPrincipalIdealRing.principal (LinearMap.range L)
  obtain ⟨g, hg⟩ : ∃ g : ℤ, LinearMap.range L = Submodule.span ℤ {g} :=
    ⟨Submodule.IsPrincipal.generator (LinearMap.range L),
      (Submodule.IsPrincipal.span_singleton_generator (LinearMap.range L)).symm⟩
  by_cases h0 : g = 0
  · left
    have h : ∀ a : A, a = 0 := fun a ↦ hL a (by
      have h₁ : L a ∈ LinearMap.range L := ⟨a, rfl⟩
      rw [hg, h0, Submodule.span_zero_singleton] at h₁
      exact (Submodule.mem_bot ℤ).1 h₁)
    haveI : Subsingleton A := ⟨fun a b ↦ (h a).trans (h b).symm⟩
    exact ModuleCat.isZero_of_subsingleton _
  · right
    let e : A ≃ₗ[ℤ] ℤ := (LinearEquiv.ofInjective L hinj).trans
      ((LinearEquiv.ofEq _ _ hg).trans (LinearEquiv.toSpanNonzeroSingleton ℤ ℤ g h0).symm)
    exact ⟨e.toModuleIso⟩

/-! ## 2. Maps that cover an open set once -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M N : Type} [TopologicalSpace M]
  [TopologicalSpace N]

/-- Over `U` the map `f` has a continuous inverse: every point of `U` has one preimage, and it
depends continuously on the point. -/
def CoversOnce (f : C(M, N)) (U : Set N) : Prop :=
  ∃ g : C(U, M), (∀ y : U, f (g y) = y) ∧ ∀ (x : M) (hx : f x ∈ U), g ⟨f x, hx⟩ = x

theorem CoversOnce.mono {f : C(M, N)} {U V : Set N} (h : CoversOnce f U) (hV : V ⊆ U) :
    CoversOnce f V := by
  obtain ⟨g, hfg, hgf⟩ := h
  exact ⟨g.comp ⟨Set.inclusion hV, continuous_inclusion hV⟩, fun y ↦ hfg (Set.inclusion hV y),
    fun x hx ↦ hgf x (hV hx)⟩

/-- For a compact `M` it is enough that every point of `U` has exactly one preimage. -/
theorem coversOnce_of_existsUnique [CompactSpace M] [T2Space N] {f : C(M, N)} {U : Set N}
    (h : ∀ y ∈ U, ∃! x, f x = y) : CoversOnce f U := by
  have hb : Function.Bijective (U.restrictPreimage f) := by
    constructor
    · intro x x' hxx
      have e : f x.1 = f x'.1 := congrArg Subtype.val hxx
      exact Subtype.ext ((h (f x'.1) x'.2).unique e rfl)
    · intro y
      obtain ⟨x, hx, -⟩ := h y.1 y.2
      have hx' : f x = y.1 := hx
      have hxU : f x ∈ U := by
        rw [hx']
        exact y.2
      exact ⟨⟨x, hxU⟩, Subtype.ext hx'⟩
  obtain ⟨-, g, hg, hg', hgc⟩ := isHomeomorph_iff_exists_inverse.1
    (isHomeomorph_iff_continuous_isClosedMap_bijective.2
      ⟨f.continuous.restrictPreimage, f.continuous.isClosedMap.restrictPreimage U, hb⟩)
  exact ⟨⟨fun y ↦ (g y).1, continuous_subtype_val.comp hgc⟩,
    fun y ↦ congrArg Subtype.val (hg' y), fun x hx ↦ congrArg Subtype.val (hg ⟨x, hx⟩)⟩

/-- The preimage of a ball that is covered once is a ball. -/
theorem IsBall.comap {p : C(N, E)} {V : Set N} (h : IsBall p V) {f : C(M, N)}
    (hf : CoversOnce f V) : IsBall (p.comp f) (f ⁻¹' V) := by
  obtain ⟨g, hfg, hgf⟩ := hf
  have hmem : ∀ y : V, g y ∈ f ⁻¹' V := fun y ↦ by
    show f (g y) ∈ V
    rw [hfg y]
    exact y.2
  let e : ↥(f ⁻¹' V) ≃ₜ V :=
    { toFun := fun x ↦ ⟨f x.1, x.2⟩
      invFun := fun y ↦ ⟨g y, hmem y⟩
      left_inv := fun x ↦ Subtype.ext (hgf x.1 x.2)
      right_inv := fun y ↦ Subtype.ext (hfg y)
      continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := g.continuous.subtype_mk _ }
  refine ⟨h.isOpen.preimage f.continuous, h.emb.comp e.isOpenEmbedding, ?_⟩
  have himage : (p.comp f) '' (f ⁻¹' V) = p '' V := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f x, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨g ⟨y, hy⟩, hmem ⟨y, hy⟩, congrArg p (hfg ⟨y, hy⟩)⟩
  rw [himage]
  exact h.convex

/-- The local class of `f_* a` at `f y'` is the image of the local class of `a` at `y'` under an
isomorphism. -/
theorem IsBall.exists_loc_comp [T1Space M] [T1Space N] {p : C(N, E)} {V : Set N} (h : IsBall p V)
    {f : C(M, N)} (hf : CoversOnce f V) {k : ℕ} (hk : 1 ≤ k) {y' : M} (hy' : f y' ∈ V) :
    ∃ φ : Homology k ↥({y'}ᶜ ∩ f ⁻¹' V) ⟶ Homology k ↥({f y'}ᶜ ∩ V), IsIso φ ∧
      homologyMap (k + 1) f ≫ loc k h.isOpen hy'
        = loc k (h.comap hf).isOpen (show y' ∈ f ⁻¹' V from hy') ≫ φ := by
  have h' := h.comap hf
  have hy'V : y' ∈ f ⁻¹' V := hy'
  have hf' := hf
  obtain ⟨g, -, hgf⟩ := hf'
  have m₁ : Set.MapsTo f ({y'}ᶜ : Set M) {f y'}ᶜ := by
    intro x hx hxy
    have hxy' : f x = f y' := hxy
    have hxV : f x ∈ V := by
      rw [hxy']
      exact hy'
    have hsub : (⟨f x, hxV⟩ : V) = ⟨f y', hy'⟩ := Subtype.ext hxy'
    exact hx ((hgf x hxV).symm.trans ((congrArg g hsub).trans (hgf y' hy')))
  have mf : Set.MapsTo f (f ⁻¹' V) V := fun _ hx ↦ hx
  have my := h.mapsTo_point (subset_rfl : V ⊆ V) hy'
  have my' := h'.mapsTo_point (subset_rfl : f ⁻¹' V ⊆ f ⁻¹' V) hy'V
  have e₁ := h.isIso_point h.isOpen subset_rfl hy' hk (h.isZero hk) my
  have e₂ := h'.isIso_point h'.isOpen subset_rfl hy'V hk (h'.isZero hk) my'
  have e₃ : IsIso (setMap k f (m₁.inter_inter mf)) :=
    isIso_first (setMap_comp k f p (m₁.inter_inter mf) my) e₁ e₂
  exact ⟨setMap k f (m₁.inter_inter mf), e₃,
    bd_natural k f isOpen_compl_singleton h'.isOpen (compl_singleton_union hy'V)
      isOpen_compl_singleton h.isOpen (compl_singleton_union hy') m₁ mf⟩

/-! ## 3. The results for spaces with balls -/

section Balls

variable [FiniteDimensional ℝ E] {k : ℕ} [T2Space M] [CompactSpace M] [ConnectedSpace M]

theorem isZero_or_nonempty_iso_int_of_hasBalls (hM : HasBalls E M) (hk : 1 ≤ k)
    (hE : Module.finrank ℝ E = k + 1) :
    IsZero (Homology (k + 1) M) ∨ Nonempty (Homology (k + 1) M ≅ ModuleCat.of ℤ ℤ) := by
  obtain ⟨y⟩ := (inferInstance : Nonempty M)
  obtain ⟨p, V, h, hy, -⟩ := hM y Set.univ isOpen_univ (Set.mem_univ y)
  obtain ⟨e⟩ := h.nonempty_iso_int hk hE hy
  refine isZero_or_nonempty_iso_of_injective (loc k h.isOpen hy ≫ e.hom).hom fun a ha ↦ ?_
  refine eq_zero_of_loc_eq_zero hM hk hE h hy ?_
  have hinj := ((ConcreteCategory.isIso_iff_bijective e.hom).1 inferInstance).1
  exact hinj (ha.trans (map_zero e.hom.hom).symm)

theorem injective_of_coversOnce_of_hasBalls [T2Space N] (hM : HasBalls E M) (hN : HasBalls E N)
    (hk : 1 ≤ k) (hE : Module.finrank ℝ E = k + 1) {f : C(M, N)} {U : Set N} (hU : IsOpen U)
    (hne : U.Nonempty) (hf : CoversOnce f U) :
    Function.Injective (homologyMap (k + 1) f).hom := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨p, V, h, hyV, hVU⟩ := hN y U hU hy
  have hfV := hf.mono hVU
  obtain ⟨y', hy'⟩ : ∃ y', f y' ∈ V := by
    obtain ⟨g, hfg, -⟩ := hfV
    refine ⟨g ⟨y, hyV⟩, ?_⟩
    rw [hfg]
    exact hyV
  obtain ⟨φ, hφ, e⟩ := h.exists_loc_comp hfV hk hy'
  refine (injective_iff_map_eq_zero (homologyMap (k + 1) f).hom).2 fun a ha ↦ ?_
  refine eq_zero_of_loc_eq_zero hM hk hE (h.comap hfV) (show y' ∈ f ⁻¹' V from hy') ?_
  have hinj := ((ConcreteCategory.isIso_iff_bijective φ).1 hφ).1
  have e₁ := congrArg (fun m ↦ m.hom a) e
  have e₂ : (loc k h.isOpen hy').hom ((homologyMap (k + 1) f).hom a) = 0 := by
    rw [ha, map_zero]
  exact hinj ((e₁.symm.trans e₂).trans (map_zero φ.hom).symm)

/-- A self-map that covers an open set once is its own inverse on the top homology. -/
theorem comp_self_of_coversOnce_of_hasBalls (hM : HasBalls E M) (hk : 1 ≤ k)
    (hE : Module.finrank ℝ E = k + 1) {f : C(M, M)} {U : Set M} (hU : IsOpen U)
    (hne : U.Nonempty) (hf : CoversOnce f U) :
    homologyMap (k + 1) f ≫ homologyMap (k + 1) f = 𝟙 (Homology (k + 1) M) := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨p, V, h, hyV, hVU⟩ := hM y U hU hy
  have hfV := hf.mono hVU
  obtain ⟨y', hy'⟩ : ∃ y', f y' ∈ V := by
    obtain ⟨g, hfg, -⟩ := hfV
    refine ⟨g ⟨y, hyV⟩, ?_⟩
    rw [hfg]
    exact hyV
  have h' := h.comap hfV
  have hy'V : y' ∈ f ⁻¹' V := hy'
  obtain ⟨φ, hφ, e⟩ := h.exists_loc_comp hfV hk hy'
  obtain ⟨θ, hθ, hloc⟩ := alike_all hM hk h h' hy' hy'V
  obtain ⟨F, hF⟩ : ∃ F, homologyMap (k + 1) f = F := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, loc k h.isOpen hy' = ℓ := ⟨_, rfl⟩
  have hψ : F ≫ ℓ = ℓ ≫ (θ ≫ φ) := by
    rw [← hF, ← hℓ, ← Category.assoc, hloc]
    exact e
  obtain ⟨i⟩ := h.nonempty_iso_int hk hE hy'
  have hsq : (θ ≫ φ) ≫ (θ ≫ φ) = 𝟙 _ := comp_self_of_iso i (θ ≫ φ) inferInstance
  have hFF : (F ≫ F) ≫ ℓ = ℓ := by
    rw [Category.assoc, hψ, ← Category.assoc, hψ, Category.assoc, hsq, Category.comp_id]
  rw [hF]
  refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ sub_eq_zero.1 ?_)
  refine eq_zero_of_loc_eq_zero hM hk hE h hy' ?_
  rw [hℓ, map_sub]
  exact sub_eq_zero.2 (congrArg (fun m ↦ m.hom a) hFF)

end Balls

/-! ## 4. Closed manifolds -/

section Manifold

variable {n : ℕ} (hn : 2 ≤ n) [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

include hn in
/-- **The top homology of a closed connected topological manifold is `0` or `ℤ`.** -/
theorem isZero_or_nonempty_iso_int :
    IsZero (Homology n M) ∨ Nonempty (Homology n M ≅ ModuleCat.of ℤ ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact isZero_or_nonempty_iso_int_of_hasBalls
    (hasBalls_of_chartedSpace (EuclideanSpace ℝ (Fin (k + 1))) M) (by omega)
    finrank_euclideanSpace_fin

include hn in
/-- **A map between closed connected manifolds of the same dimension is injective on the top
homology, if all points of some nonempty open set have exactly one preimage.** -/
theorem injective_of_coversOnce [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    {f : C(M, N)} {U : Set N} (hU : IsOpen U) (hne : U.Nonempty) (hf : ∀ y ∈ U, ∃! x, f x = y) :
    Function.Injective (homologyMap n f).hom := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact injective_of_coversOnce_of_hasBalls
    (hasBalls_of_chartedSpace (EuclideanSpace ℝ (Fin (k + 1))) M)
    (hasBalls_of_chartedSpace (EuclideanSpace ℝ (Fin (k + 1))) N) (by omega)
    finrank_euclideanSpace_fin hU hne (coversOnce_of_existsUnique hf)

include hn in
/-- **The square of a self-map has degree one, if all points of some nonempty open set have exactly
one preimage.** -/
theorem hasDegreeOne_comp_self {f : C(M, M)} {U : Set M} (hU : IsOpen U) (hne : U.Nonempty)
    (hf : ∀ y ∈ U, ∃! x, f x = y) : HasDegreeOne n (f.comp f) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact (homologyMap_comp (k + 1) f f).trans (comp_self_of_coversOnce_of_hasBalls
    (hasBalls_of_chartedSpace (EuclideanSpace ℝ (Fin (k + 1))) M) (by omega)
    finrank_euclideanSpace_fin hU hne (coversOnce_of_existsUnique hf))

include hn in
/-- **A self-map is an isomorphism on the top homology, if all points of some nonempty open set have
exactly one preimage.** -/
theorem isIso_of_coversOnce {f : C(M, M)} {U : Set M} (hU : IsOpen U) (hne : U.Nonempty)
    (hf : ∀ y ∈ U, ∃! x, f x = y) : IsIso (homologyMap n f) := by
  have e : homologyMap n f ≫ homologyMap n f = 𝟙 (Homology n M) :=
    (homologyMap_comp n f f).symm.trans (hasDegreeOne_comp_self hn hU hne hf)
  exact ⟨homologyMap n f, e, e⟩

end Manifold

end

end GroupApproximation.ManifoldDegree
