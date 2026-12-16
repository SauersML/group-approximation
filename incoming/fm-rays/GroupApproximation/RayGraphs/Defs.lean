import Mathlib

/-!
# Pure mapping class groups of graphs: what is asked

G. Domat, H. Hoganson, S. Kwak, *Generating sets and algebraic properties of pure mapping class
groups of infinite graphs*, arXiv:2309.07885v1, Question 1.4 (p. 5); Question 1.5 in
Ann. H. Lebesgue 8 (2025), p. 380, word for word:

> "let $\Gamma_{n,r}$ denote the graph with $n$ ends accumulated by loops and $r$ rays. [...]
> Is $\mathrm{PMap}(\Gamma_{n,0})$ isomorphic to $\mathrm{PMap}(\Gamma_{n,1})$?"

and their definition (after Algom-Kfir and Bestvina), word for word:

> "The mapping class group of $\Gamma$, denoted $\mathrm{Map}(\Gamma)$, is the group of proper
> homotopy classes of proper homotopy equivalences of $\Gamma$. The pure mapping class group,
> denoted $\mathrm{PMap}(\Gamma)$, is the closed subgroup consisting of maps that fix the ends of
> $\Gamma$ pointwise. More precisely, it is the kernel of the action of $\mathrm{Map}(\Gamma)$ on
> the end space".

Everything below is defined from Mathlib, for topological spaces and continuous maps.

* `ProperlyHomotopic f g`: there is a homotopy from `f` to `g` that is a proper map.
* `MappingClassGroup X`: the invertible elements of the monoid of proper maps `X → X` up to proper
  homotopy, that is, the proper homotopy classes of proper homotopy equivalences.
* `SpaceEnd X`: the ends of `X` (Freudenthal); `FixesEnd f e`: the map `f` carries `e` to `e`.
* `PureMappingClassGroup X`: the classes that fix every end.
* `RayGraph n r`: the graph `Γ_{n,r}`, as a closed subset of a Euclidean space times a circle:
  `n + r` rays with a common origin, and a circle at each of the points `1, 2, 3, …` of the first
  `n` rays.

A graph is determined up to proper homotopy equivalence by its rank and its ends (Ayala, Dominguez,
Márquez, Quintero, Theorem 2.7), so "the graph" in the question means any graph of this kind. That
theorem is quoted here, not proved; the files treat the one graph `RayGraph n r` for each `n`, `r`.

The answer is that the two groups are not isomorphic, for no `n ≥ 1`, not even as groups without a
topology; so it does not matter whether the question asks for an isomorphism of topological groups.
The case `n = 0` is left out: the question is about infinite graphs, and `Γ_{0,0}` has no rays.
-/

open Set TopologicalSpace
open scoped unitInterval

namespace RayGraphs

/-! ## Proper homotopies -/

section ProperHomotopy

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Two continuous maps are properly homotopic if some homotopy `[0,1] × X → Y` between them is a
proper map. -/
def ProperlyHomotopic (f g : C(X, Y)) : Prop :=
  ∃ H : f.Homotopy g, IsProperMap H

/-- Two proper maps glued along a disjoint union give a proper map. -/
theorem isProperMap_sumElim {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {f : A → C} {g : B → C} (hf : IsProperMap f) (hg : IsProperMap g) :
    IsProperMap (Sum.elim f g) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨hf.continuous.sumElim hg.continuous, hf.isClosedMap.sumElim hg.isClosedMap, fun y ↦ ?_⟩
  have h : Sum.elim f g ⁻¹' {y} = Sum.inl '' (f ⁻¹' {y}) ∪ Sum.inr '' (g ⁻¹' {y}) := by
    ext (a | b) <;> simp
  rw [h]
  exact ((hf.isCompact_preimage isCompact_singleton).image continuous_inl).union
    ((hg.isCompact_preimage isCompact_singleton).image continuous_inr)

theorem ProperlyHomotopic.refl {f : C(X, Y)} (hf : IsProperMap f) : ProperlyHomotopic f f :=
  ⟨ContinuousMap.Homotopy.refl f, hf.comp isProperMap_snd_of_compactSpace⟩

theorem ProperlyHomotopic.symm {f g : C(X, Y)} (h : ProperlyHomotopic f g) :
    ProperlyHomotopic g f := by
  obtain ⟨H, hH⟩ := h
  refine ⟨H.symm, ?_⟩
  have e : IsProperMap (fun p : I × X ↦ (unitInterval.symm p.1, p.2)) :=
    ((unitInterval.symmHomeomorph).prodCongr (Homeomorph.refl X)).isProperMap
  exact hH.comp e

/-- The two halves of the cylinder. -/
private noncomputable def halves : (I × X) ⊕ (I × X) → I × X :=
  Sum.elim
    (fun p ↦ (⟨(p.1 : ℝ) / 2, mem_Icc.2
      ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩⟩, p.2))
    (fun p ↦ (⟨(1 + (p.1 : ℝ)) / 2, mem_Icc.2
      ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩⟩, p.2))

private theorem continuous_halves : Continuous (halves (X := X)) := by
  refine Continuous.sumElim ?_ ?_
  · exact (Continuous.subtype_mk (by fun_prop) _).prodMk continuous_snd
  · exact (Continuous.subtype_mk (by fun_prop) _).prodMk continuous_snd

omit [TopologicalSpace X] in
private theorem surjective_halves : Function.Surjective (halves (X := X)) := by
  rintro ⟨s, x⟩
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · refine ⟨Sum.inl (⟨2 * (s : ℝ), mem_Icc.2
      ⟨by linarith [s.2.1], by linarith⟩⟩, x), ?_⟩
    refine Prod.ext (Subtype.ext ?_) rfl
    change 2 * (s : ℝ) / 2 = s
    ring
  · have hs' := not_le.1 hs
    refine ⟨Sum.inr (⟨2 * (s : ℝ) - 1, mem_Icc.2
      ⟨by linarith, by linarith [s.2.2]⟩⟩, x), ?_⟩
    refine Prod.ext (Subtype.ext ?_) rfl
    change (1 + (2 * (s : ℝ) - 1)) / 2 = s
    ring

theorem ProperlyHomotopic.trans {f g h : C(X, Y)} (h₁ : ProperlyHomotopic f g)
    (h₂ : ProperlyHomotopic g h) : ProperlyHomotopic f h := by
  obtain ⟨F, hF⟩ := h₁
  obtain ⟨G, hG⟩ := h₂
  refine ⟨F.trans G, ?_⟩
  have key : (F.trans G) ∘ halves = Sum.elim F G := by
    funext p
    rcases p with ⟨s, x⟩ | ⟨s, x⟩
    · change (F.trans G) (⟨(s : ℝ) / 2, _⟩, x) = F (s, x)
      rw [ContinuousMap.Homotopy.trans_apply]
      split_ifs with hs
      · refine congrArg (⇑F) (Prod.ext (Subtype.ext ?_) rfl)
        change 2 * ((s : ℝ) / 2) = s
        ring
      · refine absurd ?_ hs
        change (s : ℝ) / 2 ≤ 1 / 2
        linarith [s.2.2]
    · change (F.trans G) (⟨(1 + (s : ℝ)) / 2, _⟩, x) = G (s, x)
      rw [ContinuousMap.Homotopy.trans_apply]
      split_ifs with hs
      · have hs' : (1 + (s : ℝ)) / 2 ≤ 1 / 2 := hs
        have h0 : s = 0 := Subtype.ext (le_antisymm (by rw [Set.Icc.coe_zero]; linarith) s.2.1)
        subst h0
        rw [G.apply_zero, ← F.apply_one x]
        refine congrArg (⇑F) (Prod.ext (Subtype.ext ?_) rfl)
        change 2 * ((1 + (0 : ℝ)) / 2) = 1
        norm_num
      · refine congrArg (⇑G) (Prod.ext (Subtype.ext ?_) rfl)
        change 2 * ((1 + (s : ℝ)) / 2) - 1 = s
        ring
  refine isProperMap_of_comp_of_surj continuous_halves (F.trans G).continuous ?_ surjective_halves
  rw [key]
  exact isProperMap_sumElim hF hG

theorem ProperlyHomotopic.comp [T2Space Y] {f₀ f₁ : C(X, Y)} {g₀ g₁ : C(Y, Z)}
    (hg : ProperlyHomotopic g₀ g₁) (hf : ProperlyHomotopic f₀ f₁) :
    ProperlyHomotopic (g₀.comp f₀) (g₁.comp f₁) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  refine ⟨G.comp F, ?_⟩
  have h : IsProperMap (fun p : I × X ↦ (p.1, F p)) := by
    refine isProperMap_of_comp_of_t2 (g := Prod.snd) (continuous_fst.prodMk F.continuous)
      continuous_snd ?_
    exact hF
  exact hG.comp h

end ProperHomotopy

/-! ## The mapping class group -/

section MappingClassGroup

variable (X : Type*) [TopologicalSpace X]

/-- The proper continuous maps `X → X`. -/
structure ProperSelfMap where
  /-- the continuous map -/
  toMap : C(X, X)
  /-- it is proper -/
  proper : IsProperMap toMap

variable {X}

/-- Proper self-maps form a monoid under composition. -/
instance : Monoid (ProperSelfMap X) where
  mul f g := ⟨f.toMap.comp g.toMap, f.proper.comp g.proper⟩
  one := ⟨ContinuousMap.id X, isProperMap_id⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

theorem ProperSelfMap.toMap_mul (f g : ProperSelfMap X) :
    (f * g).toMap = f.toMap.comp g.toMap := rfl

theorem ProperSelfMap.toMap_one : (1 : ProperSelfMap X).toMap = ContinuousMap.id X := rfl

variable (X) [T2Space X]

/-- Proper homotopy is an equivalence relation on proper self-maps that respects composition. -/
def properHomotopyCon : Con (ProperSelfMap X) where
  r f g := ProperlyHomotopic f.toMap g.toMap
  iseqv := ⟨fun f ↦ ProperlyHomotopic.refl f.proper, fun h ↦ ProperlyHomotopic.symm h,
    fun h h' ↦ ProperlyHomotopic.trans h h'⟩
  mul' h h' := ProperlyHomotopic.comp h h'

/-- `Map(X)`: the group of proper homotopy classes of proper homotopy equivalences of `X`. These
are the invertible elements of the monoid of proper homotopy classes of proper maps `X → X`. -/
abbrev MappingClassGroup : Type _ := ((properHomotopyCon X).Quotient)ˣ

variable {X}

theorem properHomotopyCon_iff {f g : ProperSelfMap X} :
    (f : (properHomotopyCon X).Quotient) = g ↔ ProperlyHomotopic f.toMap g.toMap :=
  Con.eq _

end MappingClassGroup

/-! ## Ends -/

section Ends

variable (X : Type*) [TopologicalSpace X]

/-- An end of `X`: for every compact set `K` one connected component of `X - K`, such that the
component of a larger compact set lies in the component of the smaller one. -/
structure SpaceEnd where
  /-- the component that belongs to a compact set -/
  comp : Compacts X → Set X
  /-- it is a connected component of the complement -/
  isComp : ∀ K : Compacts X, ∃ x ∈ (K : Set X)ᶜ, comp K = connectedComponentIn (K : Set X)ᶜ x
  /-- the choices are compatible -/
  anti : ∀ ⦃K L⦄, K ≤ L → comp L ⊆ comp K

variable {X}

/-- The map `f` carries the end `e` to itself: for every compact `K` there is a compact `L` such
that the component of `X - L` that belongs to `e` is mapped into the component of `X - K` that
belongs to `e`. -/
def FixesEnd (f : C(X, X)) (e : SpaceEnd X) : Prop :=
  ∀ K, ∃ L, f '' e.comp L ⊆ e.comp K

namespace SpaceEnd

variable (e : SpaceEnd X)

theorem nonempty (K : Compacts X) : (e.comp K).Nonempty := by
  obtain ⟨x, hx, h⟩ := e.isComp K
  exact ⟨x, by rw [h]; exact mem_connectedComponentIn hx⟩

theorem subset_compl (K : Compacts X) : e.comp K ⊆ (K : Set X)ᶜ := by
  obtain ⟨x, hx, h⟩ := e.isComp K
  rw [h]
  exact connectedComponentIn_subset _ _

theorem isPreconnected (K : Compacts X) : IsPreconnected (e.comp K) := by
  obtain ⟨x, hx, h⟩ := e.isComp K
  rw [h]
  exact isPreconnected_connectedComponentIn

/-- A connected set outside `K` that meets the component of an end lies in it. -/
theorem subset_of_isPreconnected {K : Compacts X} {T : Set X} (hT : IsPreconnected T)
    (hTK : T ⊆ (K : Set X)ᶜ) {y : X} (hy : y ∈ T) (hye : y ∈ e.comp K) : T ⊆ e.comp K := by
  obtain ⟨x, hx, h⟩ := e.isComp K
  rw [h] at hye ⊢
  rw [connectedComponentIn_eq hye]
  exact hT.subset_connectedComponentIn hy hTK

end SpaceEnd

theorem fixesEnd_id (e : SpaceEnd X) : FixesEnd (ContinuousMap.id X) e :=
  fun K ↦ ⟨K, by rintro _ ⟨x, hx, rfl⟩; exact hx⟩

theorem FixesEnd.comp {f g : C(X, X)} {e : SpaceEnd X} (hg : FixesEnd g e) (hf : FixesEnd f e) :
    FixesEnd (g.comp f) e := by
  intro K
  obtain ⟨L, hL⟩ := hg K
  obtain ⟨M, hM⟩ := hf L
  refine ⟨M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hL ⟨f x, hM ⟨x, hx, rfl⟩, rfl⟩

/-- Properly homotopic maps fix the same ends. -/
theorem FixesEnd.of_properlyHomotopic {f g : C(X, X)} {e : SpaceEnd X} (hf : FixesEnd f e)
    (h : ProperlyHomotopic f g) : FixesEnd g e := by
  intro K
  obtain ⟨H, hH⟩ := h
  obtain ⟨L, hL⟩ := hf K
  have hC : IsCompact (Prod.snd '' (H ⁻¹' (K : Set X))) :=
    (hH.isCompact_preimage K.isCompact).image continuous_snd
  let C : Compacts X := ⟨Prod.snd '' (H ⁻¹' (K : Set X)), hC⟩
  refine ⟨C ⊔ L, ?_⟩
  obtain ⟨x, hx⟩ := e.nonempty (C ⊔ L)
  have hsub : ∀ y ∈ e.comp (C ⊔ L), y ∉ Prod.snd '' (H ⁻¹' (K : Set X)) := by
    intro y hy hyC
    refine e.subset_compl _ hy ?_
    rw [Compacts.coe_sup]
    exact Or.inl hyC
  have hT : IsPreconnected (H '' (univ ×ˢ e.comp (C ⊔ L))) :=
    (isPreconnected_univ.prod (e.isPreconnected _)).image _ H.continuous.continuousOn
  have hTK : H '' (univ ×ˢ e.comp (C ⊔ L)) ⊆ (K : Set X)ᶜ := by
    rintro _ ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩ hyK
    exact hsub y hy ⟨(t, y), hyK, rfl⟩
  have hfx : f x ∈ e.comp K := hL ⟨x, e.anti le_sup_right hx, rfl⟩
  have hsub' := e.subset_of_isPreconnected hT hTK
    ⟨((0 : I), x), ⟨mem_univ _, hx⟩, H.apply_zero x⟩ hfx
  rintro _ ⟨y, hy, rfl⟩
  exact hsub' ⟨((1 : I), y), ⟨mem_univ _, hy⟩, H.apply_one y⟩

/-- If `f` and `g ∘ f` fix an end and `g` is proper, then `g` fixes this end. -/
theorem FixesEnd.of_comp {f g : C(X, X)} {e : SpaceEnd X} (hg : IsProperMap g)
    (hf : FixesEnd f e) (hgf : FixesEnd (g.comp f) e) : FixesEnd g e := by
  intro K
  let L : Compacts X := ⟨g ⁻¹' (K : Set X), hg.isCompact_preimage K.isCompact⟩
  obtain ⟨M₁, hM₁⟩ := hf L
  obtain ⟨M₂, hM₂⟩ := hgf K
  obtain ⟨x, hx⟩ := e.nonempty (M₁ ⊔ M₂)
  refine ⟨L, e.subset_of_isPreconnected ((e.isPreconnected L).image _ g.continuous.continuousOn)
    ?_ ⟨f x, hM₁ ⟨x, e.anti le_sup_left hx, rfl⟩, rfl⟩ (hM₂ ⟨x, e.anti le_sup_right hx, rfl⟩)⟩
  rintro _ ⟨y, hy, rfl⟩
  exact e.subset_compl L hy

end Ends

/-! ## The pure mapping class group -/

section Pure

variable (X : Type*) [TopologicalSpace X] [T2Space X]

/-- `PMap(X)`: the mapping classes all of whose representatives fix every end of `X`. (One
representative is enough, by `FixesEnd.of_properlyHomotopic`.) -/
def PureMappingClassGroup : Subgroup (MappingClassGroup X) where
  carrier := {u | ∀ f : ProperSelfMap X, (f : (properHomotopyCon X).Quotient) = u.val →
    ∀ e : SpaceEnd X, FixesEnd f.toMap e}
  mul_mem' := by
    intro u v hu hv f hf e
    obtain ⟨g, hg⟩ := Con.mk'_surjective (c := properHomotopyCon X) u.val
    obtain ⟨h, hh⟩ := Con.mk'_surjective (c := properHomotopyCon X) v.val
    have key : ((g * h : ProperSelfMap X) : (properHomotopyCon X).Quotient) = f := by
      rw [hf, Units.val_mul, ← hg, ← hh]
      rfl
    exact ((hu g hg e).comp (hv h hh e)).of_properlyHomotopic (properHomotopyCon_iff.1 key)
  one_mem' := by
    intro f hf e
    exact (fixesEnd_id e).of_properlyHomotopic
      (properHomotopyCon_iff (f := 1) (g := f) |>.1 hf.symm)
  inv_mem' := by
    intro u hu g hg e
    obtain ⟨f, hf⟩ := Con.mk'_surjective (c := properHomotopyCon X) u.val
    have key : ((1 : ProperSelfMap X) : (properHomotopyCon X).Quotient) =
        ((g * f : ProperSelfMap X) : (properHomotopyCon X).Quotient) := by
      have h1 : u⁻¹.val * u.val = 1 := u.inv_mul
      rw [← hg, ← hf] at h1
      exact h1.symm
    exact (hu f hf e).of_comp g.proper
      ((fixesEnd_id e).of_properlyHomotopic (properHomotopyCon_iff.1 key))

end Pure

/-! ## The graphs -/

/-- `Γ_{n,r}` as a set: `n + r` rays from the origin of `ℝ^(n+r)`, and at each of the points
`1, 2, 3, …` of each of the first `n` rays a circle, attached at its point `1`. -/
def rayGraphSet (n r : ℕ) : Set ((Fin n ⊕ Fin r → ℝ) × Circle) :=
  {x | (∃ (j : Fin n ⊕ Fin r) (t : ℝ), 0 ≤ t ∧ x = (Pi.single j t, 1)) ∨
    ∃ (i : Fin n) (k : ℕ) (z : Circle), x = (Pi.single (Sum.inl i) ((k : ℝ) + 1), z)}

/-- The graph `Γ_{n,r}` with `n` ends accumulated by loops and `r` rays. -/
abbrev RayGraph (n r : ℕ) : Type := rayGraphSet n r

/-- The question of Domat, Hoganson and Kwak, for one `n`. -/
def IsomorphicWithOneMoreRay (n : ℕ) : Prop :=
  Nonempty (PureMappingClassGroup (RayGraph n 0) ≃* PureMappingClassGroup (RayGraph n 1))

end RayGraphs
