/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.SemiSimplicial.Horns
public import HenryConjecture641.SemiSimplicial.Lifting
public import HenryConjecture641.Defs

/-!
# The definitions in the statement of the conjecture are those of the library: semi-simplicial sets

`Defs.lean` defines the horn `Λ^k[n + 1]` as the union of the facets opposite to the vertices
other than `k`. The library defines it by the vertices that a face leaves out. Here it is proved
that

* both give the same part of the simplex (`SSSet.horn_eq`);
* the fibrant objects of `SSSet.modelData` are the Kan complexes (`SSSet.fibrant_iff_kan`), and Kan
  fibrations are fibrations (`SSSet.fibration_of_horns`);
* the acyclic fibrations of `SSSet.modelData` are the trivial fibrations, that is, the maps with the
  right lifting property against the inclusions of the boundaries (`SSSet.trivFib_of_rlp`,
  `SSSet.acyclic_of_trivFib`).

The notions are those of S. Henry, arXiv:1807.02650, 5.2.1 and 5.5.6.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory Opposite

namespace HenryConjecture641

/-- Fibrant objects stay fibrant under isomorphisms. -/
theorem ModelData.fibrant_of_iso {C : Type*} [Category* C] (M : ModelData C) {X Y : C} (e : X ≅ Y)
    (h : M.Fibrant X) : M.Fibrant Y := by
  intro A B i hi f
  obtain ⟨g, hg⟩ := h i hi (f ≫ e.inv)
  refine ⟨g ≫ e.hom, ?_⟩
  rw [← Category.assoc, hg, Category.assoc, e.inv_hom_id, Category.comp_id]

namespace SSSet

/-! ## Horns -/

/-- The maps between representable presheaves, in any category. -/
theorem yoneda_map_apply.{v, u} {C : Type u} [Category.{v} C] {X Y : C} {l : Cᵒᵖ} (f : X ⟶ Y)
    (a : l.unop ⟶ X) : (yoneda.map f).app l a = a ≫ f := rfl

/-- The faces that lie in the facet opposite to `i`. -/
theorem mem_range_facet {n : ℕ} (i : Fin (n + 2)) {l : SemiSimplexCategoryᵒᵖ}
    (α : l.unop ⟶ SemiSimplexCategory.mk (n + 1)) :
    α ∈ (Subfunctor.range (yoneda.map (facet i))).obj l ↔
      ∃ a : l.unop ⟶ SemiSimplexCategory.mk n, a ≫ facet i = α := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (yoneda_map_apply (facet i) a).symm.trans ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, (yoneda_map_apply (facet i) a).trans ha⟩

/-- **The horn in the statement is the horn of the library.** -/
theorem horn_eq (n : ℕ) (k : Fin (n + 2)) :
    horn n k = Lib.SSSet.avoiding (n + 1) {i | i ≠ k} := by
  refine Subfunctor.ext (funext fun l => Set.ext fun α => ?_)
  rw [horn, Subfunctor.iSup_obj, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨i, hi⟩, h⟩
    obtain ⟨a, ha⟩ := (mem_range_facet i α).1 h
    refine ⟨i, hi, fun x e => ?_⟩
    have h₁ : Lib.SSSet.vert (facet i) (Lib.SSSet.vert a x) =
        i.succAbove (Lib.SSSet.vert a x) := Lib.SSSet.vert_coface i _
    have h₂ := congrArg (fun γ : l.unop ⟶ SemiSimplexCategory.mk (n + 1) =>
      Lib.SSSet.vert γ x) ha
    exact Fin.succAbove_ne i _
      (h₁.symm.trans ((Lib.SSSet.vert_comp a (facet i) x).symm.trans (h₂.trans e)))
  · rintro ⟨i, hi, h⟩
    obtain ⟨a, ha⟩ := Lib.SSSet.exists_factor (k := l.unop) α i h
    exact ⟨⟨i, hi⟩, (mem_range_facet i α).2 ⟨a, ha⟩⟩

/-! ## Fibrant objects and fibrations -/

variable {X Y : SSSet}

/-- **The fibrant objects are the Kan complexes.** -/
theorem fibrant_iff_kan : modelData.Fibrant X ↔ Lib.SSSet.Kan X := by
  constructor
  · intro h n k
    have h₁ : ∀ f : (horn n k).toFunctor ⟶ X, ∃ g, (horn n k).ι ≫ g = f :=
      h (horn n k).ι (MorphismProperty.ofHoms.mk
        (f := fun j : Σ n : ℕ, Fin (n + 2) => (horn j.1 j.2).ι) ⟨n, k⟩)
    rw [horn_eq] at h₁
    exact h₁
  · intro h
    have h₁ : ∀ (n : ℕ) (k : Fin (n + 2)) (f : (horn n k).toFunctor ⟶ X),
        ∃ g, (horn n k).ι ≫ g = f := by
      intro n k
      rw [horn_eq]
      exact h n k
    rintro A B i ⟨j⟩
    exact h₁ j.1 j.2

/-- A map with the right lifting property against the horns of the library is a fibration. -/
theorem fibration_of_horns {p : X ⟶ Y}
    (h : ∀ (n : ℕ) (k : Fin (n + 2)), HasLiftingProperty (Lib.SSSet.hornι (n + 1) k) p) :
    modelData.Fibration p := by
  rintro A B i ⟨⟨n, k⟩⟩
  have h₁ : HasLiftingProperty (Lib.SSSet.avoiding (n + 1) {i | i ≠ k}).ι p := h n k
  rw [← horn_eq] at h₁
  exact h₁

/-! ## Acyclic fibrations -/

/-- A map with the right lifting property against the monomorphisms is a trivial fibration. -/
theorem trivFib_of_rlp {p : X ⟶ Y} (h : modelData.cof.rlp p) : Lib.SSSet.TrivFib p := fun n =>
  h (Lib.SSSet.boundaryι n) (inferInstanceAs (Mono (Lib.SSSet.boundarySub n).ι))

/-- Trivial fibrations are fibrations with the right lifting property against the monomorphisms. -/
theorem acyclic_of_trivFib {p : X ⟶ Y} (h : Lib.SSSet.TrivFib p) :
    modelData.Fibration p ∧ modelData.cof.rlp p := by
  have h₁ : ∀ ⦃A B : SSSet⦄ (i : A ⟶ B), Mono i → HasLiftingProperty i p :=
    fun _ _ i _ => h.hasLiftingProperty i
  exact ⟨fibration_of_horns fun n k => h₁ (Lib.SSSet.hornι (n + 1) k)
    (inferInstanceAs (Mono (Lib.SSSet.avoiding (n + 1) {i | i ≠ k}).ι)),
    fun _ _ i hi => h₁ i hi⟩

end SSSet

end HenryConjecture641
