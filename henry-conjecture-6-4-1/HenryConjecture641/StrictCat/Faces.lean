/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.SemiSimplicial.Lifting
public import HenryConjecture641.StrictCat.Simplex

/-!
# The faces of the standard simplex, as basis elements and as morphisms

A basis element of the chain complex of the standard simplex is a non-empty set of vertices, and
such a set is the image of exactly one morphism of the semi-simplex category.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory Opposite

namespace HenryConjecture641.Lib

namespace DirCx

/-- The simplex with all vertices. -/
def whole (n : ℕ) : (simplex n).B := ⟨Finset.univ, Finset.univ_nonempty⟩

theorem card_whole (n : ℕ) : (whole n).1.card = n + 1 := Finset.card_fin (n + 1)

theorem whole_dim (n : ℕ) : (simplex n).dim (whole n) = n := by
  have h := card_whole n
  change (whole n).1.card - 1 = n
  omega

end DirCx

namespace SSSet

/-- The inclusion of simplices that belongs to a morphism of the semi-simplex category. -/
abbrev incl {k m : SemiSimplexCategory} (α : k ⟶ m) :
    DirCx.Incl (DirCx.simplex k.len) (DirCx.simplex m.len) :=
  DirCx.simplexIncl (SemiSimplexCategory.homEquiv α)

theorem incl_comp {k l m : SemiSimplexCategory} (α : k ⟶ l) (β : l ⟶ m)
    (s : (DirCx.simplex k.len).B) :
    (incl (α ≫ β)).toFun s = (incl β).toFun ((incl α).toFun s) :=
  congrArg (fun i : DirCx.Incl (DirCx.simplex k.len) (DirCx.simplex m.len) => i.toFun s)
    ((congrArg DirCx.simplexIncl (SemiSimplexCategory.homEquiv_comp α β)).trans
      (DirCx.simplexIncl_trans _ _))

/-- Every basis element is a face. -/
theorem exists_face {m : SemiSimplexCategory} (s : (DirCx.simplex m.len).B) :
    ∃ (k : SemiSimplexCategory) (β : k ⟶ m), (incl β).toFun (DirCx.whole k.len) = s := by
  have h₀ := Finset.card_pos.2 s.2
  have h : s.1.card = s.1.card - 1 + 1 := by omega
  refine ⟨⟨s.1.card - 1⟩, SemiSimplexCategory.homEquiv.symm (s.1.orderEmbOfFin h),
    Subtype.ext ?_⟩
  exact (congrArg (fun e : Fin (s.1.card - 1 + 1) ↪o Fin (m.len + 1) =>
    Finset.univ.map e.toEmbedding) (SemiSimplexCategory.homEquiv.apply_symm_apply _)).trans
      (Finset.map_orderEmbOfFin_univ s.1 h)

theorem card_incl_whole {k m : SemiSimplexCategory} (α : k ⟶ m) :
    ((incl α).toFun (DirCx.whole k.len)).1.card = k.len + 1 :=
  (Finset.card_map _).trans (DirCx.card_whole k.len)

theorem mem_incl_whole {k m : SemiSimplexCategory} (α : k ⟶ m) (i : Fin (m.len + 1)) :
    i ∈ ((incl α).toFun (DirCx.whole k.len)).1 ↔ ∃ x, vert α x = i :=
  Finset.mem_map.trans ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, Finset.mem_univ x, h⟩⟩

/-- A morphism is determined by its image. -/
theorem hom_eq_of_incl_whole {k m : SemiSimplexCategory} {α β : k ⟶ m}
    (h : (incl α).toFun (DirCx.whole k.len) = (incl β).toFun (DirCx.whole k.len)) : α = β := by
  have hα (x : Fin (k.len + 1)) : SemiSimplexCategory.homEquiv α x ∈
      ((incl α).toFun (DirCx.whole k.len)).1 := (mem_incl_whole α _).2 ⟨x, rfl⟩
  have hβ (x : Fin (k.len + 1)) : SemiSimplexCategory.homEquiv β x ∈
      ((incl α).toFun (DirCx.whole k.len)).1 := by
    rw [h]
    exact (mem_incl_whole β _).2 ⟨x, rfl⟩
  exact SemiSimplexCategory.homEquiv.injective
    ((Finset.orderEmbOfFin_unique' (card_incl_whole α) hα).trans
      (Finset.orderEmbOfFin_unique' (card_incl_whole α) hβ).symm)

end SSSet

end HenryConjecture641.Lib
