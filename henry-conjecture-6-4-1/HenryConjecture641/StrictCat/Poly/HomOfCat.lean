/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Poly.Extend
public import HenryConjecture641.StrictCat.Poly.PolyCat

/-!
# Maps of polygraphs to `N(C)` are functors to `C`

`Polygraph.exists_hom_ofCat`: a functor from the free category on a polygraph `M` to a category `C`
comes from exactly one map of polygraphs from `M` to `N(C)` (S. Henry, arXiv:1807.02627, 6.2). So
`N` is right adjoint to the functor that takes a polygraph to its free category. This is
`NUCat.IsPolygraph.existsUnique_polyOf`, written in the category of polygraphs.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib

universe u

namespace Polygraph

/-- **A functor from a polygraph to `C` comes from exactly one map to `N(C)`.** -/
theorem exists_hom_ofCat (M : Polygraph.{u}) {C : NUCat.{u}} (g : M.cat ⟶ C) :
    ∃! k : M ⟶ ofCat C, k.functor ≫ out C = g := by
  obtain ⟨F, ⟨gens, hF⟩, uniq⟩ := M.isPoly.existsUnique_polyOf g
  exact ⟨({ functor := F, map_gen := gens } : Polygraph.Hom M (ofCat C)), hF,
    fun k hk => hom_ext (uniq k.functor ⟨k.map_gen, hk⟩)⟩

/-- Two maps to `N(C)` that give the same functor to `C` are equal. -/
theorem ofCat_hom_ext {M : Polygraph.{u}} {C : NUCat.{u}} {k l : M ⟶ ofCat C}
    (h : k.functor ≫ out C = l.functor ≫ out C) : k = l := by
  obtain ⟨_, _, uniq⟩ := exists_hom_ofCat M (l.functor ≫ out C)
  exact (uniq k h).trans (uniq l rfl).symm

end Polygraph

end HenryConjecture641.Lib
