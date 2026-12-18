/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Poly.Polygraph

/-!
# The polygraph `N(C)` of a category

`NUCat.polyOf C` is the category that arises from nothing by adding a generator over each arrow `g`
of `C` for all possible ends: one for each sphere of `polyOf C` over the ends of `g`. In
S. Henry, arXiv:1807.02627, 6.2, this is the right adjoint `N` of the functor that takes a polygraph
to its free category.

* `NUCat.polyGen C`: its generators, and `NUCat.polyOf_isPolygraph`: it is free on them.
* `NUCat.polyTo C : polyOf C → C`, a trivial fibration (`NUCat.polyTo_trivFib`).
* `NUCat.exists_polyGen`: for a sphere and an arrow over it there is exactly one generator.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

universe u

namespace NUCat

/-- The category without arrows. -/
def nothing : NUCat.{u} := terminal.{u}.below 0

theorem nothing_elim (x : nothing.{u}.carrier) : False := Nat.not_lt_zero _ x.2

/-- A cell is determined by its ends and its image in `C`. -/
theorem Cells.eq_cell {U C : NUCat.{u}} {c : Hom U C} {G : C.carrier → Prop} {n m : Nat}
    {σ : (Cells.cat c G).Sphere n} {τ : (Cells.cat c G).Sphere m} {g g' : C.carrier}
    (hg : G g) (h : C.Fills n (σ.map (Cells.out c G)) g)
    (hg' : G g') (h' : C.Fills m (τ.map (Cells.out c G)) g')
    (hf : (Cells.cat c G).Fills n σ (Cells.cell m τ g' hg' h'))
    (ho : (Cells.out c G).toFun (Cells.cell m τ g' hg' h') = g) :
    Cells.cell m τ g' hg' h' = Cells.cell n σ g hg h := by
  obtain rfl : m = n := (Cells.dim_cell τ hg' h').symm.trans (dim_eq_iff.2 hf.hasDim)
  obtain rfl : τ = σ := (Cells.cell_fills τ hg' h').unique hf
  obtain rfl : g' = g := (Cells.out_cell τ hg' h').symm.trans ho
  rfl

variable (C : NUCat.{u})

/-- `N(C)`, as a category. -/
noncomputable def polyOf : NUCat.{u} :=
  Cells.cat (ofNothing (C := nothing) (E := C) nothing_elim) fun _ => True

/-- The generators of `N(C)`. -/
def polyGen : (polyOf C).carrier → Prop :=
  Cells.Gen (ofNothing (C := nothing) (E := C) nothing_elim) (fun _ => True) fun _ => True

/-- The functor from `N(C)` to `C`. -/
noncomputable def polyTo : Hom (polyOf C) C :=
  Cells.out (ofNothing (C := nothing) (E := C) nothing_elim) fun _ => True

/-- **`N(C)` is a polygraph.** -/
theorem polyOf_isPolygraph : IsPolygraph (polyOf C) (polyGen C) :=
  Cells.isPolygraph (isPolygraph_of_empty nothing_elim _)

/-- **`N(C) → C` is a trivial fibration.** -/
theorem polyTo_trivFib : TrivFib (polyTo C) := Cells.out_trivFib fun _ => trivial

variable {C}

/-- **For a sphere of `N(C)` and an arrow of `C` over it there is exactly one generator.** -/
theorem exists_polyGen {n : Nat} (σ : (polyOf C).Sphere n) {g : C.carrier}
    (h : C.Fills n (σ.map (polyTo C)) g) :
    ∃ e, (polyGen C e ∧ (polyOf C).Fills n σ e ∧ (polyTo C).toFun e = g) ∧
      ∀ e', polyGen C e' → (polyOf C).Fills n σ e' → (polyTo C).toFun e' = g → e' = e := by
  refine ⟨Cells.cell n σ g trivial h, ⟨Cells.gen_cell _ σ trivial h, Cells.cell_fills σ trivial h,
    Cells.out_cell σ trivial h⟩, fun e' he hf ho => ?_⟩
  rcases he with ⟨a, -, -⟩ | ⟨m, τ, g', hg', h', rfl⟩
  · exact (nothing_elim a).elim
  · exact Cells.eq_cell trivial h hg' h' hf ho

end NUCat

end HenryConjecture641.Lib
