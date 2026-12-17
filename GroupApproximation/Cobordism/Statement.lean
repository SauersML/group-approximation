import GroupApproximation.Cobordism.Bord
import GroupApproximation.Cobordism.Dualizable
import GroupApproximation.Cobordism.InfCat

/-!
# The statement of the cobordism hypothesis

`CobordismHypothesis n` is a proposition, not a theorem. It says that for every symmetric monoidal
(∞,n)-category `C` the evaluation at the framed point is a weak equivalence from the space of symmetric
monoidal functors `Bord n → C` onto the space of fully dualizable objects of `C`
(Baez and Dolan; Lurie, arXiv:0905.0465, Theorem 2.4.6 for `C` with duals, and Remark 2.4.8 for all `C`).

The space of symmetric monoidal functors is `mapSpace`. That is part (b) of Lurie's Remark 2.4.7. Part (a), that all
morphisms between such functors are invertible, is not in the statement.

That `Bord n` is an (∞,n)-category is not shown in these files. The statement does not need it: maps from any presheaf
into the injectively fibrant presheaf `C.X` compute the derived mapping space, and `C.X` satisfies the conditions of an
(∞,n)-category, so completing `Bord n` would not change that space.

Nothing here is a claim that it is proved.
-/

set_option autoImplicit false

open CategoryTheory Opposite

universe u

namespace GroupApproximation.Cobordism

-- `open Simplicial` would also bring in `|X|` for the geometric realization, and then `{x : T | p x}` is not
-- understood any more.
local notation "⦋" n "⦌" => SimplexCategory.mk n

/-! ## Mapping spaces of simplicial presheaves -/

section MapSpace

variable {J : Type} [Category.{0} J]

/-- An `l`-simplex of the mapping space from `A` to `X`: a natural map `A × Δ[l] → X`, written as a family of
maps indexed by the simplices of `Δ[l]`. -/
@[ext]
structure MapSimplex (A : J ⥤ SSet.{0}) (X : J ⥤ SSet.{u}) (l : SimplexCategory) where
  /-- the family of maps -/
  app : ∀ (j : J) (L : SimplexCategoryᵒᵖ), (L.unop ⟶ l) → (A.obj j).obj L → (X.obj j).obj L
  index : ∀ {j j' : J} (f : j ⟶ j') (L : SimplexCategoryᵒᵖ) (θ : L.unop ⟶ l) (a : (A.obj j).obj L),
    app j' L θ ((A.map f).app L a) = (X.map f).app L (app j L θ a)
  simplex : ∀ (j : J) {L L' : SimplexCategoryᵒᵖ} (g : L ⟶ L') (θ : L.unop ⟶ l)
    (a : (A.obj j).obj L),
    app j L' (g.unop ≫ θ) ((A.obj j).map g a) = (X.obj j).map g (app j L θ a)

/-- The space of maps from `A` to `X`. If `X` is injectively fibrant it is the derived mapping space, since
every simplicial presheaf is cofibrant. -/
def mapSpace (A : J ⥤ SSet.{0}) (X : J ⥤ SSet.{u}) : SSet.{u} where
  obj l := MapSimplex A X l.unop
  map t := ↾fun h =>
    { app := fun j L θ => h.app j L (θ ≫ t.unop)
      index := fun f L θ a => h.index f L (θ ≫ t.unop) a
      simplex := by
        intro j _ L' g θ a
        exact (congrArg (fun φ => h.app j L' φ ((A.obj j).map g a))
          (Category.assoc g.unop θ t.unop)).trans (h.simplex j g (θ ≫ t.unop) a) }
  map_id _ := ConcreteCategory.hom_ext _ _ fun h => MapSimplex.ext
    (funext fun j => funext fun L => funext fun θ => congrArg (h.app j L) (Category.comp_id θ))
  map_comp t t' := ConcreteCategory.hom_ext _ _ fun h => MapSimplex.ext
    (funext fun j => funext fun L => funext fun θ =>
      congrArg (h.app j L) (Category.assoc θ t'.unop t.unop).symm)

/-- The totally degenerate simplex on a vertex. -/
def degenerate (Y : SSet.{0}) (a : Y.obj (op ⦋0⦌)) (L : SimplexCategoryᵒᵖ) : Y.obj L :=
  Y.map (SimplexCategory.const L.unop ⦋0⦌ 0).op a

lemma map_degenerate (Y : SSet.{0}) (a : Y.obj (op ⦋0⦌)) {L L' : SimplexCategoryᵒᵖ} (g : L ⟶ L') :
    Y.map g (degenerate Y a L) = degenerate Y a L' :=
  (ConcreteCategory.congr_hom
    (CategoryTheory.Functor.map_comp Y (SimplexCategory.const L.unop ⦋0⦌ 0).op g) a).symm

/-- Evaluation at a vertex `a` of `A` over the index `j`. -/
def evalAt (A : J ⥤ SSet.{0}) (X : J ⥤ SSet.{u}) (j : J) (a : (A.obj j).obj (op ⦋0⦌)) :
    mapSpace A X ⟶ X.obj j where
  app L := ↾fun h => h.app j L (𝟙 L.unop) (degenerate (A.obj j) a L)
  naturality L L' g := ConcreteCategory.hom_ext _ _ fun h => by
    change h.app j L' (𝟙 L'.unop ≫ g.unop) (degenerate (A.obj j) a L') =
      (X.obj j).map g (h.app j L (𝟙 L.unop) (degenerate (A.obj j) a L))
    rw [← h.simplex j g (𝟙 L.unop), map_degenerate, Category.id_comp, Category.comp_id]

end MapSpace

/-! ## The statement -/

/-- The framed point as an object of `Bord n`. -/
noncomputable def point (n : ℕ) : ((Bord n).obj (cell n 0)).obj (op ⦋0⦌) :=
  pointCell n (fun i => ((cell n 0).2 i).unop.len) 0

/-- Evaluation of symmetric monoidal functors `Bord n → C` at the framed point. -/
noncomputable def evalPoint {n : ℕ} (C : SymMonInfCat.{u} n) :
    mapSpace (Bord n) C.X ⟶ C.X.obj (cell n 0) :=
  evalAt (Bord n) C.X (cell n 0) (point n)

/-- **The cobordism hypothesis** in dimension `n`, as a statement: for every symmetric monoidal
(∞,n)-category `C` the value of a functor at the point is fully dualizable, and evaluation at the point is
a weak equivalence from the space of symmetric monoidal functors `Bord n → C` to the space of fully
dualizable objects of `C`. -/
def CobordismHypothesis (n : ℕ) : Prop :=
  ∀ C : SymMonInfCat.{u} n,
    ∃ h : SSet.Subcomplex.range (evalPoint C) ≤ fullyDualizable C.X,
      IsWeakEq (SSet.Subcomplex.lift (evalPoint C) h)

end GroupApproximation.Cobordism
