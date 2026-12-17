import Mathlib.Algebra.BigOperators.Fin
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.CategoryTheory.LiftingProperties.Basic
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.CategoryTheory.Yoneda

/-!
# Semi-simplicial sets: boundaries, horns, Kan complexes, trivial fibrations

Definitions only, and the few facts that show that they say what they should. The semi-simplex
category, subfunctors and lifting properties are Mathlib's. The notions are those of
C. P. Rourke and B. J. Sanderson, *Δ-sets I: homotopy theory*, Quart. J. Math. 22 (1971).
-/

set_option autoImplicit false

open CategoryTheory Opposite

namespace Simpson

/-- Semi-simplicial sets: presheaves on finite ordinals and injective monotone maps. -/
abbrev SSSet := SemiSimplexCategoryᵒᵖ ⥤ Type

namespace SSSet

/-- The image of the vertex `x` under a face map. -/
def vert {k m : SemiSimplexCategory} (α : k ⟶ m) (x : Fin (k.len + 1)) : Fin (m.len + 1) :=
  SemiSimplexCategory.homEquiv α x

theorem vert_comp {k l m : SemiSimplexCategory} (α : k ⟶ l) (β : l ⟶ m) (x : Fin (k.len + 1)) :
    vert (α ≫ β) x = vert β (vert α x) :=
  congrArg (fun e : Fin (k.len + 1) ↪o Fin (m.len + 1) => e x)
    (SemiSimplexCategory.homEquiv_comp α β)

theorem vert_id {k : SemiSimplexCategory} (x : Fin (k.len + 1)) : vert (𝟙 k) x = x :=
  congrArg (fun e : Fin (k.len + 1) ↪o Fin (k.len + 1) => e x) (SemiSimplexCategory.homEquiv_id k)

theorem vert_strictMono {k m : SemiSimplexCategory} (α : k ⟶ m) : StrictMono (vert α) :=
  (SemiSimplexCategory.homEquiv α).strictMono

theorem hom_ext_vert {k m : SemiSimplexCategory} {α β : k ⟶ m} (h : ∀ x, vert α x = vert β x) :
    α = β :=
  SemiSimplexCategory.hom_ext (RelEmbedding.ext h)

/-- The standard simplex. -/
abbrev simplex (n : ℕ) : SSSet := yoneda.obj (SemiSimplexCategory.mk n)

theorem len_le {k m : SemiSimplexCategory} (α : k ⟶ m) : k.len ≤ m.len := by
  have h := Fintype.card_le_of_injective _ (vert_strictMono α).injective
  simpa using h

/-- The faces of the simplex of dimension below `n`. -/
def boundarySub (n : ℕ) : Subfunctor (simplex n) where
  obj k := {_α | k.unop.len < n}
  map f _ h := lt_of_le_of_lt (len_le f.unop) h

/-- The faces of the simplex that leave out some vertex in `J`. -/
def avoiding (n : ℕ) (J : Set (Fin (n + 1))) : Subfunctor (simplex n) where
  obj k := {α | ∃ i ∈ J, ∀ x, vert (k := k.unop) (m := ⟨n⟩) α x ≠ i}
  map := by
    rintro k l f α ⟨i, hi, h⟩
    refine ⟨i, hi, fun x => ?_⟩
    change vert (f.unop ≫ (show k.unop ⟶ ⟨n⟩ from α)) x ≠ i
    rw [vert_comp]
    exact h _

/-- The boundary of the simplex. -/
def boundary (n : ℕ) : SSSet := (boundarySub n).toFunctor

/-- The inclusion of the boundary. -/
def boundaryι (n : ℕ) : boundary n ⟶ simplex n := (boundarySub n).ι

/-- The horn: the faces that leave out some vertex other than `k`. -/
def horn (n : ℕ) (k : Fin (n + 1)) : SSSet := (avoiding n {i | i ≠ k}).toFunctor

/-- The inclusion of the horn. -/
def hornι (n : ℕ) (k : Fin (n + 1)) : horn n k ⟶ simplex n := (avoiding n {i | i ≠ k}).ι

/-- Kan complexes: every horn can be filled. -/
def Kan : ObjectProperty SSSet := fun X =>
  ∀ (n : ℕ) (k : Fin (n + 2)) (f : horn (n + 1) k ⟶ X), ∃ g, hornι (n + 1) k ≫ g = f

/-- Trivial fibrations: the right lifting property against the inclusions of the boundaries. -/
def TrivFib {X Y : SSSet} (p : X ⟶ Y) : Prop := ∀ n, HasLiftingProperty (boundaryι n) p

/-- The trivial fibrations between Kan complexes. -/
def trivFib : MorphismProperty Kan.FullSubcategory := fun _ _ p => TrivFib p.hom

/-- The inclusion of the facet opposite to the vertex `i`. -/
def coface {n : ℕ} (i : Fin (n + 2)) :
    SemiSimplexCategory.mk n ⟶ SemiSimplexCategory.mk (n + 1) :=
  SemiSimplexCategory.homEquiv.symm (Fin.succAboveOrderEmb i)

theorem vert_coface {n : ℕ} (i : Fin (n + 2)) (x : Fin (n + 1)) :
    vert (coface i) x = i.succAbove x :=
  congrArg (fun e : Fin (n + 1) ↪o Fin (n + 2) => e x)
    (SemiSimplexCategory.homEquiv.apply_symm_apply (Fin.succAboveOrderEmb i))

/-- The facet of `x` opposite to the vertex `i`. -/
def face (X : SSSet) {n : ℕ} (i : Fin (n + 2)) (x : X.obj (op ⟨n + 1⟩)) : X.obj (op ⟨n⟩) :=
  X.map (coface i).op x

/-- The coboundary of a cochain with coefficients in `A`: the alternating sum over the facets. -/
def δ {X : SSSet} {A : Type*} [AddCommGroup A] (n : ℕ) :
    (X.obj (op ⟨n⟩) → A) →+ (X.obj (op ⟨n + 1⟩) → A) where
  toFun c := fun x => ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • c (X.face i x)
  map_zero' := by funext x; simp
  map_add' c c' := by funext x; simp [Finset.sum_add_distrib]

theorem δ_apply {X : SSSet} {A : Type*} [AddCommGroup A] (n : ℕ) (c : X.obj (op ⟨n⟩) → A)
    (x : X.obj (op ⟨n + 1⟩)) :
    δ n c x = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • c (X.face i x) := rfl

end SSSet

end Simpson
