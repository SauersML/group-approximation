import GroupApproximation.StrictCat.Cat

/-!
# Adding one cell to a strict infinity-category without identities

* `NUCat.Attach i m x`: the category `V` is `U` with one cell `x` of dimension `m` freely added,
  along the functor `i : U ⟶ V`. This is the pushout along the inclusion of the boundary of the
  `m`-dimensional disk (S. Henry, arXiv:1711.00744 and arXiv:1807.02627, 6.1).
* `NUCat.Once i x w`: the arrow `w` of `V` is built from `x` by composing with arrows of `U`, so
  that `x` occurs in it exactly once.
-/

set_option autoImplicit false

open CategoryTheory

namespace Simpson

universe u

namespace NUCat

/-- `V` is `U` with one cell `x` of dimension `m` freely added. The two ends of `x` are arrows of
`U`, and a functor on `V` is a functor on `U` together with an arrow that fits to the ends. The
functor `i` is injective; without this field `V` could be a quotient of `U` with a cell added, since
`free` speaks about all arrows of `U` that go to an end of `x`. -/
structure Attach {U V : NUCat.{u}} (i : U ⟶ V) (m : ℕ) (x : V.carrier) : Prop where
  dim : V.str.HasDim m x
  inj : Function.Injective i.toFun
  src : ∀ l, m = l + 1 → ∃ a, i.toFun a = V.str.src l x
  tgt : ∀ l, m = l + 1 → ∃ a, i.toFun a = V.str.tgt l x
  free : ∀ (D : NUCat.{u}) (f : U ⟶ D) (d : D.carrier), D.str.HasDim m d →
    (∀ l a, m = l + 1 → i.toFun a = V.str.src l x → D.str.src l d = f.toFun a) →
    (∀ l a, m = l + 1 → i.toFun a = V.str.tgt l x → D.str.tgt l d = f.toFun a) →
    ∃! g : V ⟶ D, i ≫ g = f ∧ g.toFun x = d

/-- `w` is built from `x` by composing with arrows that come from `U`: `x` occurs in it once. -/
inductive Once {U V : NUCat.{u}} (i : U ⟶ V) (x : V.carrier) : V.carrier → Prop
  | self : Once i x x
  | left (k : ℕ) (w : V.carrier) (a : U.carrier) (h : V.str.tgt k w = V.str.src k (i.toFun a)) :
      Once i x w → Once i x (V.str.comp k w (i.toFun a) h)
  | right (k : ℕ) (w : V.carrier) (a : U.carrier) (h : V.str.tgt k (i.toFun a) = V.str.src k w) :
      Once i x w → Once i x (V.str.comp k (i.toFun a) w h)

end NUCat

end Simpson
