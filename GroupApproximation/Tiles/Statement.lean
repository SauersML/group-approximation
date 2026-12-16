import GroupApproximation.Algebra.PermutationalWreath
import GroupApproximation.Sofic.Sofic
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Tiles in wreath products with free groups: the statements

A finite subset `T` of a group `G` is a *tile* if `G` is a disjoint union of translates `c T`.  A group is
*monotileable* if every finite subset of it lies in a tile.  It is not known whether every group is monotileable
(a question of Chou and of Weiss).

The wreath product `F₂ ≀ L` of the free group `F₂` with a group `L` is the group of all pairs `(f, l)`, where `l` is
an element of `L` and `f : L → F₂` is a function with `f s = 1` for all but finitely many `s`, with the product
`(f, l) (f', l') = (s ↦ f s * f' (l⁻¹ s), l l')`.

This file contains only definitions.  The proofs are in `Answer.lean`.

* `WreathProductsHaveCheapTiles`: for *every* group `L`, any `m ≥ 1` elements of `F₂ ≀ L` lie in a tile with at most
  `2 m` elements.
* `WreathProductsAreMonotileable`: so `F₂ ≀ L` is monotileable, for every group `L`.
* `FiniteTopCostsAtMostItsOrder`: if `L` is finite, then any `m ≥ 1` elements of `F₂ ≀ L` lie in a tile with at most
  `m + |L|` elements.
* `ExistsNonsoficWithCheapTiles`: there is a group that is not sofic in which any `m ≥ 1` elements lie in a tile with at
  most `2 m` elements.

The page `wreath-products-with-free-groups-have-cheap-tiles` of this repository has the theorem and its proof on paper.
Here we state part 1 and the upper bound of part 2, both only for `H = F₂`; the page allows every `H` in a larger class.
The upper bound of part 2 is stated here for all `m ≥ 1`; the page needs large `m` only for the equality
`f(m) = m + |L|`.  Not stated here: the lower bounds in parts 2 and 3, and part 4.

The last statement is not on the page.  It follows from the first one, applied to a group `L` that is not sofic, because
`L` is a subgroup of `F₂ ≀ L`.  The proof uses the group of `TwoTapes.Thirteen.paperGroup_not_approximable` in
`TwoTapes/Hotel/PaperGroup.lean`.  The first group known not to be sofic is on the page `openai-leavitt-unit-nonsofic`.
There is an earlier example with even smaller tiles: the free product `L * ℤ` is not sofic if `L` is not, and any `m`
elements of it lie in a tile with at most `m + 1` elements (J. MacManus and L. Mineh, arXiv:2401.09545).
-/

set_option autoImplicit false

namespace GroupApproximation.Tiles

universe u

/-- The finite set `T` is a *tile* of the group `G`: there is a set `C` such that every element of `G` is a product
`c * t` with `c ∈ C` and `t ∈ T` in exactly one way. -/
def IsTile {G : Type*} [Group G] (T : Finset G) : Prop :=
  ∃ C : Set G, ∀ g : G, ∃! p : G × G, p.1 ∈ C ∧ p.2 ∈ T ∧ p.1 * p.2 = g

/-- Every finite subset of `G` lies in a tile. -/
def IsMonotileable (G : Type*) [Group G] : Prop :=
  ∀ F : Finset G, ∃ T : Finset G, F ⊆ T ∧ IsTile T

/-- Any `m ≥ 1` elements of `G` lie in a tile with at most `2 m` elements.  Here `F` is nonempty because the empty set
is not a tile, so for `F = ∅` the bound `2 * 0` is impossible.  In `IsMonotileable` the empty `F` does no harm: it lies
in the tile `{1}`. -/
def HasCheapTiles (G : Type*) [Group G] : Prop :=
  ∀ F : Finset G, F.Nonempty → ∃ T : Finset G, F ⊆ T ∧ T.card ≤ 2 * F.card ∧ IsTile T

/-- The wreath product `F₂ ≀ L`: the functions `L → F₂` that are `1` at almost all places, extended by `L`, which
permutes the places by multiplication from the left. -/
abbrev F2Wreath (L : Type u) [Group L] : Type u := Wreath (FreeGroup (Fin 2)) L L

/-- The product in `F₂ ≀ L`, written out, first part: the values at the places. -/
theorem f2Wreath_mul_left {L : Type u} [Group L] (x y : F2Wreath L) (s : L) :
    (x * y).left.toFun s = x.left.toFun s * y.left.toFun (x.right⁻¹ * s) := rfl

/-- The product in `F₂ ≀ L`, written out, second part. -/
theorem f2Wreath_mul_right {L : Type u} [Group L] (x y : F2Wreath L) : (x * y).right = x.right * y.right := rfl

/-- For every group `L`, any `m ≥ 1` elements of `F₂ ≀ L` lie in a tile with at most `2 m` elements. -/
def WreathProductsHaveCheapTiles : Prop := ∀ (L : Type u) [Group L], HasCheapTiles (F2Wreath L)

/-- For every group `L` the group `F₂ ≀ L` is monotileable. -/
def WreathProductsAreMonotileable : Prop := ∀ (L : Type u) [Group L], IsMonotileable (F2Wreath L)

/-- If `L` is finite, then any `m ≥ 1` elements of `F₂ ≀ L` lie in a tile with at most `m + |L|` elements. -/
def FiniteTopCostsAtMostItsOrder : Prop :=
  ∀ (L : Type u) [Group L] [Finite L] (F : Finset (F2Wreath L)), F.Nonempty →
    ∃ T : Finset (F2Wreath L), F ⊆ T ∧ T.card ≤ F.card + Nat.card L ∧ IsTile T

/-- There is a group that is not sofic in which any `m ≥ 1` elements lie in a tile with at most `2 m` elements. -/
def ExistsNonsoficWithCheapTiles : Prop :=
  ∃ (G : Type) (_ : Group G), ¬ IsSofic G ∧ HasCheapTiles G

end GroupApproximation.Tiles
