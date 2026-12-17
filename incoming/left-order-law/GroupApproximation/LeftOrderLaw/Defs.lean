import GroupApproximation.TwoTapes.Orders.Indicable
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Left-orderable groups, laws, and local indicability: the statement

**A. Navas, *Groups, orders, and laws*, Groups Geom. Dyn. 8 (2014), 863–882, arXiv:1405.0912,
page 2:**

> even for left-orderable groups satisfying a law, local indicability remains an open question.

The theorem of this folder is `exists_surjective_int_of_law` in `Main.lean`:

    theorem exists_surjective_int_of_law {G : Type*} [Group G]
        (hG : LeftOrderable G) (hw : SatisfiesLaw G)
        (H : Subgroup G) (hH : H.FG) (hne : H ≠ ⊥) :
        ∃ φ : H →* Multiplicative ℤ, Function.Surjective φ

Nothing is assumed.  The words in it mean the following.

* `LeftOrderable G` is defined in `TwoTapes/Orders/Cone.lean`: there is a total order on `G` such
  that `b ≤ c` implies `a b ≤ a c`.  The order is not part of the data, and nothing is asked of
  multiplication on the right.
* `SatisfiesLaw G` is defined in this file: there are a number `n` and a nontrivial element `w` of
  the free group with `n` letters that every choice of `n` elements of `G` sends to `1`.  An element
  of the free group is the same as a reduced word.
* The rest says that `G` is *locally indicable*: every finitely generated subgroup `H` maps onto the
  integers.  The trivial subgroup has no such map, and so it is left out, as usual.

`TwoTapes/Orders/Indicable.lean` defines `LocallyIndicable G` with a homomorphism to the integers
that is not trivial, in place of a surjective one.  This form is `locallyIndicable_of_law`.
-/

namespace GroupApproximation
namespace LeftOrderLaw

/-- The group satisfies a law: a nontrivial element of a free group of finite rank that every
homomorphism to `G` sends to `1`. -/
def SatisfiesLaw (G : Type*) [Group G] : Prop :=
  ∃ (n : ℕ) (w : FreeGroup (Fin n)), w ≠ 1 ∧ ∀ f : Fin n → G, FreeGroup.lift f w = 1

end LeftOrderLaw
end GroupApproximation
