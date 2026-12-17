import GroupApproximation.StrictCat.Simplex
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory

set_option autoImplicit false

/-!
# Street's orientals as a functor

The category of the simplex with the vertices `0, ..., n` is Street's `n`-th oriental
(R. Steiner, arXiv:math/0403237, Example 3.8). An injective order preserving map of the vertices
gives a functor without identities, so the orientals form a cosimplicial object for the injective
maps.
-/

open CategoryTheory

namespace Simpson

/-- Street's `n`-th oriental. -/
def oriental (n : ℕ) : NUCat.{0} := (DirCx.simplex n).nu (DirCx.simplex_good n)

/-- The orientals, as a functor on the finite ordinals with the injective maps. -/
def orientals : SemiSimplexCategory ⥤ NUCat.{0} where
  obj n := oriental n.len
  map f := (DirCx.simplexIncl (SemiSimplexCategory.homEquiv f)).nuMap _ _
  map_id n := by
    rw [SemiSimplexCategory.homEquiv_id]
    exact (congrArg (fun i => DirCx.Incl.nuMap i _ _) DirCx.simplexIncl_refl).trans
      (DirCx.Incl.nuMap_refl _)
  map_comp f g := by
    rw [SemiSimplexCategory.homEquiv_comp]
    exact (congrArg (fun i => DirCx.Incl.nuMap i _ _) (DirCx.simplexIncl_trans _ _)).trans
      (DirCx.Incl.nuMap_trans _ _ _ _ _)

/-- The top arrow of an oriental: the atom of the whole simplex. -/
def top (n : ℕ) : (oriental n).carrier :=
  DirCx.simplexAtom (⟨Finset.univ, Finset.univ_nonempty⟩ : (DirCx.simplex n).B)

theorem top_hasDim (n : ℕ) : (oriental n).str.HasDim n (top n) := by
  have h := (DirCx.simplexAtom_isAtom
    (⟨Finset.univ, Finset.univ_nonempty⟩ : (DirCx.simplex n).B)).hasDim
  have hn : (DirCx.simplex n).dim ⟨Finset.univ, Finset.univ_nonempty⟩ = n := by
    change (Finset.univ : Finset (Fin (n + 1))).card - 1 = n
    rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  rwa [hn] at h

end Simpson
