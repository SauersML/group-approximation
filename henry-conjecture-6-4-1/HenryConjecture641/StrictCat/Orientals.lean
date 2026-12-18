/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Simplex
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory

/-!
# Street's orientals as a functor

The category of the simplex with the vertices `0, ..., n` is Street's `n`-th oriental
(R. Steiner, arXiv:math/0403237, Example 3.8). An injective order preserving map of the vertices
gives a functor without identities, so the orientals form a cosimplicial object for the injective
maps.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib

/-- Street's `n`-th oriental. -/
def oriental (n : ℕ) : NUCat.{0} := (DirCx.simplex n).nu (DirCx.simplex_good n)

/-- The functor of an injective order preserving map of the vertices. -/
def orientalMap {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) : oriental n ⟶ oriental m :=
  (DirCx.simplexIncl f).functor (DirCx.simplex_good n) (DirCx.simplex_good m)

theorem orientalMap_refl (n : ℕ) :
    orientalMap (RelEmbedding.refl (· ≤ ·) : Fin (n + 1) ↪o Fin (n + 1)) = 𝟙 (oriental n) := by
  unfold orientalMap
  rw [DirCx.simplexIncl_refl]
  exact DirCx.Incl.functor_refl (DirCx.simplex_good n)

theorem orientalMap_trans {n m k : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1))
    (g : Fin (m + 1) ↪o Fin (k + 1)) :
    orientalMap (f.trans g) = orientalMap f ≫ orientalMap g := by
  unfold orientalMap
  rw [DirCx.simplexIncl_trans]
  exact DirCx.Incl.functor_trans _ _ (DirCx.simplex_good n) (DirCx.simplex_good m)
    (DirCx.simplex_good k)

/-- The orientals, as a functor on the finite ordinals with the injective maps. -/
def orientals : SemiSimplexCategory ⥤ NUCat.{0} where
  obj n := oriental n.len
  map f := orientalMap (SemiSimplexCategory.homEquiv f)
  map_id n := (congrArg orientalMap (SemiSimplexCategory.homEquiv_id n)).trans
    (orientalMap_refl n.len)
  map_comp f g := (congrArg orientalMap (SemiSimplexCategory.homEquiv_comp f g)).trans
    (orientalMap_trans _ _)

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

end HenryConjecture641.Lib
