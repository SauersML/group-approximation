/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.AcyclicModels
public import K1Injectivity.CharClass.SteenrodDiagonal

/-! # The mod-2 singular chain complex with `Finsupp` carriers -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

open CategoryTheory AlgebraicTopology Simplicial SimplexCategory
open K1Injectivity.Singular
open K1Injectivity.Singular.AlexanderWhitney

noncomputable section

/-! ## 1. Characteristic two for morphisms of `ZMod 2`-modules -/

/-- Every morphism of `ZMod 2`-modules is `2`-torsion. -/
theorem ModuleCatZMod2.hom_add_self {A B : ModuleCat.{0} (ZMod 2)} (f : A ⟶ B) :
    f + f = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  rw [← two_smul (ZMod 2) (f.hom x), show (2 : ZMod 2) = 0 from by decide, zero_smul]

/-- Negation is trivial on morphisms of `ZMod 2`-modules. -/
theorem ModuleCatZMod2.neg_eq_self {A B : ModuleCat.{0} (ZMod 2)} (f : A ⟶ B) : -f = f :=
  neg_eq_iff_add_eq_zero.2 (ModuleCatZMod2.hom_add_self f)

/-- The alternating sign is invisible over `ZMod 2`. -/
theorem ModuleCatZMod2.neg_one_pow_zsmul {A B : ModuleCat.{0} (ZMod 2)} (i : ℕ)
    (f : A ⟶ B) : ((-1 : ℤ) ^ i) • f = f := by
  rcases Nat.even_or_odd i with h | h
  · rw [h.neg_one_pow, one_zsmul]
  · rw [h.neg_one_pow, neg_zsmul, one_zsmul, ModuleCatZMod2.neg_eq_self]

/-! ## 2. The functor -/

/-- The singular simplicial set of a space, with free `ZMod 2`-coefficients
taken levelwise. -/
def singFreeSimplicial : TopCat.{0} ⥤ SimplicialObject (ModuleCat.{0} (ZMod 2)) :=
  TopCat.toSSet.{0} ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.free (ZMod 2))

/-- **The mod-2 singular chain complex, with `Finsupp` carriers.** -/
def singFree : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ :=
  singFreeSimplicial ⋙ alternatingFaceMapComplex (ModuleCat.{0} (ZMod 2))

/-! ## 3. The differential is the unsigned face sum -/

/-- The `i`-th face morphism of the mod-2 singular chain complex. -/
def singFace (X : TopCat.{0}) (n : ℕ) (i : Fin (n + 2)) :
    (singFree.obj X).X (n + 1) ⟶ (singFree.obj X).X n :=
  ModuleCat.ofHom (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (faceSimplex X n i))

theorem singFace_single (X : TopCat.{0}) (n : ℕ) (i : Fin (n + 2))
    (σ : singularSimplices X (n + 1)) :
    (singFace X n i).hom (Finsupp.single σ 1)
      = Finsupp.single (faceSimplex X n i σ) 1 := by
  show (Finsupp.lmapDomain (ZMod 2) (ZMod 2) (faceSimplex X n i)) (Finsupp.single σ 1)
      = Finsupp.single (faceSimplex X n i σ) 1
  rw [Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_single

/-- **The differential of `singFree`, with the signs gone.**  Over `ZMod 2` the
alternating sum of the face maps is the plain sum. -/
theorem singFree_d (X : TopCat.{0}) (n : ℕ) :
    (singFree.obj X).d (n + 1) n = ∑ i : Fin (n + 2), singFace X n i := by
  have h : (singFree.obj X).d (n + 1) n
      = ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • singFace X n i :=
    alternatingFaceMapComplex_obj_d (singFreeSimplicial.obj X) n
  rw [h]
  exact Finset.sum_congr rfl fun i _ => ModuleCatZMod2.neg_one_pow_zsmul _ _

/-- The differential on a basis element: the sum of the faces, unsigned. -/
theorem singFree_d_single (X : TopCat.{0}) (n : ℕ) (σ : singularSimplices X (n + 1)) :
    ((singFree.obj X).d (n + 1) n).hom (Finsupp.single σ 1)
      = ∑ i : Fin (n + 2), Finsupp.single (faceSimplex X n i σ) 1 := by
  rw [singFree_d, ModuleCat.hom_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => singFace_single X n i σ

end

end K1Injectivity.CharClass
