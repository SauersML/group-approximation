/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologySphere
public import K1Injectivity.CharClass.LIXRestrictionMap
public import K1Injectivity.CharClass.LIXSectionManuscript
public import K1Injectivity.CharClass.LIXThomClassTerm
public import K1Injectivity.CharClass.LemmaTwoStepCAbsEquiv
public import K1Injectivity.CharClass.ProjectiveSpaceSymmetry

/-! # `hres` is one nonvanishing statement -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.STW59
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

namespace ThomChernDeg

open LH

set_option linter.unusedSectionVars false

/-! ## 1. Two pieces of linear algebra -/

/-- A degree transport, as a linear equivalence. -/
def cohCastEquiv {Z : TopCat.{0}} {m m' : ℕ} (h : m = m') :
    Hmod2 Z m ≃ₗ[ZMod 2] Hmod2 Z m' where
  toFun := cohCast h
  invFun := cohCast h.symm
  map_add' := cohCast_add h
  map_smul' s a := cohCast_smul h s a
  left_inv _ := by subst h; rfl
  right_inv _ := by subst h; rfl

/-- **A linear map out of a line is injective as soon as it spares one nonzero
element.**  Over `F₂` a line has exactly two elements, so any nonzero class *is*
the generator. -/
theorem injective_of_line {A B : Type} [AddCommGroup A] [Module (ZMod 2) A]
    [AddCommGroup B] [Module (ZMod 2) B] (e : A ≃ₗ[ZMod 2] ZMod 2)
    (f : A →ₗ[ZMod 2] B) {a₀ : A} (ha₀ : a₀ ≠ 0) (hf : f a₀ ≠ 0) :
    Function.Injective f := by
  refine (injective_iff_map_eq_zero f).mpr fun a ha => ?_
  by_contra hane
  have h1 : e a ≠ 0 := fun h => hane (by simpa using congrArg e.symm h)
  have h2 : e a₀ ≠ 0 := fun h => ha₀ (by simpa using congrArg e.symm h)
  have key : ∀ x y : ZMod 2, x ≠ 0 → y ≠ 0 → x = y := by decide
  exact hf (by rw [← e.injective (key _ _ h1 h2)]; exact ha)

/-! ## 2. The relative group of the bundle pair is a line -/

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ} {G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ}

/-- **The relative group of the mapping-torus bundle pair is a line.**  The
degreewise Thom algebra identifies it with `H^0` of the base, and the base is
path-connected. -/
def lixRelLine (hGc : Continuous G) (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m)) :
    ↥(relCohomology (ZMod 2) (lixTotalPair hGc hGu) (lixPuncturedInTotal hGc hGu)
      (2 * lixRank dd)) ≃ₗ[ZMod 2] ZMod 2 :=
  (ThomDeg.thomEquiv
      (fun i => chernMul (hyperLH_range (lixBundle G hGc hGu) (lixRank dd)
        (rank_lixBundle G hGc hGu) (one_le_lixRank_dd dd)) i)
      (thomJmTotal (lixBundle G hGc hGu) (lixLHplus hGc hGu))
      (injective_thomJmTotal (lixBundle G hGc hGu) (one_le_lixRank_dd dd)
        (rank_lixBundle G hGc hGu) (lixLHplus hGc hGu))
      (range_thomJmTotal (lixBundle G hGc hGu) (rank_lixBundle G hGc hGu)
        (one_le_lixRank_dd dd) (lixLHplus hGc hGu))).trans
    ((cohCastEquiv (Z := TopCat.of (↥sphereOne × baseM dd))
        (by rw [Fin.val_last]; omega)).trans
      (cohZeroEquiv (TopCat.of (↥sphereOne × baseM dd))))

/-! ## 3. `hres` -/

/-- **`hres`, from the nonvanishing of the relative Euler class.**  This is the
whole of the injectivity `lix_topClass_ne_zero_of_local` asks for. -/
theorem injective_lixRes_of_ne_zero (hGc : Continuous G)
    (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m))
    (hne : (lixRes hGc hGu (2 * lixRank dd)).hom (lixThomClassTerm hGc hGu) ≠ 0) :
    Function.Injective (lixRes hGc hGu (2 * lixRank dd)).hom :=
  injective_of_line (lixRelLine hGc hGu) (lixRes hGc hGu (2 * lixRank dd)).hom
    (lixThomClassTerm_ne_zero hGc hGu) hne

end ThomChernDeg

end

end K1Injectivity.CharClass
