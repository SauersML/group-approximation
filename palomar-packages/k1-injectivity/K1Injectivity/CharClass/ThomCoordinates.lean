/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXThomClassTerm

/-! # The Thom class in coordinates -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.STW59
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

namespace ThomDeg

variable {R : Type} [CommRing R] {r : ℕ} {M : Fin (r + 1) → Type}
variable [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
variable (g : ∀ i : Fin r, M (Fin.last r) →ₗ[R] M i.castSucc)

/-- **The coordinates of the Thom class.**  `thomEquiv` is built from `thomLift`,
so the class it names has exactly `thomLift`'s coordinates. -/
theorem jm_thomEquiv_symm {P : Type} [AddCommGroup P] [Module R P]
    (jm : P →ₗ[R] (∀ i, M i)) (hinj : Function.Injective jm)
    (hrange : LinearMap.range jm = LinearMap.ker (restrictMap g))
    (x : M (Fin.last r)) :
    jm ((thomEquiv g jm hinj hrange).symm x) = thomLift g x := by
  have h : (kerEquiv g) x
      = (LinearEquiv.ofEq _ _ hrange)
        ((LinearEquiv.ofInjective jm hinj)
          ((thomEquiv g jm hinj hrange).symm x)) := by
    conv_lhs => rw [← (thomEquiv g jm hinj hrange).apply_symm_apply x]
    exact (kerEquiv g).apply_symm_apply _
  have h2 := congrArg (fun y : LinearMap.ker (restrictMap g) => (y : ∀ i, M i)) h
  simpa [kerEquiv] using h2.symm

end ThomDeg

/-! ## At the mapping-torus bundle -/

open ThomChernDeg LH

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ} {G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ}

set_option linter.unusedSectionVars false

/-- **The coordinates of the LIX Thom class.**  Its top coordinate is the unit of
the base in degree zero, and the rest are the Chern coefficients of the
hyperplane's presentation acting on it.  Every later step of `hres` computes with
this and nothing else about the class. -/
theorem thomJmTotal_lixThomClassTerm (hGc : Continuous G)
    (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m)) :
    thomJmTotal (lixBundle G hGc hGu) (lixLHplus hGc hGu) (lixThomClassTerm hGc hGu)
      = ThomDeg.thomLift
          (fun i => chernMul (hyperLH_range (lixBundle G hGc hGu) (lixRank dd)
            (rank_lixBundle G hGc hGu) (one_le_lixRank_dd dd)) i)
          (lixTopCoeff dd) :=
  ThomDeg.jm_thomEquiv_symm
    (M := fun i : Fin (lixRank dd + 1) =>
      Hmod2 (TopCat.of (↥sphereOne × baseM dd)) (2 * lixRank dd - 2 * (i : ℕ)))
    (fun i => chernMul (hyperLH_range (lixBundle G hGc hGu) (lixRank dd)
      (rank_lixBundle G hGc hGu) (one_le_lixRank_dd dd)) i)
    (thomJmTotal (lixBundle G hGc hGu) (lixLHplus hGc hGu))
    (injective_thomJmTotal (lixBundle G hGc hGu) (one_le_lixRank_dd dd)
      (rank_lixBundle G hGc hGu) (lixLHplus hGc hGu))
    (range_thomJmTotal (lixBundle G hGc hGu) (rank_lixBundle G hGc hGu)
      (one_le_lixRank_dd dd) (lixLHplus hGc hGu))
    (lixTopCoeff dd)

end

end K1Injectivity.CharClass
