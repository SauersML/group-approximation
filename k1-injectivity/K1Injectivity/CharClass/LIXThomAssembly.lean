/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXThomLH

/-! # The degreewise Thom data from the pair sequence -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular
open K1Injectivity.CharClass.LH

namespace K1Injectivity.CharClass

noncomputable section

variable {X P : TopCat.{0}}

/-! ## The injectivity, from a surjectivity one degree down -/

/-- **`relToAbs` is injective once the restriction is surjective one degree down.**

Exactness gives `ker relToAbs = range relDelta`, and the composite
`absToSub ≫ relDelta` vanishes, so a surjective `absToSub` forces `relDelta` to be
zero and the kernel with it. -/
theorem relToAbs_injective_of_absToSub_surjective (R : Type) [CommRing R]
    (X : TopCat.{0}) (A : Set X) (n : ℕ)
    (hsurj : Function.Surjective (absToSub R A n).hom) :
    Function.Injective (relToAbs R X A (n + 1)).hom := by
  intro a b hab
  have hzero : (relToAbs R X A (n + 1)).hom (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  obtain ⟨w, hw⟩ := relLES_exact_rel R X A n (a - b) hzero
  obtain ⟨c, rfl⟩ := hsurj w
  have hcomp := absToSub_comp_relDelta R X A n
  have hgo : (relDelta R X A n).hom ((absToSub R A n).hom c) = 0 := by
    have := congrArg (fun f : (cochainCx R X).homology n ⟶ _ => f.hom c) hcomp
    simpa using this
  rw [hgo] at hw
  exact sub_eq_zero.mp hw.symm

/-- The map out of the relative group in Leray–Hirsch coordinates: restrict to
the absolute group, then read coefficients. -/
def thomJm {π : P ⟶ X} {ξ : Hmod2 P 2} {r : ℕ}
    (L : LerayHirschGraded π ξ (r + 1)) (Z : Set P) :
    ↥(relCohomology (ZMod 2) P Z (2 * r))
      →ₗ[ZMod 2] ((i : Fin (r + 1)) → lhCoeffTop X r i) :=
  (lhTopEquiv L).symm.toLinearMap.comp (relToAbs (ZMod 2) P Z (2 * r)).hom

@[simp] theorem thomJm_apply {π : P ⟶ X} {ξ : Hmod2 P 2} {r : ℕ}
    (L : LerayHirschGraded π ξ (r + 1)) (Z : Set P)
    (z : ↥(relCohomology (ZMod 2) P Z (2 * r))) :
    thomJm L Z z = (lhTopEquiv L).symm ((relToAbs (ZMod 2) P Z (2 * r)).hom z) := rfl

end

end K1Injectivity.CharClass
