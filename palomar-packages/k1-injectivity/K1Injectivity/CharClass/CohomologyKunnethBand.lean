/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyKunnethHemi

/-! # The equatorial band of a product with a sphere -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits TopologicalSpace
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

namespace KnHemi

variable (Y : Type) [TopologicalSpace Y] (n : ℕ)

/-! ## 1. The product cover is the preimage cover -/

/-- The sphere projection restricted to the band. -/
def bandRestrict : TopCat.of ↥(bandSet Y n) ⟶ TopCat.of ↥(sphereBand n) :=
  interRestrict (knPrS Y (n + 1)) (upperOpens n) (lowerOpens n)

/-! ## 2. The band of the product is `Y × S^n` -/

/-- The intersection of the two hemispherical pieces is `Y × S^n`. -/
def bandHomotopyEquiv : ContinuousMap.HomotopyEquiv ↥(bandSet Y n) (Y × Sphere n) :=
  (prodSubtypeHomeo Y (sphereBand n)).toHomotopyEquiv.trans
    ((ContinuousMap.HomotopyEquiv.refl Y).prodCongr (sphereBandHomotopyEquiv n))

/-- The band equivalence commutes with the projection to `Y`. -/
theorem bandHE_comp_knPrY :
    cmap (bandHomotopyEquiv Y n).toFun ≫ knPrY Y n = prSub Y n (bandSet Y n) := by
  apply TopCat.Hom.ext
  ext p
  rfl

/-- The band equivalence commutes with the projection to the sphere. -/
theorem bandHE_comp_knPrS :
    cmap (bandHomotopyEquiv Y n).toFun ≫ knPrS Y n
      = bandRestrict Y n ≫ cmap (bandToSphere n) := by
  apply TopCat.Hom.ext
  ext p
  rfl

/-- Pulling back along the band equivalence is a linear isomorphism. -/
def bandPullEquiv (k : ℕ) :
    Hmod2 (TopCat.of (Y × Sphere n)) k ≃ₗ[ZMod 2] Hmod2 (TopCat.of ↥(bandSet Y n)) k :=
  pullEquivOfHomotopyEquiv (bandHomotopyEquiv Y n) k

/-- The band equivalence is injective on cohomology, which is how an identity on the
intersection is moved to `Y × S^n`. -/
theorem pull_bandHE_injective (k : ℕ) {x y : Hmod2 (TopCat.of (Y × Sphere n)) k}
    (h : pull (cmap (bandHomotopyEquiv Y n).toFun) k x
      = pull (cmap (bandHomotopyEquiv Y n).toFun) k y) : x = y :=
  (bandPullEquiv Y n k).injective h

/-! ## 3. The two projections through the band equivalence -/

theorem pull_bandHE_knPrY (k : ℕ) (c : Hmod2 (TopCat.of Y) k) :
    pull (cmap (bandHomotopyEquiv Y n).toFun) k (pull (knPrY Y n) k c)
      = pull (prSub Y n (bandSet Y n)) k c := by
  rw [← pull_comp, bandHE_comp_knPrY]

theorem pull_bandHE_knPrS (k : ℕ) (t : Hmod2 (TopCat.of (Sphere n)) k) :
    pull (cmap (bandHomotopyEquiv Y n).toFun) k (pull (knPrS Y n) k t)
      = pull (bandRestrict Y n) k (pull (cmap (bandToSphere n)) k t) := by
  rw [← pull_comp, ← pull_comp, bandHE_comp_knPrS]

end KnHemi

end

end K1Injectivity.CharClass
