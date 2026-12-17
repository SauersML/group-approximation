/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyKunnethStep
public import K1Injectivity.CharClass.CohomologySphereZero
public import K1Injectivity.CharClass.MayerVietorisZero

/-! # Ingredients for Künneth surjectivity -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits TopologicalSpace
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

/-- A point of every sphere: the two-point sphere has its positive point, and every
higher sphere has its north pole. -/
def spherePoint : (n : ℕ) → Sphere n
  | 0 => ((Classical.choice nonempty_sphereZeroPos) : ↥(sphereZeroPos : Set (Sphere 0))).1
  | (k + 1) => northPole k

namespace KnHemi

variable (Y : Type) [TopologicalSpace Y] (n : ℕ)

/-! ## 1. Restriction of a pullback from `Y` -/

theorem mvResU_pull_knPrY (k : ℕ) (a : Hmod2 (TopCat.of Y) k) :
    (mvResU (hemiU Y n) (hemiV Y n) (hemi_sup Y n) k).hom
        (pull (knPrY Y (n + 1)) k a)
      = pull (prSub Y n (hemiUSet Y n)) k a := by
  rw [mvResU_eq_pull, cohPullback_apply_eq, ← pull_comp, sInclusion_comp_prSub]

theorem mvResV_pull_knPrY (k : ℕ) (a : Hmod2 (TopCat.of Y) k) :
    (mvResV (hemiU Y n) (hemiV Y n) (hemi_sup Y n) k).hom
        (pull (knPrY Y (n + 1)) k a)
      = pull (prSub Y n (hemiVSet Y n)) k a := by
  rw [mvResV_eq_pull, cohPullback_apply_eq, ← pull_comp, sInclusion_comp_prSub]

/-! ## 2. The two restrictions to the band agree -/

theorem mvResWU_mvResU (k : ℕ) (z : Hmod2 (prodTop Y n) k) :
    (mvResWU (hemiU Y n) (hemiV Y n) (hemi_sup Y n) k).hom
        ((mvResU (hemiU Y n) (hemiV Y n) (hemi_sup Y n) k).hom z)
      = pull (sInclusion (bandSet Y n)) k z := by
  rw [mvResWU_eq_pull, mvResU_eq_pull, cohPullback_apply_eq, cohPullback_apply_eq,
    ← pull_comp, subInclusion_comp_sInclusion]

theorem mvResWV_mvResV (k : ℕ) (z : Hmod2 (prodTop Y n) k) :
    (mvResWV (hemiU Y n) (hemiV Y n) (hemi_sup Y n) k).hom
        ((mvResV (hemiU Y n) (hemiV Y n) (hemi_sup Y n) k).hom z)
      = pull (sInclusion (bandSet Y n)) k z := by
  rw [mvResWV_eq_pull, mvResV_eq_pull, cohPullback_apply_eq, cohPullback_apply_eq,
    ← pull_comp, subInclusion_comp_sInclusion]

/-! ## 3. The projection of the band is injective on cohomology -/

theorem pull_prSub_band_injective (k : ℕ) :
    Function.Injective (pull (prSub Y n (bandSet Y n)) k) := by
  intro c₁ c₂ hc
  refine pull_knPrY_injective Y n (spherePoint n) k ?_
  refine pull_bandHE_injective Y n k ?_
  rw [pull_bandHE_knPrY, pull_bandHE_knPrY]
  exact hc

/-! ## 4. The connecting map kills a pullback from `Y` -/

theorem mvDelta_pull_prSub_band (k : ℕ) (c : Hmod2 (TopCat.of Y) k) :
    (mvDelta (hemiU Y n) (hemiV Y n) (hemi_sup Y n) k).hom
      (pull (prSub Y n (bandSet Y n)) k c) = 0 := by
  refine (mvExactW (hemiU Y n) (hemiV Y n) (hemi_sup Y n) k _).2 ?_
  refine ⟨pull (prSub Y n (hemiUSet Y n)) k c, 0, ?_⟩
  rw [mvResWU_pull_prSub, map_zero, add_zero]

end KnHemi

end

end K1Injectivity.CharClass
