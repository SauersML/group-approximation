/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyProductCover
public import K1Injectivity.Singular.AlexanderWhitneyChainMapMore
public import K1Injectivity.Singular.AlexanderWhitneyFaceMapsMore
public import K1Injectivity.Singular.CupProductMore
public import K1Injectivity.Singular.SmallChainsMore
public import K1Injectivity.Singular.Spheres

/-! # Künneth with a sphere factor, in vanishing form -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits TopologicalSpace
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

/-- The intersection of the two hemispherical opens of `S^{n+1}` is the equatorial
band. -/
theorem upperOpens_inter_lowerOpens (n : ℕ) :
    ((upperOpens n : Opens (sphereSpace n)) : Set (Sphere (n + 1)))
        ∩ ((lowerOpens n : Opens (sphereSpace n)) : Set (Sphere (n + 1)))
      = sphereBand n := rfl

/-- `H^m(A × band) = 0` as soon as `H^m(A × S^n) = 0`. -/
theorem isZero_prod_band (A : Type) [TopologicalSpace A] (n m : ℕ)
    (hband : IsZero (Hmod2 (TopCat.of (A × Sphere n)) m)) :
    IsZero (Hmod2 (TopCat.of ↥(Prod.snd ⁻¹' (sphereBand n) : Set (A × Sphere (n + 1)))) m) :=
  isZero_of_linearEquiv (pullEquivOfHomeomorph (prodSubtypeHomeo A (sphereBand n)) m)
    (isZero_of_linearEquiv
      (pullEquivOfHomotopyEquiv
        ((ContinuousMap.HomotopyEquiv.refl A).prodCongr (sphereBandHomotopyEquiv n)) m)
      hband)

set_option maxHeartbeats 1000000 in
/-- **The Künneth vanishing step.**  If the cohomology of `A × S^n` vanishes in
degree `m` and that of `A` vanishes in degree `m+1`, then the cohomology of
`A × S^{n+1}` vanishes in degree `m+1`. -/
theorem isZero_prod_sphere_succ (A : Type) [TopologicalSpace A] (n m : ℕ)
    (hband : IsZero (Hmod2 (TopCat.of (A × Sphere n)) m))
    (hA : IsZero (Hmod2 (TopCat.of A) (m + 1))) :
    IsZero (Hmod2 (TopCat.of (A × Sphere (n + 1))) (m + 1)) := by
  refine isZero_mvAmbient (prodOpen A (upperOpens n)) (prodOpen A (lowerOpens n))
    (prodOpen_sup A (upperOpens_sup_lowerOpens n)) m ?_
    (isZero_prodOpen_of_contractible A (upperOpens n) (m + 1) hA)
    (isZero_prodOpen_of_contractible A (lowerOpens n) (m + 1) hA)
  rw [prodOpen_coe_inter, upperOpens_inter_lowerOpens]
  exact isZero_prod_band A n m hband

end

end K1Injectivity.CharClass
