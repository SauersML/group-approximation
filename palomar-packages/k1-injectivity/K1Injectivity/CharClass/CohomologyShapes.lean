/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyContractible
public import K1Injectivity.CharClass.CohomologySphere
public import K1Injectivity.CharClass.ProjectiveSpaceCohomology

/-! # The cohomology of a point and of a sphere -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

/-- **A contractible space has the mod-2 cohomology of a point.** -/
theorem hasPointCohomology_of_contractible (Y : Type) [TopologicalSpace Y]
    [ContractibleSpace Y] : HasPointCohomology (TopCat.of Y) :=
  ⟨⟨cohZeroEquivOfContractible Y⟩, fun k hk a =>
    cohomology_eq_zero_of_contractible Y k (Nat.one_le_iff_ne_zero.mpr hk) a⟩

/-- **`S^n` has the mod-2 cohomology of `S^n`**: `F₂` in degrees `0` and `n`, zero
elsewhere. -/
theorem hasSphereCohomology_sphere (n : ℕ) (hn : 1 ≤ n) :
    HasSphereCohomology (TopCat.of (Sphere n)) n :=
  ⟨⟨sphereCohZeroEquiv n hn⟩, ⟨sphereTopEquiv n hn⟩, fun k hk hm a =>
    sphere_coh_eq_zero_of_ne n k hk hm a⟩

end

end K1Injectivity.CharClass
