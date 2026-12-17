/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyContractible
public import K1Injectivity.CharClass.CohomologyShapes
public import K1Injectivity.CharClass.CohomologySphere
public import K1Injectivity.CharClass.ProjectiveSpaceCohomology
public import K1Injectivity.CharClass.ProjectiveSpaceCover
public import K1Injectivity.CharClass.ProjectiveSpaceSymmetry

/-! # The three cohomology inputs to the `ℂP^n` induction -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open CategoryTheory TopologicalSpace
open K1Injectivity.STW59
open K1Injectivity.Singular (Sphere)

noncomputable section

/-! ## 1. The three pieces as spaces -/

/-- The affine chart of `ℂP^{d+1}`, as a `TopCat.{0}` object. -/
abbrev chartSpace (d : ℕ) : TopCat.{0} := TopCat.of ↥(chartOpen d)

/-- The complement of the base point of `ℂP^{d+1}`, as a `TopCat.{0}` object. -/
abbrev punctSpace (d : ℕ) : TopCat.{0} := TopCat.of ↥(punctOpen d)

/-- The intersection of the two, as a `TopCat.{0}` object. -/
abbrev interSpace (d : ℕ) : TopCat.{0} := TopCat.of ↥(chartOpen d ⊓ punctOpen d)

/-! ## 2. The chart has the cohomology of a point -/

theorem hasPointCohomology_chartSpace (d : ℕ) : HasPointCohomology (chartSpace d) :=
  have : ContractibleSpace ↥(chartOpen d) := contractibleSpace_chartOpen d
  hasPointCohomology_of_contractible ↥(chartOpen d)

/-! ## 3. The intersection has the cohomology of an odd sphere -/

theorem hasSphereCohomology_interSpace (d : ℕ) :
    HasSphereCohomology (interSpace d) (2 * d + 1) := by
  refine HasSphereCohomology.of_linearEquiv
    (fun k => (pullEquivOfHomotopyEquiv (interSphereHomotopyEquiv d) k).symm) ?_
  exact hasSphereCohomology_sphere (2 * d + 1) (by omega)

/-! ## 4. The punctured space has the cohomology of the hyperplane -/

theorem hasCPCohomology_punctSpace (d : ℕ) (h : HasCPCohomology (CPtop d) d) :
    HasCPCohomology (punctSpace d) d :=
  HasCPCohomology.of_linearEquiv
    (fun k => (pullEquivOfHomotopyEquiv (punctOpenHomotopyEquiv d) k).symm) h

/-! ## 5. The base case -/

/-- A space with the cohomology of a point has the cohomology of `ℂP^0`. -/
theorem HasCPCohomology.of_point {X : TopCat.{0}} (h : HasPointCohomology X) :
    HasCPCohomology X 0 := by
  refine ⟨fun n hn => ?_, fun k hk a => ?_⟩
  · have hn0 : n = 0 := Nat.le_zero.mp hn
    subst hn0
    simpa using h.1
  · exact h.2 k (fun hk0 => hk 0 (le_refl 0) (by omega)) a

/-- **`ℂP^0` is a point.** -/
theorem hasCPCohomology_zero : HasCPCohomology (CPtop 0) 0 :=
  HasCPCohomology.of_point (hasPointCohomology_of_contractible ↥(CPtop 0))

end

end CharClass
end K1Injectivity
