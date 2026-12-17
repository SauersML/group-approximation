/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologySphere
public import K1Injectivity.CharClass.LIXBaseInstances
public import K1Injectivity.CharClass.LemmaTwoStepCAbsEquiv
public import K1Injectivity.CharClass.ProjectiveSpaceSymmetry

/-! # The LIX base is path-connected, and its degree-zero cohomology is a line -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.STW59
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

set_option linter.unusedSectionVars false

variable {ℓ : ℕ}

/-- The circle is path-connected. -/
instance pathConnectedSpace_sphereOne : PathConnectedSpace ↥sphereOne :=
  sphere_pathConnectedSpace 1 le_rfl

instance pathConnectedSpace_unitVectorsThree :
    PathConnectedSpace ↥(unitVectors (Fin 3)) :=
  have : PathConnectedSpace (Sphere 5) := sphere_pathConnectedSpace 5 (by omega)
  Function.Surjective.pathConnectedSpace
    unitVectorsThreeHomeoSphere.symm.surjective
    unitVectorsThreeHomeoSphere.symm.continuous

/-- **The base is path-connected.**  `lixN` is a `def`, so instance search does not
unfold it. -/
instance pathConnectedSpace_lixN (dd : Fin ℓ → ℕ) : PathConnectedSpace ↥(lixN dd) :=
  inferInstanceAs (PathConnectedSpace (↥sphereOne × baseM dd))

/-- The base is nonempty. -/
instance nonempty_lixN (dd : Fin ℓ → ℕ) : Nonempty ↥(lixN dd) :=
  inferInstanceAs (Nonempty (↥sphereOne × baseM dd))

end

end K1Injectivity.CharClass
