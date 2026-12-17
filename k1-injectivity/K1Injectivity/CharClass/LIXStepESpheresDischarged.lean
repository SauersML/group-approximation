/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyShapes
public import K1Injectivity.CharClass.LIXStepEDischarged
public import K1Injectivity.CharClass.ThomKunnethSphere

/-! # Step E, with the sphere factors discharged too -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open scoped Matrix
open CategoryTheory Limits
open K1Injectivity.STW59
open K1Injectivity.Singular

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ}

/-! ## 1. The two vanishings -/

/-- Cohomology of the circle vanishes above degree one. -/
theorem isZero_cohomology_sphereOne (k : ℕ) (hk : 1 < k) :
    IsZero (cohomologyZMod2 (TopCat.of ↥sphereOne) k) := by
  have h := (hasSphereCohomology_sphere 1 le_rfl).2.2 k (by omega) (by omega)
  have : Subsingleton (Hmod2 (TopCat.of (Sphere 1)) k) := ⟨fun a c => by rw [h a, h c]⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- Cohomology of the five-sphere vanishes above degree five. -/
theorem isZero_cohomology_sphereFive (k : ℕ) (hk : 5 < k) :
    IsZero (cohomologyZMod2
      (TopCat.of ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1)) k) := by
  have h := (hasSphereCohomology_sphere 5 (by omega)).2.2 k (by omega) (by omega)
  have : Subsingleton (Hmod2 (TopCat.of (Sphere 5)) k) := ⟨fun a c => by rw [h a, h c]⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- The Hermitian five-sphere is a Künneth factor of dimension five, through the model
homeomorphism. -/
theorem kunnethFactor_unitVectorsThree : KunnethFactor ↥(unitVectors (Fin 3)) 5 :=
  KunnethFactor.congrHomotopy unitVectorsThreeHomeo.toHomotopyEquiv (kunnethFactor_sphere 5)

/-- Its punctured companion, at any degree: the puncture is contractible, so no Künneth
theorem is involved and the degree is free. -/
theorem kunnethFactor_unitVectorsThree_compl (y : ↥(unitVectors (Fin 3))) (q : ℕ) :
    KunnethFactor ↥({y}ᶜ : Set ↥(unitVectors (Fin 3))) q :=
  KunnethFactor.congrHomotopy (homeomorphCompl unitVectorsThreeHomeo y).toHomotopyEquiv
    (kunnethFactor_sphere_compl (unitVectorsThreeHomeo y) q)

/-! ## 3. The base case, unconditional -/

/-- **The base case of the punctured-product recursion, with nothing assumed.** -/
theorem hbase_lix (w : ↥sphereOne × ↥(unitVectors (Fin 3))) :
    PuncturedAcyclic (↥sphereOne × ↥(unitVectors (Fin 3))) 6 w :=
  hbase_of_vanishing kunnethFactor_unitVectorsThree
    (fun y => kunnethFactor_unitVectorsThree_compl y 4)
    isZero_cohomology_sphereOne isZero_cohomology_sphereFive w

end K1Injectivity.CharClass
