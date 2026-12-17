/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXStepESphereModel
public import K1Injectivity.CharClass.LemmaTwoStepC
public import K1Injectivity.CharClass.ThomProjectivePunctured

/-! # Step E, with the projective factor discharged -/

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

/-! ## 1. The projective factor, discharged -/

/-- The same at the section's single zero, in the degree `LemmaTwoStepC` works in. -/
theorem puncturedAcyclic_lixZero'
    (hbase : ∀ w : ↥sphereOne × ↥(unitVectors (Fin 3)),
      PuncturedAcyclic (↥sphereOne × ↥(unitVectors (Fin 3))) 6 w)
    (hdd : ∀ j, 0 < dd j) :
    PuncturedAcyclic (↥sphereOne × baseM dd) (2 * lixRank dd) (lixZero dd) :=
  puncturedAcyclic_lixZero puncturedAcyclic_CP (fun d _ => kunnethFactor_CP d)
    kunnethFactor_CP_punctured hbase hdd

end K1Injectivity.CharClass
