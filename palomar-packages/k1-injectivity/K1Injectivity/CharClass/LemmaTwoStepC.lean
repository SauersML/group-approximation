/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.EulerLocalAssembly
public import K1Injectivity.CharClass.LIXStepEBase
public import K1Injectivity.CharClass.LemmaTwoTopClass

/-! # Step C: the odd side -/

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

/-! ## 1. The zero, and the punctured acyclicity there -/

def lixZero (dd : Fin ℓ → ℕ) : ↥sphereOne × baseM dd := (southPole, lixZeroPoint dd)

/-- **`hacyclic`, discharged.**  `puncturedAcyclic_lixBase` at the zero, converted from the
added degree form to the rank form. -/
theorem puncturedAcyclic_lixZero
    (hCPacyclic : ∀ d : ℕ, 0 < d → ∀ w : CP d, PuncturedAcyclic (CP d) (2 * d) w)
    (kCP : ∀ d : ℕ, 0 < d → KunnethFactor (CP d) (2 * d))
    (kCPpunct : ∀ d : ℕ, 0 < d → ∀ w : CP d,
      KunnethFactor ↥({w}ᶜ : Set (CP d)) (2 * d - 1))
    (hbase : ∀ w : ↥sphereOne × ↥(unitVectors (Fin 3)),
      PuncturedAcyclic (↥sphereOne × ↥(unitVectors (Fin 3))) 6 w)
    (hdd : ∀ j, 0 < dd j) :
    PuncturedAcyclic (↥sphereOne × baseM dd) (2 * lixRank dd) (lixZero dd) := by
  have h := puncturedAcyclic_lixBase_lixTopDegree hCPacyclic kCP kCPpunct hbase dd hdd
    (lixZero dd)
  rwa [lixTopDegree_eq_two_mul_lixRank] at h

end K1Injectivity.CharClass
