/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXStepEPunctured

/-! # Step E, second piece: the two sphere factors of the LIX base -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open K1Injectivity.STW59
open CategoryTheory Limits
open K1Injectivity.Singular

set_option linter.unusedSectionVars false

/-! ## 1. The circle factor -/

/-- **The circle factor, with no transport.** -/
theorem puncturedAcyclic_sphereOne
    (hvanish : ∀ k, 1 < k → IsZero (cohomologyZMod2 (TopCat.of ↥sphereOne) k))
    (x : ↥sphereOne) : PuncturedAcyclic ↥sphereOne 1 x :=
  puncturedAcyclic_sphere' (n := 1) (by norm_num) x hvanish

/-! ## 2. The five-sphere factor -/

/-- **The five-sphere factor, modulo the model homeomorphism.** Given the homeomorphism between the two
models, the conclusion transports by `PuncturedAcyclic.congr'`. -/
theorem puncturedAcyclic_unitVectorsThree_of_homeo {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : ↥(unitVectors (Fin 3)) ≃ₜ ↥(Metric.sphere (0 : E) 1))
    (hvanish : ∀ k, 5 < k →
      IsZero (cohomologyZMod2 (TopCat.of ↥(Metric.sphere (0 : E) 1)) k))
    (y : ↥(unitVectors (Fin 3))) : PuncturedAcyclic ↥(unitVectors (Fin 3)) 5 y :=
  PuncturedAcyclic.congr' cohomologyToolkit e rfl
    (puncturedAcyclic_sphere' (n := 5) (by norm_num) (e y) hvanish)

/-! ## 3. The join -/

/-- **`hbase` from its two factors.** -/
theorem hbase_of_factors
    (kS : KunnethFactor ↥(unitVectors (Fin 3)) 5)
    (kSpunct : ∀ y : ↥(unitVectors (Fin 3)),
      KunnethFactor ↥({y}ᶜ : Set ↥(unitVectors (Fin 3))) 4)
    (h1 : ∀ x : ↥sphereOne, PuncturedAcyclic ↥sphereOne 1 x)
    (h5 : ∀ y : ↥(unitVectors (Fin 3)), PuncturedAcyclic ↥(unitVectors (Fin 3)) 5 y)
    (w : ↥sphereOne × ↥(unitVectors (Fin 3))) :
    PuncturedAcyclic (↥sphereOne × ↥(unitVectors (Fin 3))) 6 w := by
  have hprod := puncturedAcyclic_prod (x₀ := w.1) (y₀ := w.2) kS (kSpunct w.2)
    (h1 w.1) (h5 w.2)
  simpa using hprod

end K1Injectivity.CharClass
