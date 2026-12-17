/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXSectionManuscript

/-! # Compactness and nonemptiness of the LIX base -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open K1Injectivity.STW59

set_option linter.unusedSectionVars false

/-! ## 1. The circle -/

instance sphereOne.instCompactSpace : CompactSpace ↥sphereOne :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)

instance sphereOne.instNonempty : Nonempty ↥sphereOne := ⟨southPole⟩

/-! ## 2. The Hermitian five-sphere -/

instance unitVectorsThree.instCompactSpace : CompactSpace ↥(unitVectors (Fin 3)) :=
  isCompact_iff_compactSpace.mp (isCompact_unitVectors (Fin 3))

instance unitVectorsThree.instNonempty : Nonempty ↥(unitVectors (Fin 3)) := ⟨negEThree⟩

end K1Injectivity.CharClass
