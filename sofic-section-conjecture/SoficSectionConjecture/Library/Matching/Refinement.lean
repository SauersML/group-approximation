/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Matching.FiniteGraph

/-!
# Expander refinement
-/

@[expose] public noncomputable section

namespace GroupApproximation
namespace FiniteMultiGraph

variable {ι : Type*} [DecidableEq ι]

/-- Edge occurrences joining different parts. -/
def crossingEdges (X : FiniteMultiGraph) (part : X.vertex → ι) : Finset X.edge :=
  Finset.univ.filter fun e ↦ part (X.first e) ≠ part (X.second e)

@[simp] theorem mem_crossingEdges (X : FiniteMultiGraph) (part : X.vertex → ι)
    (e : X.edge) :
    e ∈ X.crossingEdges part ↔ part (X.first e) ≠ part (X.second e) := by
  simp [crossingEdges]

end FiniteMultiGraph
end GroupApproximation
