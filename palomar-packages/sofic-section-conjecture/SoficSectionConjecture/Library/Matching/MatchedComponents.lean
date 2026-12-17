/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Criterion.Criterion

/-!
# Matched components
-/

@[expose] public noncomputable section

namespace GroupApproximation

open scoped BigOperators symmDiff

variable {Y : FiniteModel}

/-- Vertices whose `p`-arc crosses the partition. -/
def wordCrossing (P : BlockStructure Y) (p : Equiv.Perm Y) : Finset Y :=
  Finset.univ.filter fun y ↦ P.block (p y) ≠ P.block y

@[simp] theorem mem_wordCrossing (P : BlockStructure Y) (p : Equiv.Perm Y)
    (y : Y) : y ∈ wordCrossing P p ↔ P.block (p y) ≠ P.block y := by
  simp [wordCrossing]

/-! ### Densities -/

variable {model : ℕ → FiniteModel}

end GroupApproximation
