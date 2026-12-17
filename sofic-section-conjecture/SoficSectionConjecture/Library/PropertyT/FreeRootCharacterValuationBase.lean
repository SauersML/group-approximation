/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Kazhdan.KazhdanFixedSpace
public import SoficSectionConjecture.Library.Leavitt.ElementaryRoots
public import SoficSectionConjecture.Library.PropertyT.FreeAlgebraDegree

/-!
# Valuations of finite-stage free-root characters

After M. Kassabov, *Universal lattices and unbounded rank expanders*.
-/

@[expose] public section

namespace GroupApproximation

namespace FreeRootCharacterValuation

open FreeAlgebraDegree

noncomputable section

variable (X : Type*) [Fintype X]

/-- Kassabov's four nonzero valuation regions, together with the all-trivial
character pair.  Keeping `zero` separate is essential: the paper partitions
the complement of `(0,0)`, and the invariant Fourier component must never be
charged to region `B`. -/
inductive ValuationRegion
  | zero | A | B | C | D
  deriving DecidableEq, Fintype

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end

end FreeRootCharacterValuation

end GroupApproximation
