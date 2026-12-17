/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Matching.BlockEnumeration

/-!
# Distinct blocks as a finite type
-/

@[expose] public noncomputable section

namespace GroupApproximation

variable {Y : FiniteModel}

/-- The finite type of distinct blocks of a block structure. -/
abbrev BlockIndex (P : BlockStructure Y) := {C // C ∈ P.blocksFinset}

namespace BlockIndex

variable (P : BlockStructure Y)

/-- The block indexed by `C`. -/
def block (C : BlockIndex P) : Finset Y := C.1

end BlockIndex
end GroupApproximation
