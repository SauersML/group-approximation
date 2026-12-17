/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Algebra of central covers
-/

@[expose] public section

namespace GroupApproximation

open Subgroup
open scoped commutatorElement

/-- A surjective group homomorphism with central kernel. -/
structure CentralExtension (E H : Type*) [Group E] [Group H] where
  projection : E →* H
  surjective : Function.Surjective projection
  ker_le_center : projection.ker ≤ Subgroup.center E

namespace CentralExtension

variable {E H : Type*} [Group E] [Group H]

/-- The full inverse image of a subgroup under a central extension. -/
def preimage (P : CentralExtension E H) (G : Subgroup H) : Subgroup E :=
  G.comap P.projection

end CentralExtension

section PerfectCentralizer

variable {L Γ E : Type*} [Group L] [Group Γ] [Group E]

end PerfectCentralizer

section PerfectCentralQuotient

variable {A B : Type*} [Group A] [Group B]

end PerfectCentralQuotient

namespace CentralExtension

variable {E H : Type} [Group E] [Group H]

/-! ## A good subcover inside an arbitrary central extension -/

end CentralExtension

end GroupApproximation
