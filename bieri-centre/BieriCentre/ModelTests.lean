/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import BieriCentre.FiniteGen
import BieriCentre.Solution

/-!
# Tests of the definition `IsFPInfinity`

The definition is tried on groups where the answer is known, so that a definition
that is accidentally always true or always false is caught. Nothing here is part
of the compared statement.
-/

set_option autoImplicit false

namespace BieriCentre

/-- The definition holds for the trivial group. -/
example : IsFPInfinity Unit :=
  isFPInfinity_of_forall fun n => GroupFP.of_subsingleton n

/-- Every group of type (FP)_∞ is finitely generated, as it should be. -/
example (G : Type) [Group G] (h : IsFPInfinity G) : Group.FG G :=
  h.fg

/-- The definition fails for the additive group `ℤ[1/2]`, which is not finitely
generated. -/
example : ¬ IsFPInfinity (Multiplicative (Localization.Away ((2 : ℕ) : ℤ))) := by
  intro h
  obtain ⟨_, _, π, hπ, _⟩ := away_props Nat.prime_two
  exact not_fg Nat.prime_two hπ h.fg

end BieriCentre
