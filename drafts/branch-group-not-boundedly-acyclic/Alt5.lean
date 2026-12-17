import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-!
# The alternating group on five points

It is perfect, by a theorem of Mathlib.
-/

set_option autoImplicit false

namespace BranchGroup

/-- The even permutations of five points. -/
abbrev Alt5 : Type := alternatingGroup (Fin 5)

theorem commutator_alt5 : commutator Alt5 = ⊤ :=
  commutator_alternatingGroup_eq_top (by rw [Nat.card_eq_fintype_card, Fintype.card_fin])

end BranchGroup
