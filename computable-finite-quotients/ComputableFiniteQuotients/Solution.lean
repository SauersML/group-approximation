/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ComputableFiniteQuotients.Answers

/-!
# Proof of the statement in `ComputableFiniteQuotients/Challenge.lean`

The definitions are in `Defs.lean`, where the shared block repeats those of the Challenge byte for byte.
-/

@[expose] public section

set_option autoImplicit false

namespace ComputableFiniteQuotients

/-- **Both questions.**  *Rauzy, Problem 19:* the group `F₂ × F₂` is finitely presented and
residually finite, and it has a finitely generated subgroup that does not have computable finite
quotients.  *Dong and Rauzy, Problem 6:* there is a finitely generated group of invertible rational
matrices of size four that does not have computable marked finite quotients, in each of the three
forms defined above. -/
theorem main_result :
    (Group.IsFinitelyPresented (FreeGroup (Fin 2) × FreeGroup (Fin 2)) ∧
      Group.ResiduallyFinite (FreeGroup (Fin 2) × FreeGroup (Fin 2)) ∧
        ∃ P : Subgroup (FreeGroup (Fin 2) × FreeGroup (Fin 2)), P.FG ∧
          ∀ (r : ℕ) (g : Fin r → P), Subgroup.closure (Set.range g) = ⊤ →
            ¬ ByPresentations g) ∧
      ∃ P : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℚ), P.FG ∧
        ∀ (r : ℕ) (g : Fin r → P), Subgroup.closure (Set.range g) = ⊤ →
          ¬ ByPresentations g ∧ ¬ ByTables g ∧ ¬ ByMarkedTables g :=
  ⟨problem_19, problem_6⟩

end ComputableFiniteQuotients
