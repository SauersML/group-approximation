/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ComputableFiniteQuotients.Answers

/-!
# Proof of the main theorem

The two parts of `main_result` are `problem_19` and `problem_6`.
-/

@[expose] public section

set_option autoImplicit false

namespace ComputableFiniteQuotients

/-- **Both questions.**  *Rauzy, Problem 19:* the group `F₂ × F₂` is finitely presented and
residually finite, and it has a finitely generated subgroup that does not have computable finite
quotients.  *Dong and Rauzy, Problem 6:* there is a finitely generated group of integer matrices of
size four and determinant one that does not have computable marked finite quotients.  In both parts
each of the three properties defined above fails, for every finite generating family. -/
theorem main_result :
    (Group.IsFinitelyPresented (FreeGroup (Fin 2) × FreeGroup (Fin 2)) ∧
      Group.ResiduallyFinite (FreeGroup (Fin 2) × FreeGroup (Fin 2)) ∧
        ∃ P : Subgroup (FreeGroup (Fin 2) × FreeGroup (Fin 2)), P.FG ∧
          ∀ (r : ℕ) (g : Fin r → P), Subgroup.closure (Set.range g) = ⊤ →
            ¬ ByPresentations g ∧ ¬ ByTables g ∧ ¬ ByMarkedTables g) ∧
      ∃ P : Subgroup (Matrix.SpecialLinearGroup (Fin 4) ℤ), P.FG ∧
        ∀ (r : ℕ) (g : Fin r → P), Subgroup.closure (Set.range g) = ⊤ →
          ¬ ByPresentations g ∧ ¬ ByTables g ∧ ¬ ByMarkedTables g :=
  ⟨problem_19, problem_6⟩

end ComputableFiniteQuotients
