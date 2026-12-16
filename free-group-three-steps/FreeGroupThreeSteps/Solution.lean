/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FreeGroupThreeSteps.Main

/-!
# Question 2.2.45 of Deroin, Navas and Rivas: the compared theorems

The two theorems have the statements of `Challenge.lean`, word for word. The definitions stand in
the shared block of `Statement.lean`, which is the same as in the Challenge. The proofs are
`answer` and `strongAnswer` in `Main.lean`.
-/

@[expose] public section

namespace DeroinNavasRivas

/-- **Question 2.2.45 of Deroin, Navas and Rivas, answered yes**, for the free group of every finite
rank `n ≥ 2`. -/
theorem question_2_2_45 :
    ∀ n : ℕ, 2 ≤ n → Question n :=
  answer

/-- **The stronger form.** Three factors are enough: for every `n ≥ 2` there is a finitely generated
subsemigroup `P` of `F_n` with `F_n = P P⁻¹ P` that contains `1` and contains no other element
together with its inverse. -/
theorem three_factors :
    ∀ n : ℕ, 2 ≤ n → ∃ P : Subsemigroup (FreeGroup (Fin n)),
      (∃ S : Finset (FreeGroup (Fin n)), Subsemigroup.closure (S : Set (FreeGroup (Fin n))) = P) ∧
      (1 : FreeGroup (Fin n)) ∈ P ∧ (∀ g, g ∈ P → g⁻¹ ∈ P → g = 1) ∧
      ∀ g : FreeGroup (Fin n), ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P, g = p * q⁻¹ * r :=
  strongAnswer

end DeroinNavasRivas
