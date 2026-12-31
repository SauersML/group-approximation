/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MonodShalomNotAcylindrical.Defs
import MonodShalomNotAcylindrical.Main

/-!
# The answer to Belegradek's Question 8.2

The two theorems of `Challenge.lean`, with the same definitions (`Defs.lean`) and the same
statements. Start with `C * ⟨t⟩`, where `C` has order three, and embed it by `exists_tower` into a
countable group `G` in which every element has finite order or is conjugate to its square. By
`not_isAcylindricallyHyperbolic` the group `G` is not acylindrically hyperbolic, and by
`inCreg_of_extends` it lies in the class of Monod and Shalom.
-/

@[expose] public section

namespace MonodShalomNotAcylindrical

/-- **Belegradek's Question 8.2 has a negative answer.** There is a countable group `G` with
`H²_b(G; ℓ²(G)) ≠ 0`, for real and for complex coefficients (countability is part of `InCreg`),
in which every element has finite order or is conjugate to its square, and which is not
acylindrically hyperbolic. The group built here is not claimed to be finitely generated. -/
theorem exists_inCreg_not_acylindricallyHyperbolic :
    ∃ (G : Type) (_ : Group G), InCreg ℝ G ∧ InCreg ℂ G ∧
      (∀ g : G, (∃ m : ℕ, 0 < m ∧ g ^ m = 1) ∨ ∃ t : G, t * g * t⁻¹ = g ^ 2) ∧
      ¬ IsAcylindricallyHyperbolic G := by
  haveI : Countable Start := countable_hnn _
  obtain ⟨G, _, _, j, hj, hG⟩ := exists_tower Start
  exact ⟨G, inferInstance, inCreg_of_extends ℝ hj, inCreg_of_extends ℂ hj, hG,
    not_isAcylindricallyHyperbolic hG⟩

/-- A group in which every element has finite order or is conjugate to its square is not
acylindrically hyperbolic. -/
theorem not_isAcylindricallyHyperbolic_of_finite_order_or_conj_sq
    {G : Type*} [Group G]
    (hG : ∀ g : G, (∃ m : ℕ, 0 < m ∧ g ^ m = 1) ∨ ∃ t : G, t * g * t⁻¹ = g ^ 2) :
    ¬ IsAcylindricallyHyperbolic G :=
  not_isAcylindricallyHyperbolic hG

end MonodShalomNotAcylindrical
