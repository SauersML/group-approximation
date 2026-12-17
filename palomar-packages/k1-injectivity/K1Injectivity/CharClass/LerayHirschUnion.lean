/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LerayHirschFinite
public import K1Injectivity.CharClass.ProjectiveSpaceCover

/-! # Recognising a cover as a fold, and the chart cover of `ℂP^d` -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace LH

open CategoryTheory TopologicalSpace

noncomputable section

variable {X : TopCat.{0}}

theorem mem_foldr_sup (L : List (Opens X)) (A : Opens X) (x : X) :
    x ∈ L.foldr (· ⊔ ·) A ↔ (x ∈ A ∨ ∃ B ∈ L, x ∈ B) := by
  induction L with
  | nil => simp
  | cons C L' ih =>
    have hsup : x ∈ (C ⊔ L'.foldr (· ⊔ ·) A) ↔ (x ∈ C ∨ x ∈ L'.foldr (· ⊔ ·) A) := by
      constructor
      · intro hx
        have hx' : x ∈ ((C : Set X) ∪ ((L'.foldr (· ⊔ ·) A : Opens X) : Set X)) := by
          rw [← Opens.coe_sup]
          exact hx
        exact hx'
      · intro hx
        show x ∈ ((C ⊔ L'.foldr (· ⊔ ·) A : Opens X) : Set X)
        rw [Opens.coe_sup]
        exact hx
    show x ∈ (C ⊔ L'.foldr (· ⊔ ·) A) ↔ _
    rw [hsup, ih]
    constructor
    · rintro (h1 | h2 | ⟨B, hB, hxB⟩)
      · exact Or.inr ⟨C, by simp, h1⟩
      · exact Or.inl h2
      · exact Or.inr ⟨B, by simp [hB], hxB⟩
    · rintro (h1 | ⟨B, hB, hxB⟩)
      · exact Or.inr (Or.inl h1)
      · rcases List.mem_cons.mp hB with rfl | hB'
        · exact Or.inl hxB
        · exact Or.inr (Or.inr ⟨B, hB', hxB⟩)

/-- **A fold of `⊔` is everything** exactly when every point lies in one of the pieces. -/
theorem foldr_sup_eq_top (L : List (Opens X)) (A : Opens X)
    (h : ∀ x : X, x ∈ A ∨ ∃ B ∈ L, x ∈ B) : L.foldr (· ⊔ ·) A = ⊤ :=
  Opens.ext (Set.eq_univ_of_forall fun x => (mem_foldr_sup L A x).mpr (h x))

end

end LH

end CharClass
end K1Injectivity
