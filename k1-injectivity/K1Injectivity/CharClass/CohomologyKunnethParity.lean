/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyKunnethDecomp

/-! # Parity consequences of the Künneth decomposition with a sphere factor -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits TopologicalSpace
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

namespace KnHemi

/-- The hypothesis "no odd cohomology", in the form the consumers state it. -/
def NoOddCohomology (A : Type) [TopologicalSpace A] : Prop :=
  ∀ j : ℕ, Odd j → IsZero (Hmod2 (TopCat.of A) j)

theorem eq_zero_of_noOdd {A : Type} [TopologicalSpace A] (h : NoOddCohomology A)
    {j : ℕ} (hj : Odd j) (c : Hmod2 (TopCat.of A) j) : c = 0 := by
  have := ModuleCat.subsingleton_of_isZero (h j hj)
  exact Subsingleton.elim _ _

/-- **(L)** With no odd cohomology on the base and an odd-dimensional sphere, every
even-degree class of the product is pulled back from the base. -/
theorem even_pulled_back_of_odd_sphere (A : Type) [TopologicalSpace A] (n : ℕ)
    (hn : 1 ≤ n) (hA : NoOddCohomology A) (hnodd : Odd n) (m : ℕ) (hm : Even m)
    (z : Hmod2 (TopCat.of (A × Sphere n)) m) :
    ∃ a : Hmod2 (TopCat.of A) m, z = pull (knPrY A n) m a := by
  rcases Nat.lt_or_ge m n with hlt | hge
  · exact kunneth_low A n m hlt z
  · obtain ⟨m', hm'⟩ : ∃ m', n + m' = m := ⟨m - n, by omega⟩
    obtain ⟨a, b, hz⟩ := kunneth_decomposition A n hn m m' hm' z
    have hodd' : Odd m' := by
      rw [Nat.odd_iff]
      rw [Nat.odd_iff] at hnodd
      rw [Nat.even_iff] at hm
      omega
    refine ⟨a, ?_⟩
    rw [hz, eq_zero_of_noOdd hA hodd' b, pull_zero, cup_zero, cohCast_zero, add_zero]

end KnHemi

end

end K1Injectivity.CharClass
