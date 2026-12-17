/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Library.Matching.GeneratorWords
public import SoficSectionConjecture.Library.Matching.MatchedComponents
public import SoficSectionConjecture.Library.Sofic.SoficErrors

/-!
# Propagating block invariance along words
-/

@[expose] public noncomputable section

namespace GroupApproximation

variable {Y : FiniteModel}

/-- The preimage of a finset under a permutation. -/
def permutationPreimage (p : Equiv.Perm Y) (A : Finset Y) : Finset Y :=
  Finset.univ.filter fun x ↦ p x ∈ A

theorem permutationPreimage_card (p : Equiv.Perm Y) (A : Finset Y) :
    (permutationPreimage p A).card = A.card := by
  classical
  have heq : permutationPreimage p A = A.image p.symm := by
    ext x
    simp only [permutationPreimage, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · intro hx
      exact ⟨p x, hx, p.symm_apply_apply x⟩
    · rintro ⟨y, hy, hxy⟩
      have := congrArg p hxy
      have hpx : p x = y := by simpa using this.symm
      rw [hpx]
      exact hy
  rw [heq, Finset.card_image_of_injective _ p.symm.injective]

namespace SoficApproximation

variable {G : Type} [Group G] (S : SoficApproximation G)
variable (P : ∀ n, BlockStructure (S.model n))

end SoficApproximation
end GroupApproximation
