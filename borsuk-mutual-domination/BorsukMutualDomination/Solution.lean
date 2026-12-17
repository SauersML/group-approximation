/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BorsukMutualDomination.Defs
import BorsukMutualDomination.Pair
import Mathlib.Data.Nat.Bits

/-!
# The theorems of `BorsukMutualDomination/Challenge.lean`, proved

`Pair` constructs the two polyhedra (`exists_pair`) and shows that a finite polyhedron is a compact
ANR (`FinitePolyhedron.isCompactANR`). The answers to the two questions follow from this here.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination

/-- **Two polyhedra.** There are two finite connected polyhedra that homotopy dominate each other
and do not have the same homotopy type. -/
theorem exists_polyhedra_pair :
    ∃ P Q : FinitePolyhedron, ConnectedSpace P.Space ∧ ConnectedSpace Q.Space ∧
      Dominates P.Space Q.Space ∧ Dominates Q.Space P.Space ∧
        IsEmpty (ContinuousMap.HomotopyEquiv P.Space Q.Space) := by
  exact exists_pair

/-- **The answer to Borsuk's question is no.** -/
theorem borsukQuestion_no : ¬ BorsukQuestion := by
  intro h
  obtain ⟨P, Q, -, -, hPQ, hQP, hne⟩ := exists_pair
  obtain ⟨e⟩ := h P.Space Q.Space P.isCompactANR Q.isCompactANR hPQ hQP
  exact hne.false e

/-- **The answer to Moron's question is yes.** There are a finite polyhedron `P` and a sequence of
finite polyhedra `Q 0, Q 1, Q 2, …`, all connected, such that `P` homotopy dominates every `Q i`, and
`Q i` homotopy dominates `Q (i + 1)`, but the two have different homotopy types, for every `i`. -/
theorem exists_moron_sequence :
    ∃ (P : FinitePolyhedron) (Q : ℕ → FinitePolyhedron), ConnectedSpace P.Space ∧
      (∀ i, ConnectedSpace (Q i).Space) ∧ (∀ i, Dominates P.Space (Q i).Space) ∧
        ∀ i, Dominates (Q i).Space (Q (i + 1)).Space ∧
          IsEmpty (ContinuousMap.HomotopyEquiv (Q i).Space (Q (i + 1)).Space) := by
  obtain ⟨P, Q, hP, hQ, hPQ, hQP, hne⟩ := exists_pair
  -- `F true = P` and `F false = Q`, and the sequence is `Q, P, Q, P, …`
  let F : Bool → FinitePolyhedron := fun b ↦ cond b P Q
  have hcon : ∀ b, ConnectedSpace (F b).Space := by
    rintro (_ | _)
    exacts [hQ, hP]
  have hdom : ∀ b, Dominates P.Space (F b).Space := by
    rintro (_ | _)
    exacts [hPQ, ⟨ContinuousMap.id _, ContinuousMap.id _, ContinuousMap.Homotopic.refl _⟩]
  have hstep : ∀ b, Dominates (F b).Space (F (!b)).Space ∧
      IsEmpty (ContinuousMap.HomotopyEquiv (F b).Space (F (!b)).Space) := by
    rintro (_ | _)
    exacts [⟨hQP, ⟨fun e ↦ hne.false e.symm⟩⟩, ⟨hPQ, hne⟩]
  refine ⟨P, fun i ↦ F i.bodd, hP, fun i ↦ hcon _, fun i ↦ hdom _, fun i ↦ ?_⟩
  have h := hstep i.bodd
  rw [← Nat.bodd_succ] at h
  exact h

end BorsukMutualDomination
