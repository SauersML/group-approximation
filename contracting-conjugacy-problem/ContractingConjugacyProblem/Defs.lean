/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Finite.Defs

/-!
# The definitions of the statement

The shared block repeats the definitions of the Challenge byte for byte. It stands in a file of its own because the whole
proof uses it.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `ContractingConjugacyProblem/Challenge.lean` and `ContractingConjugacyProblem/Defs.lean`)

set_option autoImplicit false

namespace ContractingConjugacyProblem

/-! ### Contracting groups -/

/-- The permutation `h` is the section of `g` at the word `v`: below `v` the permutation `g` acts like `h`. There is at
most one such `h`. -/
def IsSection {X : Type} (g : Equiv.Perm (List X)) (v : List X) (h : Equiv.Perm (List X)) : Prop :=
  ∀ w : List X, g (v ++ w) = g v ++ h w

/-- A self-similar group: its elements keep the length of words, and at every word they have a section, which lies in the
group again. So its elements are automorphisms of the rooted tree of all words. -/
def IsSelfSimilar {X : Type} (G : Subgroup (Equiv.Perm (List X))) : Prop :=
  ∀ g ∈ G, (∀ v : List X, (g v).length = v.length) ∧ ∀ v : List X, ∃ h ∈ G, IsSection g v h

/-- A contracting group: it is self-similar, and it has a finite subset `N` that contains, for every `g` in the group, the
sections of `g` at all words longer than some number `n`. That the alphabet `X` is finite is not part of this definition;
it stands in the theorems. -/
def IsContracting {X : Type} (G : Subgroup (Equiv.Perm (List X))) : Prop :=
  IsSelfSimilar G ∧ ∃ N : Set (Equiv.Perm (List X)), N.Finite ∧ N ⊆ (G : Set (Equiv.Perm (List X))) ∧
    ∀ g ∈ G, ∃ n : ℕ, ∀ v : List X, n < v.length → ∃ h ∈ N, IsSection g v h

/-! ### Words in the generators -/

/-- The value of a word in the permutations `s i` and their inverses. The pair `(i, true)` stands for `s i`, and the pair
`(i, false)` for the inverse of `s i`. -/
def wordValue {X : Type} {k : ℕ} (s : Fin k → Equiv.Perm (List X)) (w : List (Fin k × Bool)) : Equiv.Perm (List X) :=
  (w.map fun p => if p.2 = true then s p.1 else (s p.1)⁻¹).prod

/-- The values of the two words are conjugate in the group that the `s i` generate. The conjugator `h` has to be in this
group; an automorphism of the tree is not enough. -/
def ConjugateWords {X : Type} {k : ℕ} (s : Fin k → Equiv.Perm (List X))
    (w : List (Fin k × Bool) × List (Fin k × Bool)) : Prop :=
  ∃ h ∈ Subgroup.closure (Set.range s), h * wordValue s w.1 * h⁻¹ = wordValue s w.2

-- END SHARED BLOCK

end ContractingConjugacyProblem
