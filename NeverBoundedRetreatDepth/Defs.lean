/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The definitions

The shared block repeats the definitions of `NeverBoundedRetreatDepth/Challenge.lean` byte for byte:
the registry compares the two files constant by constant, and the Challenge may import nothing but
Mathlib. See the Challenge for the printed question and for the sources of the definitions.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `NeverBoundedRetreatDepth/Challenge.lean` and `NeverBoundedRetreatDepth/Defs.lean`)

set_option autoImplicit false

namespace NeverBoundedRetreatDepth

open SimpleGraph

variable {G : Type*} [Group G]

/-- The word length `|g|`: the distance from `1` to `g` in the Cayley graph. -/
noncomputable def wordLength (S : Set G) (g : G) : ℕ := (mulCayley S).dist 1 g

/-- The ball `B(n)`. It is empty if `n` is negative. -/
def ball (S : Set G) (n : ℤ) : Set G := {g | (wordLength S g : ℤ) ≤ n}

/-- `g` belongs to an infinite component of the part `A` of the Cayley graph. -/
def InInfiniteComponent (S A : Set G) (g : G) : Prop :=
  ∃ h : g ∈ A, (((mulCayley S).induce A).connectedComponentMk ⟨g, h⟩).supp.Infinite

/-- The retreat depth `rd(g)`: the least `d ≥ 0` such that `g` belongs to an infinite component of
the complement of `B(|g| - d - 1)`. -/
noncomputable def retreatDepth (S : Set G) (g : G) : ℕ :=
  sInf {d : ℕ | InInfiniteComponent S (ball S ((wordLength S g : ℤ) - d - 1))ᶜ g}

/-- The retreat depth is bounded on the whole group, for the generating set `S`. -/
def HasBoundedRetreatDepth (S : Set G) : Prop := ∃ K : ℕ, ∀ g : G, retreatDepth S g ≤ K

/-- The second half of Question 9.2: is there an infinite finitely generated group that has bounded
retreat depth for no finite generating set? -/
def SomeGroupNeverHasBoundedRetreatDepth : Prop :=
  ∃ (G : Type) (_ : Group G), Infinite G ∧ Group.FG G ∧
    ∀ S : Finset G, Subgroup.closure (S : Set G) = ⊤ → ¬ HasBoundedRetreatDepth (S : Set G)

-- END SHARED BLOCK

end NeverBoundedRetreatDepth
