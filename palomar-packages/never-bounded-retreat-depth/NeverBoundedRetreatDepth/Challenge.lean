/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Is there a group that never has bounded retreat depth?

J. Brieussel, A. Gournay, *Connectedness of spheres in Cayley graphs*, arXiv:1606.02506v1 (2016),
Section 9, Question 9.2, verbatim:

> Is there a group which never has connected spheres? never has bounded retreat depth?

Only the **second half** is treated here. The theorem below answers it: yes, there is such a group.
"Never" means "for no generating set". The sentence before the question reads: "It seems natural to
ask whether one can always choose a generating set with bounded retreat depth and connected
spheres."

## Vocabulary

From Mathlib: `SimpleGraph.mulCayley S` is the Cayley graph of a group for a set `S`. Two different
elements `u`, `v` are joined if `u⁻¹ * v ∈ S` or `v⁻¹ * u ∈ S`, so `S` need not be symmetric.
`SimpleGraph.dist` is the distance in a graph, `Group.FG` says that a group is finitely generated.

From Section 2.1 of the paper, verbatim:

> `B(n) = {g ∈ G | d(g,e) ≤ n}`, the ball of radius `n`.
> The *retreat depth* of an element `g`, denoted `rd(g)`, is the least `d ≥ 0` such that `g`
> belongs to an infinite component of `B(|g| - d - 1)ᶜ`.
> Occasionally, we will write `rd(G,S)` for `sup_{g ∈ G} rd(g)` (the generating set being `S`).

Here `|g| = d(g,e)`. "Bounded retreat depth" means that `rd(G,S)` is finite.

## Scope, mismatches and limitations

* As in the paper, groups are finitely generated and infinite, and generating sets are finite.
* `|g| - d - 1` may be negative. It is computed in `ℤ`, and then the ball is empty.
* The supremum is over all elements, as in the paper, not only over dead ends. This is the same: if
  `rd(g) = d ≥ 1`, then a longest element of the finite component of `g` in `B(|g| - d)ᶜ` is a dead
  end of retreat depth at least `d`.
* `sInf` of a set of natural numbers is its least element, and `0` for the empty set. The set in
  `retreatDepth` is never empty if `G` is infinite and `S` generates `G`; this is proved in
  `NeverBoundedRetreatDepth/WordLength.lean`, `inInfiniteComponent_wordLength`.
* The universe `Type` contains a copy of every finitely generated group.
* Neither a finitely presented group nor one with one end is claimed, and none is asked for.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work; `README.md` says how it was made.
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

/-- **There is a group that never has bounded retreat depth.** There is an infinite finitely
generated group `G` such that for each finite generating set `S` of `G` the retreat depth is
unbounded on `G`. This is the answer "yes" to the second half of Question 9.2 of Brieussel and
Gournay. -/
theorem main_result : SomeGroupNeverHasBoundedRetreatDepth := by
  sorry

end NeverBoundedRetreatDepth
