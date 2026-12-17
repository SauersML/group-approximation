import Mathlib

/-!
# Retreat depth, and the question whether some group never has bounded retreat depth

**The printed question.** J. Brieussel, A. Gournay, *Connectedness of spheres in Cayley graphs*,
https://arxiv.org/abs/1606.02506 (Algebra Discrete Math. 26, 2018), Question 9.2, verbatim:

> Is there a group which never has connected spheres? never has bounded retreat depth?

Only the **second half** is treated here. "Never" means "for no generating set"; the sentence before
the question reads: "It seems natural to ask whether one can always choose a generating set with
bounded retreat depth and connected spheres." The first half is another question.

**Definitions**, Section 2.1 of the paper, verbatim:

> `B(n) = {g ∈ G | d(g,e) ≤ n}`, the ball of radius `n`.
>
> The *retreat depth* of an element `g`, denoted `rd(g)`, is the least `d ≥ 0` such that `g`
> belongs to an infinite component of `B(|g| - d - 1)ᶜ`.
>
> Occasionally, we will write `rd(G,S)` for `sup_{g ∈ G} rd(g)` (the generating set being `S`).

Here `d(g,e)` is the distance in the Cayley graph and `|g| = d(g,e)`. "Bounded retreat depth" means
that `rd(G,S)` is finite.

**In Lean.**
* `SimpleGraph.mulCayley S` (Mathlib) is the Cayley graph: `u ≠ v` are joined if `u⁻¹ * v ∈ S` or
  `v⁻¹ * u ∈ S`. So `S` need not be symmetric.
* `|g| - d - 1` may be negative; it is computed in `ℤ`, and then the ball is empty.
* As in the paper, groups are finitely generated and infinite, and generating sets are finite.
* The supremum is over all elements, as in the paper, not only over dead ends. This is the same: if
  `rd(g) = d ≥ 1`, then a longest element of the finite component of `g` in `B(|g| - d)ᶜ` is a dead
  end of retreat depth at least `d`.
* The question does not ask for a group with one end, and neither do we. Groups with more than one
  end have bounded retreat depth anyway, by a theorem of Lehnert that the paper quotes.
* `sInf` of a set of natural numbers is its least element, and `0` for the empty set. The set in
  `retreatDepth` is never empty if `G` is infinite and `S` generates `G`: see
  `inInfiniteComponent_wordLength` in `WordLength.lean`.
-/

namespace DeadEnds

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

end DeadEnds
