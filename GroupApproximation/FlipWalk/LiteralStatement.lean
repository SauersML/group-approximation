import GroupApproximation.FlipWalk.CladoStatement

/-!
# The cut-and-glue step on cladograms, as David Aldous describes it

Source: David Aldous, "Mixing Times for the Branch-Rotation Chain on Cladograms (or the
Triangulation Walk)", item 4 of "Some Open Problems", May 2003, pp. 9 and 10.

One step of the branch-rotation chain: choose one of the `2 n - 2` edges that are not the edge at
the root, each with the chance `1 / (2 n - 2)`. Cut it at its upper end; the two other edges at this
point merge into one edge `e`. Glue the part that was cut off to the middle of one of the at most
four edges next to `e`, each with the chance `1 / 4`. With the remaining chance nothing changes.

The edge at the root is never cut, but the part can be glued to it. If the part hangs at the topmost
branch point, then `e` is the new edge at the root, and only the two edges below `e` are next to it.

An edge is written as its cluster, the set of all leaves below it.

This file has only the definitions, no proofs about them.
-/

set_option autoImplicit false

namespace GroupApproximation.FlipWalk

open Finset

variable {α : Type*} [DecidableEq α]

/-- In a cladogram `T`: the edges of `A` and of `B` are the two lower edges at a branch point. The
upper edge at this point is the edge of `A ∪ B`. -/
def Siblings (T : Finset (Finset α)) (A B : Finset α) : Prop :=
  A ∈ T ∧ B ∈ T ∧ Disjoint A B ∧ A ∪ B ∈ T

/-- In a cladogram `T`: the edges of `A` and of `B` are two different edges at the same branch
point. Both are lower edges there, or `B` is the upper edge, or `A` is the upper edge. -/
def Adjacent (T : Finset (Finset α)) (A B : Finset α) : Prop :=
  Siblings T A B ∨ (∃ C, Siblings T A C ∧ B = A ∪ C) ∨ ∃ C, Siblings T B C ∧ A = B ∪ C

/-- The tree that remains when the edge of `D` is cut at its upper end: the leaves of `D` are taken
out of every cluster. If `s` is the sibling of `D`, then `s` and `D ∪ s` both become `s`; so these
two edges merge into one. -/
def prune (T : Finset (Finset α)) (D : Finset α) : Finset (Finset α) :=
  (T.image fun B => B \ D).erase ∅

open Classical in
/-- The edges of the remaining tree that are next to the merged edge. -/
noncomputable def places (T : Finset (Finset α)) (D : Finset α) : Finset (Finset α) :=
  (prune T D).filter fun x => ∃ s, Siblings T D s ∧ Adjacent (prune T D) s x

/-- The branch `D` is glued to the middle of the edge of `x`. The clusters inside `D` come back, and
every cluster strictly above `x` gets the leaves of `D`. The cluster `x` stays, as the lower half of
its edge, and `x ∪ D` is the cluster of the upper half. -/
def glue (T : Finset (Finset α)) (D x : Finset α) : Finset (Finset α) :=
  insert (x ∪ D) (T.filter (fun B => B ⊆ D) ∪
    (prune T D).image fun B => if x ⊂ B then B ∪ D else B)

/-- The transition matrix of the step, for `n ≥ 2`: cut the edge of `D`, glue `D` to the edge of
`x`. For `n ≤ 1` there is no edge to cut, and the matrix is zero. -/
noncomputable def cutAndGlue (n : ℕ) : Matrix (Cladogram n) (Cladogram n) ℝ := fun T T' =>
  ∑ D ∈ T.1.erase univ, 1 / (2 * (n : ℝ) - 2) *
    ((∑ x ∈ places T.1 D, (1 / 4 : ℝ) * (if glue T.1 D x = T'.1 then 1 else 0)) +
      (1 - ((places T.1 D).card : ℝ) / 4) * (if T = T' then 1 else 0))

end GroupApproximation.FlipWalk
