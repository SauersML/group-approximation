/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Light Steiner spanners in dimension three and higher

S. Bhore and C. D. Tóth, *Light Euclidean Steiner spanners in the plane*, arXiv:2012.02216v2, Question 1 (page 3):

> Do there exist Euclidean Steiner `(1 + ε)`-spanners for a finite set of points in `ℝ ^ d`, of lightness `O(ε ^ (-d / 2))`,
> for any `d ≥ 2`?

The theorem below answers it with yes for every `d ≥ 3`. The case `d = 2` is Theorem 2 of the same paper.

## Vocabulary

A network is a finite set of straight segments. Their end points may lie anywhere, also outside the given set `P`; such extra
end points are called Steiner points. The network is a Steiner `(1 + ε)`-spanner of `P` if one can go along its segments from
each point of `P` to each other one on a way that is at most `1 + ε` times as long as the straight line. Its lightness is its
total length divided by the length of a shortest spanning tree of `P`. Graphs, walks and trees are Mathlib's.

## Scope

* The case `d = 2` is not part of the theorem.
* The constant depends on `d` and on nothing else. No value for it is given.
* `ε` is at most `1 / 2`: the bound tends to `0` for large `ε`, while every network has to connect `P`.
* As in the paper, one may change from one segment to another only at a common end point, not where two segments cross. So
  crossings do not make the theorem easier.
* The theorem says nothing about the number of Steiner points or segments, and it gives no algorithm.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `LightRoadNetworks/Challenge.lean` and `LightRoadNetworks/Defs.lean`)

set_option autoImplicit false

namespace LightRoadNetworks

variable {d : ℕ}

/-- The length of the segment with the end points `a` and `b`, for the unordered pair of `a` and `b`. -/
noncomputable def edgeLength : Sym2 (EuclideanSpace ℝ (Fin d)) → ℝ :=
  Sym2.lift ⟨fun a b ↦ dist a b, fun a b ↦ dist_comm a b⟩

/-- The length of a shortest spanning tree of `P`: the smallest total length of the edges of a tree whose vertices are the
points of `P`. It is `0` if `P` has at most one point. -/
noncomputable def mstLength (P : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf {l : ℝ | ∃ T : SimpleGraph P, T.IsTree ∧ l = ∑ᶠ e ∈ T.edgeSet, edgeLength (Sym2.map Subtype.val e)}

/-- The finite set `S` of segments is a Steiner spanner of `P` with stretch `1 + ε`: any two points `a`, `b` of `P` are joined
by a walk along segments of `S` whose length is at most `(1 + ε) * dist a b`. A segment is given by the unordered pair of its
end points, which need not be in `P`. -/
def IsSteinerSpanner (P : Finset (EuclideanSpace ℝ (Fin d))) (S : Finset (Sym2 (EuclideanSpace ℝ (Fin d)))) (ε : ℝ) :
    Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∃ w : (SimpleGraph.fromEdgeSet (S : Set (Sym2 (EuclideanSpace ℝ (Fin d))))).Walk a b,
    (w.edges.map edgeLength).sum ≤ (1 + ε) * dist a b

-- END SHARED BLOCK

/-- **Light Steiner spanners.** For each dimension `d ≥ 3` there is a constant `C`, depending on `d` only, such that for every
`0 < ε ≤ 1 / 2` each finite set `P` of points in `ℝ ^ d` has a Steiner spanner with stretch `1 + ε` whose total length is at
most `C * ε ^ (-d / 2)` times the length of a shortest spanning tree of `P`. -/
theorem exists_light_steinerSpanner (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∃ S : Finset (Sym2 (EuclideanSpace ℝ (Fin d))), IsSteinerSpanner P S ε ∧
        ∑ e ∈ S, edgeLength e ≤ C * ε ^ (-(d : ℝ) / 2) * mstLength P := by
  sorry

end LightRoadNetworks
