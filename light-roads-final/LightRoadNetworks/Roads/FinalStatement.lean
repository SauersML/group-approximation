/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LightRoadNetworks.Nets
public import LightRoadNetworks.JonesStatement
public import LightRoadNetworks.Crowded.Statement
public import LightRoadNetworks.Places.Statement

/-!
# Light networks with short detours: the statement

`P` is a finite set of points in `ℝ ^ d`. A network is a finite set of straight segments; their end points may lie anywhere,
also outside `P`. It is a Steiner spanner of `P` with stretch `1 + ε` if one can go from each point of `P` to each other one
along segments of the network, on a way that is at most `1 + ε` times as long as the straight line. One may change from one
segment to another only at a common end point, not where two segments cross. So the theorem is not made easier by crossings.

The theorem: in dimension `d ≥ 3` there is always such a network whose length is at most `C * ε ^ (-d / 2)` times the length of
a shortest spanning tree of `P`. This is Question 1 on page 3 of S. Bhore and C. D. Tóth, *Light Euclidean Steiner spanners in
the plane* (arXiv:2012.02216). For `d = 2` it is Theorem 2 of the same paper.

The number `ε` is at most `1 / 2` because the bound tends to `0` for large `ε`, while every network has to connect `P`. Any other
fixed upper bound for `ε` would do; only the constant `C` would change.

This file has only definitions and statements.
-/

@[expose] public section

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

/-- **Light networks with short detours.** For each dimension `d ≥ 3` there is a constant `C` such that for every
`0 < ε ≤ 1 / 2` each finite set `P` of points in `ℝ ^ d` has a Steiner spanner with stretch `1 + ε` whose total length is at
most `C * ε ^ (-d / 2)` times the length of a shortest spanning tree of `P`. The constant depends on `d` only. -/
def LightNetworks : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
    ∃ S : Finset (Sym2 (EuclideanSpace ℝ (Fin d))), IsSteinerSpanner P S ε ∧
      ∑ e ∈ S, edgeLength e ≤ C * ε ^ (-(d : ℝ) / 2) * mstLength P

/-- What the last part of the proof shows: the theorem follows from the theorem of Jones and Okikiolu, the count at crowded
places, and the choice of the places for roads. These three are to be proved in other files. -/
def FinalStep : Prop :=
  JonesOkikiolu → CrowdedPlaces → PlacesForRoads → LightNetworks

end LightRoadNetworks
