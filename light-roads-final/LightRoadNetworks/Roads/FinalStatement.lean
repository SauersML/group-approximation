/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LightRoadNetworks.Defs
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
the plane* (arXiv:2012.02216v2). For `d = 2` it is Theorem 2 of the same paper.

The number `ε` is at most `1 / 2` because the bound tends to `0` for large `ε`, while every network has to connect `P`. Any other
fixed upper bound for `ε` would do; only the constant `C` would change.

The definitions are in `LightRoadNetworks/Defs.lean`. This file has only statements.
-/

@[expose] public section

namespace LightRoadNetworks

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
