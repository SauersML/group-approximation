/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LightRoadNetworks.Jones
public import LightRoadNetworks.Crowded.Main
public import LightRoadNetworks.Places.Main
public import LightRoadNetworks.Roads.Final
public import LightRoadNetworks.Report
/-!
# Light networks with short detours in every dimension

For each dimension `d ≥ 3` there is a constant `C` such that every finite set `P` of points in `ℝ ^ d` has, for every
`0 < ε ≤ 1 / 2`, a network of segments with stretch `1 + ε` whose total length is at most `C * ε ^ (-d / 2)` times the length of
a shortest spanning tree of `P`. The definitions are in `LightRoadNetworks/Roads/FinalStatement.lean`.

The proof has three parts and a last step.

* `jonesOkikiolu`: the squares of the numbers that measure how far a connected union of segments is from a line, summed over
  all places and scales, are bounded by its length.
* `crowdedPlaces`: places where many points lie close together are paid for by the length.
* `placesForRoads`: a choice of places for the roads whose scales have a small sum, and short chains of roads between all pairs.
* `finalStep`: the roads at each place, and the sum of their lengths.
-/

@[expose] public section

namespace LightRoadNetworks

#report in /-- **Light networks with short detours.** Nothing is assumed. -/
theorem lightNetworks : LightNetworks :=
  finalStep jonesOkikiolu crowdedPlaces placesForRoads

end LightRoadNetworks
