---
rg: 2
id: op-small-tiles-in-groups-containing-v
kind: claim
title: In a group of homeomorphisms of the Cantor set containing V, any m elements lie in a tile of size at most 3^(m-1)
distinct_from:
  micro-supported-groups-are-monotileable: that shows for a much larger class of groups that every finite set lies in some finite tile; this bounds the size of the tile, only for groups of homeomorphisms of the Cantor set that contain V.
---

A finite subset `T` of a group `G` is a *tile* if `G` is a disjoint union of translates `Td`, `d ∈ D`. (With left translates one gets the same statement: pass to inverses.)

## Statement

Let `G` be a group of homeomorphisms of the Cantor set `{0,1}^N` that contains Thompson's group `V` in its standard action, that is, all homeomorphisms that cut `{0,1}^N` into finitely many cones and map them to the cones of another partition by replacing prefixes. (A *cone* is the set of all sequences that begin with a given finite word.) Let `m ≥ 1`.

1. Every set of `m` elements of `G` lies in a tile of `G` with at most `3^{m−1}` elements.
2. For `m = 2` the number 3 is best possible: if `g ∈ G` has odd order `> 1`, for example order 3 in `V`, then `{1, g}` is not a tile.

## What is new here and what is not

That these groups are monotileable, which means that every finite subset lies in some finite tile, is a special case of micro-supported-groups-are-monotileable. That theorem is much more general and was on this graph first. Only the size of the tile is added here, by a different and shorter argument for this class. The proof there, as it is written, gives tiles with at least `m^{m(m−1)}` elements, and at least 4 for `m = 2`. We do not know whether an exponential bound is needed for large `m`. The question for all groups is every-group-is-monotileable.

*Answered since:* no exponential bound is needed. Any `m` elements lie in a tile with at most `3m − 2` elements (`groups-containing-v-have-linear-tile-cost`, by ga-trees). For `m = 2` the bound here is better.
