---
rg: 2
id: flat-closing-in-dimension-two
kind: claim
title: "Dimension two: the fundamental group of a finite locally CAT(0) 2-complex is hyperbolic or contains Z^2"
distinct_from:
  martelli-flat-closing-fails: that is the counterexample in dimension 4; this asks for dimension 2, where flats are tilings of the plane.
artifacts:
  - research/artifacts/tree-lattices/aperiodic_tiles_with_torus.py
---

**OPEN, in both directions.** Let `X` be a finite 2-complex with a piecewise Euclidean metric that is locally CAT(0), and suppose that its universal cover contains a flat plane. Must `pi_1(X)` contain `Z^2`?

If the universal cover has no flat plane, `pi_1(X)` is hyperbolic (Bridson--Haefliger, III.H.1.5), so this is flat closing in dimension two for free actions. It is open even for square complexes: Janzen and Wise (Groups Geom. Dyn. 7 (2013), Introduction) and Bondarenko and Kivva (Groups Geom. Dyn. 16 (2022), Problem 3.2)
ask it. (Problem 3.2 only says that the *group* of the square complex is CAT(0). Every finitely presented group is the group of a finite square complex, so Martelli's example answers the literal wording; the locally CAT(0) case is meant.) Azuelos and Hagen (https://arxiv.org/abs/2608.01513, August 2026) call flat closing unknown for cubulated groups. Searched on 2026-12-15 (arXiv and the web): no solution in dimension two found.

**Why tilings.** Flats of the universal cover are tilings of the plane by the 2-cells of `X`, and the local rule is that the cells around each vertex form an embedded closed path of length `2 pi` in its link. A counterexample is a finite complex for which such tilings exist
and all of them are aperiodic. Aperiodic sets of tiles exist, but the complex allows more tilings than the tile set does: along an edge a tile may meet the mirror image of another tile.

## What is known here

- `no-z2-with-flats-forces-branching-lines`: a counterexample contains three half-planes with one common boundary line, any two of which form a flat, and no element of the group moves such a line to a parallel line without shifting it.
- `tilings-differing-in-a-strip-give-z2`: if the tiles are determined by any two adjacent sides, and two tilings of the plane differ exactly inside a strip, the group contains `Z^2`.
- `aperiodic-deterministic-tiles-with-a-torus`: this happens for an explicit aperiodic set of 408 tiles determined by any two adjacent sides. So aperiodicity and determinism together, the route suggested by Kari and Papasoglu's tiles, are not enough.

## Attempts

**1. A hierarchical tile set (2026-12-16).** In the 408 tiles every tiling is built from square blocks of side `2^n` for all `n`. The complex is locally CAT(0) and has flats, and no unfolded tiling is periodic.
*Where it breaks:* the block structure is kept in place by signals that run along the lines between blocks. On a line of finite level the signal is checked at the ends. On a line of infinite level it is never checked, and it cannot be seen from either side.
Two values of the signal then give two tilings that differ in one column, and folding these along each other gives a torus.
*What would revive it:* a hierarchical tile set in which nothing can be hidden on an infinite line, that is, no two tilings differ exactly in a strip, not even after folding.

**2. A condition that would be enough.** Let `X` be the complex of a finite set `T` of tiles determined by any two adjacent sides, with a map that sends each tile to an unfolded `2 x 2` block of tiles of `T`, consistently on edges.
Flats exist, because the map can be iterated. If every flat, folded ones included, is the image of a flat under this map in exactly one way, with only one position for the grid of blocks, then no flat is periodic, because its periods could be halved for ever. So such an `X` would be a counterexample. If the condition holds for a given `X`, a finite computation confirms it.
Two remarks from the search for one. (a) If the signals on the lines between blocks carry no information at all, and each block shows the same type along each of its four sides, then determinism makes all four parts of a block have the type of the block, and the tiling is periodic.
(b) A line of infinite level may branch, that is, have several continuations on its left for one on its right. Then these continuations must differ in every column. The Thue--Morse pattern has this property, and patterns with a single point over almost every point of the odometer, such as the one of attempt 1, tend not to have it.
These are remarks, not theorems.

**3. Penrose rhombi** (Janzen and Wise, Groups Geom. Dyn. 7 (2013), Theorem 9.2). Every compact nonpositively curved complex that immerses, away from its vertices, in the complex of the two Penrose rhombi has a hyperbolic group. The reason fits with `no-z2-with-flats-forces-branching-lines`: the edges of a Penrose tiling contain no straight line, so flats cannot branch.
