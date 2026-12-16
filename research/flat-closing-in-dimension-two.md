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

**OPEN, in both directions. Not continued here since 2026-12-16.** The theorems linked below are reviewed; the attempts are a record.

Let `X` be a finite 2-complex with a piecewise Euclidean metric that is locally CAT(0), and suppose that its universal cover contains a flat plane. Must `pi_1(X)` contain `Z^2`?

If the universal cover has no flat plane, `pi_1(X)` is hyperbolic (Bridson--Haefliger, III.H.1.5), so this is flat closing in dimension two for free actions. It is open even for square complexes: Janzen and Wise (Groups Geom. Dyn. 7 (2013), Introduction) and Bondarenko and Kivva (Groups Geom. Dyn. 16 (2022), Problem 3.2)
ask it. (Problem 3.2 only says that the *group* of the square complex is CAT(0). Every finitely presented group is the group of a finite square complex, so Martelli's example answers the literal wording; the locally CAT(0) case is meant.) Azuelos and Hagen (https://arxiv.org/abs/2608.01513, August 2026) call flat closing unknown for cubulated groups. Searched on 2026-12-15 (arXiv and the web): no solution in dimension two found.

**Why tilings.** Flats of the universal cover are tilings of the plane by the 2-cells of `X`, and the local rule is that the cells around each vertex form an embedded closed path of length `2 pi` in its link. A counterexample is a finite complex for which such tilings exist
and all of them are aperiodic. Aperiodic sets of tiles exist, but the complex allows more tilings than the tile set does: along an edge a tile may meet the mirror image of another tile.

## Known positive cases

- **Buildings.** If the universal cover is a Euclidean building, the group contains `Z^2` (C. Ciobotaru, *The flat closing problem for buildings*, https://arxiv.org/abs/1402.5554; for lattices in semisimple groups this goes back to Prasad and Raghunathan). So the examples whose links are all generalized polygons with the building metric, exotic or not, are no counterexamples. Lattices in products of two trees are included.
- **Isolated flats, malnormal and cyclonormal square complexes** (Hruska, Geom. Topol. 8 (2004); Wise, Canad. J. Math. 57 (2005), Theorems 5.12 and 5.17).

## What is known here

- `no-z2-with-flats-forces-branching-lines`: a counterexample contains three half-planes with one common boundary line, any two of which form a flat, and no element of the group moves such a line to a parallel line without shifting it.
- `no-z2-flats-branch-in-two-directions`: in a counterexample whose angles are rational multiples of `pi`, every flat branches in at least two directions; for square complexes, both horizontally and vertically.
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

**3. All hidden information on vertical lines (2026-12-16).** The plan was a self-simulating tile set in which every horizontal line of finite length `k` determines the rows next to it, and only vertical lines of infinite level hide something. It would have used the fixed-point method for aperiodic tilings with a single nonexpansive direction.
*Where it breaks:* a horizontal window of length `k` then determines a whole vertical strip. Two equal windows in one row give two equal strips, so an element of the group moves a vertical line straight sideways, and `Z^2` follows. This is now the theorem `no-z2-flats-branch-in-two-directions`.
*What it leaves:* a counterexample made of squares has to hide information on horizontal and on vertical lines. Suppose that a horizontal signal and a vertical one cross in a tile, that all four combinations of two values each occur, and that the left and right sides show only the first signal and the lower and upper sides only the second. Then the four tiles form a torus of 4 squares. So two such signals must not be independent.

**4. Blocks from products of trees (2026-12-16).** This is a way to meet the condition of attempt 2 inside a block. The four tiles of a `2 x 2` block meet in its centre. Suppose that every tile has a fixed place in its block and that inner colours do not occur on outer sides. The link of the centre is a graph: its vertices are the colours of the four inner edges (below, left, above, right), its edges are the tiles, and its closed paths of length 4 through one vertex of each kind are the possible blocks.
Let `S` be a finite square complex covered by the product of two 4-valent trees, with vertices of four kinds, one of each kind on every square in the order below, left, above, right, and such that every closed path of 4 edges without backtracking bounds a square. (Such `S` exist: take the product of two copies of the point-line graph of the projective plane of order 3.) If the link of the centre is the 1-skeleton of `S`, no flat can fold along an inner line of a block, so every flat falls into blocks.
The tiles are then the edges of `S` and the blocks are its squares, and there are equally many of both. (The same holds for valences 3 and 6, and for no other pair.)
*What is missing:* colours for the outer sides of the tiles and a bijection from the edges of `S` to its squares that turns each tile into a block with the corresponding outer sides, such that any two adjacent sides determine the tile, the two half-sides of a block determine the side, and no colour occurs both as a first and as a second half of a side. The last condition keeps the blocks in one grid. This would be a counterexample. We have none, and no proof that there is none.

**5. Small searches (2026-12-16).** A SAT search for tile sets as in attempt 2, in which every torus found in the complex was excluded and the search repeated, found none with 2 horizontal colours, 2 vertical colours and 3 tiles, and none with 3, 3 and 4 (confirmed by a second program without a solver). With 3 colours of each kind and 6 or 8 tiles, and with 4 of each kind and 8 tiles, it ran out of time.

**6. Penrose rhombi** (Janzen and Wise, Groups Geom. Dyn. 7 (2013), Theorem 9.2). Every compact nonpositively curved complex that immerses, away from its vertices, in the complex of the two Penrose rhombi has a hyperbolic group. The reason fits with `no-z2-with-flats-forces-branching-lines`: the edges of a Penrose tiling contain no straight line, so flats cannot branch.
