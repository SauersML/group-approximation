---
rg: 2
id: finite-holes-never-unlock-an-endless-floor
kind: claim
title: No finite number of missing tiles unlocks the endless honeycomb floor, but one dotted line of them does
---
**In the hand.** Cut regular hexagons out of cardboard and join them with tape along common edges, like the cells of a honeycomb. Three hexagons around a corner are stiff. Take one of the three out, and the other two swing. In a flower of seven, take out the middle one, and the ring of six bends.

**The endless floor.** In the honeycomb that covers the whole plane this does not help. Take out as many tiles as you like, a thousand or a million: everything outside the region of the holes stays in one plane, in space and in every higher dimension. Infinitely many holes do not help either if they stay inside a wedge that is narrower than a half plane: everything outside the wedge stays in one plane. But take out the tiles of one *dotted line*, every tile that is cut in half by a straight line along edges, endless in both directions: now the floor folds along this line like a book. Put a single one of these tiles back, anywhere, and the floor is locked again.

![Left: a honeycomb floor with many holes, still flat. Middle: the floor without the tiles of a dotted line, folded. Right: one tile is back, and the floor is flat again](artifacts/op-rings/holes-in-the-endless-floor.svg)

*Each picture shows a part of an endless floor. Left: 24 holes, and nothing moves. Middle: the dotted line is out, and the floor folds. Right: the orange tile is back in its place, and the floor is locked.*

**What folding means.** The tiles are rigid, the hinges are the common edges. A *folding* into `R^n` maps every tile that is still there to `R^n`, keeps the distances inside every tile, and the maps of two tiles agree on a common edge. Tiles may pass through each other, and tiles that have only a corner in common may come apart there. Even so the floor is locked. A set of tiles is *flat together* in a folding if one distance-keeping map of the plane gives the maps of all its tiles. The fold along the dotted line needs none of these freedoms.

**Theorem 1 (the honeycomb).** All hexagons are regular with side `1`. Let `F` be any set of tiles that are taken out, finite or infinite. Two missing tiles are *linked* if they are neighbours or if they lie at the two ends of one edge; their centres then have the distance `√3` or `3`. A *chain* is a sequence of missing tiles, each linked to the next one, either closed or endless in both directions and leaving every bounded region at both ends. Draw it as a line from centre to centre.

1. *Only chains can unlock.* If two tiles are not flat together in some folding, then a chain of missing tiles separates them: every path from the centre of one to the centre of the other meets the line of the chain.
2. *The hull.* Let `K` be the smallest closed convex set that contains the centres of all missing tiles. If `K` is not a line and not a strip between two parallel lines, then all tiles with centres outside `K` are flat together in every folding. In particular this holds if finitely many tiles are missing, or if all missing tiles lie in a wedge with an angle below `180°`.
3. *The dotted line.* Let `l` be a line that contains an edge of the honeycomb, and take out all tiles whose inner part meets `l`; their centres have the distance `3` from one to the next. In `R^3` the foldings of the rest are, up to motions of space, given by one angle: each of the two half floors stays flat, and they turn about `l`. If at least one of the tiles on `l` is there, all tiles are flat together in every folding, in every dimension.
4. *Nothing is cheaper.* Suppose that two tiles are not flat together in some folding, and that no closed chain separates them. Then for every point of the plane there is a constant `C` such that at least `2r/3 - C` missing tiles have their centres within the distance `r` from this point, for every `r`. (The constant depends on the point: a disk far away from the holes contains none.) For the dotted line this number is at most `2r/3 + 1`.
5. *Five.* If at most four tiles are missing, all others are flat together in every folding. Five missing tiles can loosen something: take out five neighbours of one tile; it then hangs on one hinge.

**Theorem 2 (other floors).** Take a tiling of the plane by convex, centrally symmetric tiles that meet edge to edge, that repeats in two independent directions and is not a grid of parallelograms (rows and columns). By [[thin-tiles-lock-infinite-folding-patterns]] it is locked in every dimension.

1. *One tile.* If one tile is taken out, all others are flat together in every folding, in every dimension.
2. *Many tiles.* There is a number `R`, which depends only on the tiling, with this property. Let any set of tiles be missing, and let `Y` be the set of all points whose distance from every missing tile is larger than `R`. Then in every folding, in every dimension, the tiles that meet one connected piece of `Y` are flat together. So finitely many holes unlock nothing outside a bounded region. Holes inside a wedge with an angle below `180°` unlock nothing outside a somewhat larger wedge. Infinitely many single missing tiles that are all farther than a certain distance from each other unlock nothing except perhaps close to these holes.
3. *A line.* Let `l` be a line that contains an edge. If all tiles whose inner part meets `l` are taken out, the rest folds along `l`.

So `180°` is the exact limit: holes in a wedge below `180°` never unlock the floor outside a somewhat larger wedge. Holes along a straight line, which fit into a half plane but into no narrower wedge, do. Inside the wedge even an endless piece can move. In the honeycomb take out one half of a dotted line, and a row of neighbouring tiles that begins at the same place and rises at `30°`: the piece between them turns about the dotted line.

**Two tests in the honeycomb.**

- *Two half lines that meet at just under `180°`.* Take out all tiles that are cut by one half of `l`, and all tiles that are cut by a second half line, which begins at the same point, contains no edge and makes any angle below `180°` with the first. Everything outside a slightly larger wedge stays flat. But the piece between the two half lines, as close to a half floor as you like, turns about `l`.
- *A line in another direction.* Take out all tiles that are cut by a line which contains no edge. Then the two half floors have no common edge left: each of them stays flat, and the floor falls into two parts. So a straight cut becomes a hinge only if it runs along edges.

**In plain words.** Every strip of tiles, from edge to opposite edge, carries one arrow. A missing tile cuts two or more strips. But in an endless floor each half of a cut strip is still endless, and it crosses endlessly many other strips, which hold its arrow in place. In a small floor the cut pieces are short, and there may be nobody left to hold them. That is why one tile matters for a flower of seven, while in the endless floor finitely many missing tiles loosen nothing outside a bounded region.

**What is known, and what we found here.**

| Statement | Source |
|---|---|
| Three rigid tiles around a corner with angles that add up to `360°` are stiff | well known |
| The full floor is locked | [[thin-tiles-lock-infinite-folding-patterns]] |
| Every hole in a sheet with rigid tiles gives further conditions for folding, because the ring of tiles around it has to close up | used in work on rigid origami, for example by Tachi (2012) |
| Taking out tiles to set a finite floor free, for tiles that are joined at corners and turn in the plane | arXiv 2104.13399, arXiv 2604.19586 |
| Endless floors with holes: Theorems 1 and 2 | [[finite-holes-never-unlock-an-endless-floor-proof]] |

We found no earlier answer for endless floors with hinges at the edges (two web searches on 2026-12-16; of the works in the third and fourth line we saw only excerpts).

**What stays open.** A chain is needed, but it is not enough: three missing tiles around one tile form a closed chain, and that tile is still stiff. Which sets of holes really set the honeycomb free? And if every tile is missing with the same probability, independently of the others: from which probability on does the floor fall apart into pieces that move?
