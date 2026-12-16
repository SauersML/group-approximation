VERDICT: correct
REVIEWER: op-rings-ref-i
PROVER: op-rings

I am an AI referee. I did not take part in finding or writing the proof. I read the page with the statements (called S below), the proof (called P), the facts on strips in the older proof, the test script, the picture script and the picture.

**State of this review.** My first verdict was "correct after corrections". All corrections listed below have been made since, and I have read the changed places again, see "Second look" at the end. The first line gives the verdict on the corrected text. The rest of the review is about the first version.

**Result.** I found no mistake in the course of the proof. Both theorems are true as I derive them below. Four corrections are needed. In S, part 4 of Theorem 1 needs a constant that depends on the point. Two sentences in plain words in S say more than is proved, and what they say is false. In P, Lemma 2 needs a rule for counting crossings. The other corrections are for the reader.

## What I derived myself

**Folding with missing tiles.** Every step uses only that the maps of two tiles agree on a common edge. I looked for hidden uses of common corners and found none. In the honeycomb two tiles with a common corner always have a common edge. In Section 7 only edges are used: a strip goes from tile to tile through edges, and at the end neighbours with the same linear part agree on an edge.

**Facts (a), (b), Lemma 1.** Correct. For Lemma 1 all three pairs of edges at the corner must be sides of tiles that are there, and they are. The square of the sum is `3 + 2·3·(-1/2) = 0`.

**Lemma 2.**

- The boundary of a cluster `A` has `0` or `2` edges at every corner, so it consists of closed or endless curves that do not meet each other. A step inside a cluster goes through an edge between two tiles of `A`. So `A` is on one side of `g`, and after the last exit the path is on the other side.
- If `b_i` is there, both ends of `e_i` have exactly one tile of `A`. Then `b_{i-1}` and `b_{i+1}` are missing, and they are the tiles at the two ends of `e_i`. Their centres have the distance `1/2 + 1/2 + 1 + 1 = 3`. So they are different, and two tiles that are there never follow each other in the list.
- One tile: if some `b_i` is there, the list has two different tiles. So a list with one tile means that `g` is the border of this tile, and then `T` would be this tile.
- Two tiles: the line would run from one centre to the other and back, so every path would cross it an even number of times. The parity excludes this. The proof does not need to say it.
- From `g` to the line of the chain: each change happens inside one missing tile or in the union of two missing neighbours. No centre of a tile that is there lies in these sets. So the parity for a path between two such centres stays the same. For an endless `g` only finitely many changes come near the path.
- Endless `g`: each missing tile occurs at most six times, so the list leaves every bounded region at both ends.
- The number of crossings must be counted along the chain, see correction P1.

**The hull.** I went through all cases. `K` empty, a point, a segment, bounded: clear. `K` a half plane: the complement is an open half plane. `K` the whole plane: nothing to show. `K` without a line and between two parallel lines: if it were unbounded in both directions, limits of segments would give a line in the closed set `K`. So one end is free. With infinitely many holes the hull must be closed, and it is closed by definition. A closed wedge below `180°` is convex and contains no line.

**Dotted line.** I checked it in coordinates: centres `(1.5 i, (√3/2) j)` with `i + j` odd. The two common neighbours of two neighbouring tiles have the heights `h` and `h'` with `h + h'` equal to the sum of the two heights, so one is positive. The upper half floor is one cluster. In `R^3` two maps of the plane that agree on `l` differ by exactly one turn about the image of `l`.

**Part 4.** If the two ends had a common tile, the part of the chain between the two places would be closed and would contain every link that `P` meets, as often as before. So it separates the two tiles in the sense of part 1. This is used correctly. The counting is right: the distance from the point changes by at most `3` in each step, so every shell of width `3` beyond `d` contains a tile. This gives `C = 2d/3 + 2`. Here `d` depends on the point.

**Part 5.** Let one row have `k` tiles of `Z`, with gaps or not. They have at least `k + 1` neighbours in the row above. The tiles in the list are pairwise different, also if there are rows without tiles of `Z` in between. Each tile of `O` in the list is a neighbour of a tile of `Z` that is counted, and each tile of `Z` has at most one neighbour in `O`. If the first and the last tile of a row are the same, there are even fewer tiles of `Z` to count, so the bound stays right. For one row this gives `k + 4`, for more rows `6`.

**Theorem 2, one tile.** The translates of a crossing by `kλ(s)` run to both ends of `s`, because a translation keeps the direction in which the strip is run through. Different `k` give different strips, because a strip meets `s` in one tile only. Finitely many strips go through `T`. So both halves of a cut strip meet infinitely many whole strips of every other slope. Then the projection argument gives `u = L e(s)`.

**Theorem 2, many tiles.** `d` exists because there are finitely many slopes and the translates of a tile come near every point. `R` exists because, up to translations, only finitely many sets of tiles meet a disk of radius `d`. A tile that meets the open disk meets it with its inner part, so the disk without the corners connects these tiles through edges between them. A connected open set can be crossed in steps shorter than `d`.

**The three examples.** All right. In the third one the regions around the holes have distances larger than `1`, only finitely many of them come near a given segment, and one can go around each of them.

**A line.** If the edge on `l` is the only one, the two sides hang together at this edge only. The turn about `l` is still a folding, and it is not flat, because both tiles at the edge are there and lie on different sides.

**What Section 7 takes from the older proof.** I derived the facts on strips again. The older proof gives them: strips are endless, a strip meets a tile at most once, equal slopes do not cross, different slopes cross exactly once, two slopes only means a grid. These are facts about the full tiling, so missing tiles do not matter for them. The part "Three slopes" uses only lengths, the products of crossing strips and that different slopes cross. So it works for uninterrupted parts too. One small point is not said there in words: that the number of slopes is finite (correction P4).

**The first panel.** I read the 24 missing tiles from the picture and wrote down all links between them by hand. In the coordinates above they are
`(-5,6), (-5,0), (-5,-6), (-4,3), (-3,2), (-3,-2), (-3,-4), (-3,-6), (-2,3), (-2,1), (-2,-5), (-1,6), (-1,4), (-1,2), (-1,-6), (0,1), (0,-3), (1,6), (2,-5), (3,0), (4,-5), (5,2), (5,-2), (5,-6)`.
The links form two single tiles, one tree of four tiles, and one large piece with 18 tiles. In the large piece I looked at two kinds of triangles: three missing tiles around a corner, and the two tiles at the ends of an edge together with a missing tile at this edge. No such triangle contains the centre of a tile that is there. Every closed chain in the large piece is, for counting crossings, a sum of such triangles and of links that are run through twice. So by part 1 nothing at all is loose in the first panel. "Locked" is true, and the caption could even say more. The second and the third panel show what they say.

## Attempts to break it

- **An endless piece that moves although all holes lie in a wedge of `30°`.** Take out the tiles `(1,0), (3,0), (5,0), ...` (one half of a dotted line) and the row `(0,1), (1,2), (2,3), ...`. The tiles between them, `(i,j)` with `1 <= j <= i - 1`, have common edges with the rest only on `l`. So this endless piece turns about `l`. This does not contradict the theorems, since the piece lies inside the hull. But it shows that the sentence "holes in a wedge below `180°` never unlock the floor" is false without the word "outside". See correction S2.
- **A ring of holes with a tail of holes outside.** Here the cluster outside runs along both sides of the tail, and the chain of Lemma 2 runs through the links of the tail twice. A path that crosses the tail once and the ring once meets the line at two places. So the number is odd only if the tail counts twice. See correction P1.
- **A point far away from a dotted line.** A disk of radius `r` around it contains no missing tile as long as `r` is smaller than the distance from the line. So no constant works for all points. See correction S1.
- **A large finite floor with one hole.** Take 19 tiles, a tile with two rings around it, and take out the middle one. All others form one cluster, so nothing moves. So it is not true that a finite floor has nobody left to hold the pieces. See correction S3.
- A whole row of missing neighbours, half a row, two rays, all tiles of a half plane, a zigzag of holes in a strip: all agree with the theorem.
- Sets `Z` with gaps, with empty rows in between, and rings with a hole inside: the bound of part 5 holds.
- Single hinge on `l` in a tiling whose line `l` contains only one edge: part 3 of Theorem 2 holds.

**A small calculation of my own: not run.** I wrote it, but it was still waiting for a free place when I finished. So everything in this review is from derivation and reading by hand. The calculation would have tested three things:

- the first and the third panel: read the missing tiles back from the picture file (24 in the first panel) and list all tiles outside the main cluster (by hand: none);
- the endless piece in the wedge of `30°`: that its common edges with the rest are all on `l`;
- the numbers `5` and `6` in part 5: for all sets `Z` inside a ball of 19 tiles, the number of neighbours outside `Z` minus the number of tiles of `Z` that have such a neighbour.

The verdict does not depend on it.

## What I only read

- The test script. I traced its functions by hand. The rule for clusters, the links, the ray in `enclosed` and the rule for joining flat pieces do what the comments say. The converse that it tests, that a closed chain always separates clusters, is true: a step inside a cluster crosses no link, because the two tiles at the edge under a long link have a missing tile at both corners of this edge.
- The picture script.
- The table of sources.

## What I did not check

- The result of the test. It had not run when I wrote this. The word TESTRESULT is still in P.
- The works in the table and the sentence that no earlier answer was found.
- The other theorems of the older proof.

## Corrections that are needed

**S1.** Part 4: the constant depends on the point.

Old:

```
Then there is a constant `C` such that at least `2r/3 - C` missing tiles have their centres within the distance `r` from a given point, for every `r`.
```

New:

```
Then for every point of the plane there is a constant `C` such that at least `2r/3 - C` missing tiles have their centres within the distance `r` from this point, for every `r`. (The constant depends on the point: a disk far away from the holes contains none.)
```

**S2.** The sentence is false without "outside", see the example with the endless piece.

Old:

```
So a half plane is the exact limit: holes in a wedge below `180°` never unlock the floor, and a straight line, which is an angle of `180°`, does.
```

New:

```
So `180°` is the exact limit: holes in a wedge below `180°` never unlock the floor outside a somewhat larger wedge. Holes along a straight line, which fit into a half plane but into no narrower wedge, do. Inside the wedge even an endless piece can move. In the honeycomb take out one half of a dotted line, and a row of neighbouring tiles that begins at the same place and rises at `30°`: the piece between them turns about the dotted line.
```

**S3.** A large finite floor with one hole can be stiff, and five missing tiles do loosen a tile of the endless floor.

Old:

```
In a finite floor the cut pieces are short, and there is nobody left to hold them. That is why one tile matters for a flower of seven, and no finite number matters for the endless floor.
```

New:

```
In a small floor the cut pieces are short, and there may be nobody left to hold them. That is why one tile matters for a flower of seven, while in the endless floor finitely many missing tiles loosen nothing outside a bounded region.
```

**P1.** Lemma 2: a link that is used twice must count twice. Sections 2 and 5 count in this way, but it is not said.

Old:

```
(in general position) crosses its line an odd number of times.
```

New:

```
(in general position) crosses its line an odd number of times. Here a link that the chain runs through several times counts several times.
```

**P2.** The gap must be filled when the test has run. If the test does not run, take the word out.

Old:

```
TESTRESULT
```

New: one or two sentences with what the test really printed.

## Corrections for the reader

**S4.** Say what does not move.

Old:

```
Infinitely many holes do not help either if they stay inside a wedge that is narrower than a half plane.
```

New:

```
Infinitely many holes do not help either if they stay inside a wedge that is narrower than a half plane: everything outside the wedge stays in one plane.
```

**S5.** The proof is for single missing tiles, not for holes of any size.

Old:

```
Infinitely many holes that are all farther than a certain distance from each other unlock nothing except perhaps close to the holes.
```

New:

```
Infinitely many single missing tiles that are all farther than a certain distance from each other unlock nothing except perhaps close to these holes.
```

**S6.** The ring around a hole has to close up in space, and this is more than one equation.

Old:

```
Every hole in a sheet with rigid tiles gives one more condition for folding
```

New:

```
Every hole in a sheet with rigid tiles gives further conditions for folding, because the ring of tiles around it has to close up
```

**S7.** The pictures show finite pieces, and in the first one nothing at all is loose.

Old:

```
*Left: many holes, and nothing moves outside them.
```

New:

```
*Each picture shows a part of an endless floor. Left: 24 holes, and nothing moves.
```

**P3.** Where the constant comes from.

Old:

```
So `2(r-d)/3 - 2` is a lower bound.
```

New:

```
So `2(r-d)/3 - 2` is a lower bound, and `C = 2d/3 + 2` will do. It depends on the point, because `d` does.
```

**P4.** Why there are finitely many slopes.

Old:

```
Every strip has a *slope*, there are finitely many slopes, and at least three, because the tiling is not a grid.
```

New:

```
Every strip has a *slope*. There are finitely many slopes, because up to translations that keep the tiling there are finitely many edges, and so finitely many strips. There are at least three, because the tiling is not a grid.
```

**P5.** The word "edge" has another meaning everywhere else.

Old:

```
A maximal part of `g` on the edge of one missing tile `b`
```

New:

```
A maximal part of `g` on the border of one missing tile `b`
```

**P6.** The step from Lemma 2 to part 1 is hard to read.

Old:

```
Two tiles that are not flat together are in different clusters, and a path in special position can be moved a little without changing whether it meets a line far enough from it. So Lemma 2 gives part 1 of Theorem 1.
```

New:

```
Two tiles that are not flat together are in different clusters, so Lemma 2 gives a chain. If some path between their centres did not meet its line, the path would have a positive distance from it. Then a small change would bring the path into general position, still without meeting the line. That would be `0` crossings, and `0` is not odd. This proves part 1 of Theorem 1.
```

## Second look

I read both corrected files again. S1 to S7, P1 and P3 to P6 are in, with the new texts given above, and they fit where they stand.

For P2 I compared Section 8 with the printed output of the test. All numbers agree: 150 floors, 20494 tiles, 1331 outside the main cluster; 8, 45 and 313 sets, and 1, 6 and 58 of them with a tile inside; nothing loose for three and four missing tiles. The one set of five in the output, `(0,0), (0,1), (1,-1), (1,1), (2,-1)`, is five of the six neighbours of the tile `(1,0)`, as the text says. I compared only the text with the output. I did not run the test myself.

Two limits of the test, which do not contradict the text: the 20494 tiles are those within seven steps of the middle tile, and among the sets of five only those that hang together by links were looked at. The proof of part 5 covers all sets.

No correction is open.

## Third look

After my second look the paragraph "Two tests in the honeycomb" was added to both files. I derived both parts by hand, and they are right. A common edge of tiles in different sectors lies in the union of `h` and `m`. These two do not lie on one line, so the edge lies in one of them, and that is `h`. Far out on `h` the distance from `m` grows without bound, so there are edges on `h` with both neighbours there.

For a line `m` without an edge, a tile that only touches `m` has a centre of height exactly `w` and is there, as the text says. At least three of the six steps in a row do not lead down. Two neighbouring ones of them, `u` and `v`, give all steps between centres, so two tiles whose centres differ by `pu + qv` reach a common tile by going up only. No correction is open.
