VERDICT: correct
REVIEWER: op-rings-ref-j
PROVER: op-rings

S is the page with the statements, P is the page with the proof. Everything below was done by hand. The two scripts were read, not run.

**State of this review.** I read the pages four times. The first three times my verdict was "correct after corrections". All necessary corrections (S1 to S6, S11, S12, P1, P2, P6 to P9) and all suggestions of the first three looks were made since. So the texts under "Old" are no longer in the files, and a few of the texts under "New" were later replaced by better ones. The verdict in the first line is about the pages as they were at the fourth look, at the end of this review. The parts before it stand as I wrote them at the time, except for this paragraph and two short notes at S6 and P6.

## Summary of the first look

The five theorems are true, and the main line of the proof is sound: I could derive every step. The corrections concern (a) the opening answer in S, which leaves out the condition "no hole is shut" and so contradicts Theorem 3; (b) the stiffness of `{6,4|4}`, where the proof treats only open foldings, while a motion is defined through all foldings; the claim is true, and the missing argument is short (P1); (c) one sentence in plain words that gives a wrong reason; (d) three small gaps in wording or reasons. No theorem has to be weakened.

## What I derived myself

**Section 1.** A red tunnel of direction 1 is (odd, even, even). Its neighbours along 1 are (even, even, even), a red room; across 2 and 3 they have two odd numbers, so they are blue. A blue tunnel (even, odd, odd) is the mirror case. A room has only neighbours of its own colour. So walls are exactly the squares between "one odd" and "two odd", and the two tunnels at a wall have different directions. All other squares lie between a room and a tunnel, so they are ends of tunnels. For an edge of direction 1 in layer `i` the four cubes have the parities (i; e,e), (i; e,o), (i; o,e), (i; o,o). For `i` odd only the first is red, for `i` even only the last is blue; in both cases it is a tunnel of direction 1, and exactly its two squares at the edge are walls. For relation (2) I located the four edges of the end square of (i, j, k): the edge of direction 2 at height `k` lies in the blue tunnel with third number `k-1`, the one at height `k+1` in that with `k+1`, and the same for direction 3. Relation (2) is right, also at the other end and for blue tunnels.

**Lemmas 1 to 3.** Lemma 1: the points at distance 1 from two different points of a plane are at most two, and their middle is the middle of the two given points. So the ring is a parallelogram; parallel neighbouring sides would make two opposite corners equal. Lemma 2: `b_3(k; i, j)` is passed on in `j` by red tunnels of direction 1 and in `i` by red tunnels of direction 2; the numbers have the right parity. Lemma 3: a red tunnel with `i` at place `m` and `j` at place `n` and a blue one with the same two numbers differ only in the third number by one, so they do have a common wall. The signs and the independence follow as written.

**Theorem 1.** The sum of the three curves sends each wall to a square with sides `± a_m, ± b_n`, `m ≠ n`, and each hole to a rhombus that is not flat. The inequality is right: `<A, B> = Σ σ_m τ_m <a_m, b_m> ≥ 0` because the ways through odd and even layers have the same direction, and `B = -A` gives `<A, B> ≤ 0`. A sign cannot change in a motion through open foldings, since the products in question are `±1` or never `0`. With `x, y, z` in `[-1, 1]` the inequality `1 + 2xyz > x² + y² + z²` is the same as positive definite: for `z = ±1` the difference of the two sides is `-(x ∓ y)² ≤ 0`, so `|z| < 1`, and the other minors are positive. The set is convex, so it is connected. Part 4: at a corner there is one edge in an even and one in an odd layer for each direction, and the six walls there are exactly the pairs `a_m, b_n` with `m ≠ n`. For a room, two holes next to each other pass on each edge, so the twelve edges are three vectors.

**Theorem 2.** `(b_3 × b_1)·(b_1 × b_2) = cos s_2 cos s_3 - cos s_1 = - sin s_2 sin s_3 cos t_1`, so the angle between `a_2` and `a_3` is `180° - t_1`. The shift by (1, 1, 1) exchanges the colours and the letters `a` and `b`, which gives the polar triangle. The map is onto as shown. With `[b] = r² p`, `[a] = r p` I get `V_red = r V_blue`.

Two examples by hand:

- `s = (60°, 60°, 60°)`: `cos t = 1/3`, `r = 0.8660/0.9428 = 0.9186`. `V_red = 0.7071 + 3 · 0.8660 = 3.3052`, `V_blue = 0.7698 + 3 · 0.9428 = 3.5982`, quotient `0.9186`.
- `s = (90°, 60°, 60°)`: `cos t = (-1/3, 0.5774, 0.5774)`, `sin t = (0.9428, 0.8165, 0.8165)`; both quotients of sines are `1.0607`. `V_red = 0.7071 + 1 + 1.7321 = 3.4392`, `V_blue = 0.6667 + 0.9428 + 1.6330 = 3.2425`, quotient `1.0607`.

Part 4: for equal sides `cos t = cos s / (1 + cos s)`, so `s → 0` gives `t → 60°` and `r → 0`, and `s → 120°` gives `t → 180°` and `r → ∞`. For `s → 0` the red volume of a period tends to `0` and the blue one to `2.598`, so the sentence about pressing is right.

**Theorem 3.** The limit arrows are `a_1, n, -n` and `b_1, b, b`. Every wall is still a square. The walls that contain an edge `a_1(i)` have only `b` as their other side, so each `a_1(i)` can turn about `b` on its own. This is really a folding, and it has endlessly many freedoms.

**Theorem 4.** In the cube with the middle `c` the hexagon has the corners `c + (s_i x, s_j y, s_k z)`, where `x, y, z` are `0, 1, -1` in any order. From this I found: exactly one edge in each face; the common edge of neighbouring cubes; the description of the corners by odd, `0` and `2` modulo `4`; the arrows as stated; and `X + Y + Z = 0`. The square holes at right angles to the third direction have their middles at `(0, 0, 2)` and `(2, 2, 0)` modulo `4`, which agrees with P. Going around such a hole I get `Z(i,j) - Z(i,j-1) + Z(i-1,j-1) - Z(i-1,j) = 0`, and the diagonals are differences of neighbours in the rows. The octahedron argument is right: `γ, γ'` have only one line of symmetry in the plane of `K`, so `β, β'` are the ends of one diameter; then `γ` sees this diameter at a right angle with two sides of length `1`, so the diameter is `√2`. The remark on six dimensions is right. One corner: with the angle `θ` between `v_1` and `v_3` there are two vectors `v_2, v_4` as long as `cos θ > -1/2`, so one freedom.

**Theorem 5.** P uses the facts (i) to (iii) without proof. I derived them: the packing is what one gets if one cuts space by four families of parallel planes with equal distances (details in P4 below). All three facts are true. Further: `<u_1', u_2'> = 10/9 - 2 + 1/2 = -7/18` and `<u_1, v_1> = 1/3` at a folded corner. I checked straight and bent for all six edges of a folded corner. At an edge in the fold plane exactly one hexagon is straight, and it is the one in the plane; so the other end is folded at the same plane. A corner has at most one fold plane, so planes of two families cannot both occur. The fan is a folding for every choice of parallel planes, and equal sets of planes give the same folding up to a motion or mirror image.

**Scripts and picture (read, not run).** The test script uses the same colours, layers and arrows as P, and compares the volumes with the sines in the right way. Its rows of points are those of P. Its part 4 names facts (i) to (iii) but tests only a part of (iii): neither that the net in a plane is connected nor that two planes meet in a line of edges. The rings in its part 5 are the right ones, and I expect 3, 1 and 3. The picture script draws even layers with `b` and odd layers with `a`, as in S, and puts the triangle of the `b` on the globe. For the side `36°` I get `sin 36° / sin 63.43° = 0.657`, so `1 : 1.52`, and the third position is the polar one with side `116.57°`. This agrees with the picture.

## Necessary corrections

**S1.** The answer says that the sponge has exactly three freedoms and that every position is a triangle. By Theorem 3 this is false if a hole may be shut. Also "however large it is" does not fit an endless sponge, and nothing is proved about finite pieces.

Old:
```
The sponge of squares moves with exactly three freedoms, however large it is. Every position is a triangle on a sphere:
```
New:
```
As long as no square hole is shut, the endless sponge of squares moves with exactly three freedoms. Every position that it reaches from the usual one in this way is a triangle on a sphere:
```

**S2.** The sponge `{6,4|4}` also has foldings with shut holes, and some of them move (see P1). So "do not move at all" is true only from the usual position.

Old:
```
The two sponges of hexagons do not move at all.
```
New:
```
The two sponges of hexagons do not move at all from their usual position.
```

**S3.** Theorem 2 uses the numbers of the sides and angles, but S never says which side is `s_i`.

Old:
```
let `s_i` be its sides and `t_i` its angles.
```
New:
```
let `t_i` be its angle at `b_i`, and let `s_i` be the side opposite to `b_i`, measured as an angle.
```

**S4.** S defines a motion as a family of any foldings, also with shut holes. From "exactly one open folding" alone it does not follow that the sponge is stiff. The claim is true; the proof is in P1.

Old:
```
So it is stiff, although one corner alone with its four hexagons has one freedom.
```
New:
```
No motion leads away from it, even if holes may be shut on the way. So it is stiff, although one corner alone with its four hexagons has one freedom. (There are other foldings with shut holes, and some of them move. No motion leads to them from the usual position.)
```

**S5.** As stated, a turned copy of the usual sponge would be an exception.

Old:
```
by reflection at each chosen plane. So there is no motion at all,
```
New:
```
by reflection at each chosen plane. These are all foldings, up to motions and mirror images of space. So there is no motion at all,
```

**S6.** This sentence gives a reason that is not the reason in the proof, and for `{6,4|4}` it is wrong: there the ring around a square hole closes by itself, so the hole gives no condition at all. (Later note: this reason was wrong; see the third look.)

Old:
```
In the two other sponges the holes are just as strict, but there the arrows meet at `120°` and not at right angles, and nothing is left free.
```
New:
```
The two other sponges are stiff for other reasons. In the sponge of hexagons with square holes every arrow is the way between two points of different rows, and if no hole is shut, only the six corners of an octahedron fit. In the sponge with triangular holes, four holes at a time are the faces of a stiff tetrahedron, and only sharp folds along whole planes are left.
```

**P1.** The missing argument for S4 and S2.

Old:
```
Hence the arrows, and the folding, are the usual ones up to a motion or mirror image of space.
```
New:
```
Hence the arrows, and the folding, are the usual ones up to a motion or mirror image of space.

*No motion, even through shut holes.* The argument above needs only one pair of different points in each row: then these six points are the corners of a regular octahedron with edge `1`, and every other point of the rows is one of the two corners that belong to its row. Let a motion start at the usual position, and take the pairs `α(0), α(1)` and `β(0), β(1)` and `γ(0), γ(1)`. The times at which the points of each pair are different are the times at which the distance in each pair is `√2`. This set of times is open and closed, and it contains the beginning, so it contains all times. So at all times every point of the rows is at one of the two corners of its row, and as it moves continuously, it cannot change from one to the other. So all distances between points of the rows stay the same, and only the whole space moves.

*Foldings with shut holes.* Put all `α(i)` at one point `A`, all `β(j)` at one point `B` at the distance `1` from `A`, and each `γ(k)` anywhere on the circle of the points that have the distance `1` from `A` and `B`. This is a folding in which all holes are shut, and each `γ(k)` can move on its own.
```

**P2.** The independence of the six conditions is only asserted, but the three freedoms of a corner in Theorem 5 depend on it.

Old:
```
In the usual position the six conditions are independent, and motions of space take away three.
```
New:
```
In the usual position three neighbours in the ring never lie in one plane. So the six conditions are independent: if a sum of their derivatives with factors `c_1, ..., c_6` were `0`, then for each vector `p` of the ring, with its neighbours `p'` and `p''`, the vector `c' p' + c'' p''` would be a multiple of `p`, where `c'` and `c''` are the factors of the two conditions that contain `p`; so `c' = c'' = 0`. Motions of space take away three.
```

## Suggestions

**S7.** "All corners alike" is weaker than "as regular as a cube"; other endless surfaces of regular tiles have it, too.

Old:
```
the same regular tile everywhere, the same number of tiles at each corner, all corners alike.
```
New:
```
the same regular tile everywhere, the same number of tiles at each corner, and symmetries of the whole surface that take any corner, with an edge and a tile at it, to any other.
```

**S8.** In the picture the red tunnels look like blue boxes from outside. A reader without training needs the rule for the colours.

Old:
```
*A small piece of the endless sponge of squares. Left:
```
New:
```
*A small piece of the endless sponge of squares. A wall is painted red where one sees it from inside a red tunnel, and blue where one sees it from the blue side. Left:
```

**S9.** The distances `1` in Theorems 2 and 4 need the length of the edges.

Old:
```
A *folding* puts every tile into space as a rigid tile,
```
New:
```
All tiles have side `1`. A *folding* puts every tile into space as a rigid tile,
```

**S10.** "Period" is not explained in S.

Old:
```
be the volumes of the two sides in one period. Then
```
New:
```
be the volumes of the two sides in one period, that is, in a block of `2 × 2 × 2` cubes. Then
```

**P3.** The sentence says "for all `i, j`" and then "there is none" for some of them.

Old:
```
Around the line `x = 2i, y = 2j` there are such holes for all `i, j`: in the planes
```
New:
```
Such holes lie around the line `x = 2i, y = 2j` if `i` and `j` are both even or both odd: in the planes
```

**P4.** The facts (i) to (iii) are well known and true, but a short reason would make the page complete in itself, as Section 6 already is.

Old:
```
We use these facts about the packing.
```
New:
```
One can see the packing as follows, in coordinates in which the edges have the length `√2`. Let `l_0 = x + y + z`, `l_1 = x - y - z`, `l_2 = -x + y - z`, `l_3 = -x - y + z`; their sum is `0`. Cut space by all planes `l_0 = 4n + 2` and `l_m = 4n` for `m = 1, 2, 3` and all integers `n`. In one piece write `l_0 = 4n_0 - 2 + 4t_0` and `l_m = 4n_m + 4t_m` with all `t` between `0` and `1`. Then `t_0 + t_1 + t_2 + t_3` is `1/2`, `3/2`, `5/2` or `7/2`; the first and the last give a tetrahedron, the two others a truncated tetrahedron. In each plane the other three families cut out lines, and the pieces are triangles and hexagons. Where three planes meet, the point lies in the middle between two planes of the fourth family, so the packing is symmetric under the point reflection at each corner. This gives the following facts.
```

**P5.** Section 5 should say that the motion can start at the usual sponge.

Old:
```
Fix `b_1`, and a plane `E` through `0` that does not contain `b_1`.
```
New:
```
Fix `b_1`, and a plane `E` through `0` that does not contain `b_1`, but contains `b_2` and `b_3`; for the usual sponge this is the plane at right angles to `b_1`.
```

## What I did not check

- The scripts were not run. Section 8 of P is still empty, as announced, and I did not count this.
- The literature: the years, titles and the content of the works in the table, and the sentence about web searches. I made no search.
- The links and the place of the picture on the site, and the other page file in the same folder, which was not on my list.
- P1, P2 and P4 are my own text. Somebody else should read them once before they go in.

## Second look

**What I compared.** I read both files again in full and compared all fifteen pairs with the text: S1 to S10 and P1 to P5 are in, word for word, each once. The prover reports that they checked P1, P2 and P4 by hand. The two other changes in S are the new line in the table and the sentence about the searches. I did not check these two: I know neither the thesis nor the two papers named there, and I made no search.

**P4 in its place.** It fits in front of the facts (i) to (iii), and they follow from it. The map from `(x, y, z)` to `(l_0, l_1, l_2, l_3)` keeps all proportions, so the pieces are regular. In a plane, two lines of edges cross at each corner, with the angles `60°, 120°, 60°, 120°`: two triangles and two hexagons. This and the point reflection give (i). Each edge lies in two planes, with one triangle and one hexagon in each: this gives (ii). A line in which two planes meet consists of edges only, and the lines of a plane cross each other: this gives (iii). The length `√2` is used only in these coordinates; afterwards the edges have the length `1` again, and the facts do not depend on it.

**Does S say more than is proved?** In one place, which I missed the first time. Theorem 1, part 4, says that each small motion of one corner extends to the whole "in one way". P proves this among open foldings. But S defines a motion through any foldings, and the sponge has infinitely many holes, so one has to exclude that holes far away shut at once and give new freedoms there. This is the same gap as the one that P1 closes for `{6,4|4}`. The sentence in S is true; I derived the missing step, and it is P6. S needs no change. I found no other such sentence.

**P6 (necessary; open at the second look, made since).**

Old:
```
and by part 1 the position of the corner is that of exactly one position of the endless sponge near the usual one.
```
New:
```
and by part 1 the position of the corner is that of exactly one position of the endless sponge near the usual one. The whole sponge can follow a motion of the corner from the usual position in this way only, even if holes may be shut: take any finite block of at least `4 × 4 × 4` cubes with the corner in its middle. As long as all holes in the block are open, Lemmas 2 and 3 hold inside the block, and all signs stay `+` as in part 2. So the sides of each hole in the block are two of the vectors `b_1, b_2, b_3` of the corner, or two of its vectors `a_1, a_2, a_3`. If a hole in the block were shut for a first time, its sides would be parallel at this time. This is impossible as long as `b_1, b_2, b_3` are independent, as we saw for `F`. So no hole of the sponge is ever shut in such a motion.
```

**The test.** Section 8 of P was still empty (it held only the placeholder) when I looked. So my verdict is about the statements and the proof, not about the test. The scripts were again not run.

**Verdict after the second look.** The first line stays as it is because of P6 alone. With P6 in the text nothing is open in my judgement.

## Third look

**What I read.** Both files in full. P6 is in, word for word, so it is no longer open. New for me were in S the question, the answer, the table, Theorem 0 and the end of "In plain words", and in P Section 8. Section 9 (the test) held only the placeholder when I looked, so my verdict is not about the test. The scripts were not run. I did not check the two new lines in the table of sources.

**Theorem 0, part 1: true, and the proof is right.** I derived it in this way. Take away the corners of the surface. Each closed way then crosses edges only, and it has a product of motions, which does not change when the way is moved, because crossing an edge and going back gives the identity. If one puts the corners back, exactly the small ways around corners become trivial; if one then fills the holes, exactly the ways along the holes. At the end every way is trivial. So these ways, with their conjugates, generate everything. "Two sides" is needed for the words "one side up", for the angle of a hinge between `0°` and `360°`, and for a walk that stays on one side of a hole. "Finitely many tiles at each corner" is needed so that a small way around a corner exists. Nothing else about the tiles is used. The proof does not say, however, what a hole is on a general surface, or why the three sponges are of this kind (P7).

**Theorem 0, part 2: true, but for the squares the proof shows less than the statement (P8).** The statement is about every motion of a corner, the proof about small ones only.

**Facts (a), (b), (c): right.** (a) The products of `v_2` and `v_4` with `v_1 + v_3` are `-1`, so their projection to the plane of `v_1, v_3` has the length `1/(2 cos(θ/2))`, and the formula follows. In the usual position it says `2 · 1/2 = 1`. (b) `cos² 120° = 1/4` and `sin² 120° = 3/4`; the same two hexagons meet along the whole edge, so the hinge has the same angle at both ends, and it determines first `φ` and then `θ`. (c) The difference of the two sums of squares is `|P_0 - P_1 + P_2 - P_3|²`; I multiplied it out. The last step is right: near the usual position the facts hold at all seven corners at once, so the set of times is open; it is closed because the shape changes continuously. For the triangular holes the six triangles at a corner have only edges of tiles that are present, so that part is right, too.

**A stronger fact.** For `{6,4|4}` already one hole with the tiles at its four corners is stiff. The proof is in P9. I also checked it with Section 6: the eight hexagons at one hole belong to the points `α(i-1), α(i), β(j-1), β(j), γ(k-1), γ(k)`, and all twelve distances between points of different rows occur. So these six points are already the regular octahedron. For this reason the second line of the table is not true as it stands: the angles of a hole cannot become smaller than `90°`, they cannot change at all.

**The table in S.** Line 1 is right as long as no hole is shut. Line 2 has to be changed (S11). Line 3 is right for motions; other foldings have folded corners. So the table needs a word about what it describes (S12).

**The sentence about two mouths** is right as an argument: if one hole gets narrower, the other gets wider, and none can get wider. But a reader may think that one hole alone could get narrower, and it cannot. S14 is a proposal.

**A correction to my own first review.** Under S6 I wrote that a square hole of `{6,4|4}` "gives no condition at all". That was wrong in the sense of Theorem 0. The four edges of the hole close by themselves only after one knows that the four hexagons along the hole fit together, and this is a condition, even the decisive one. The new text in S is right to say that the holes decide.

### Necessary corrections

**S11.** See above; the reason is P9.

Old:
```
all four are equal, and they can only become smaller than `90°` | two; if one becomes smaller, the other becomes larger. So neither can move
```
New:
```
always `90°` | two; each of them alone, with the tiles at its corners, holds the corner fast
```

**S12.** Without this the lines of the table are false for foldings with shut holes and for fans.

Old:
```
In the three sponges it is enough to look at the holes that meet at one corner.
```
New:
```
In the three sponges it is enough to look at the holes that meet at one corner. The table describes motions that start at the usual position, as long as no hole is shut.
```

**P7.** S uses part 1 for the three sponges and for surfaces with any holes.

Old:
```
*Part 1.* The *ring along a hole* consists of the tiles
```
New:
```
*Part 1.* Here a hole may be any closed ring of edges, and to fill it means to put in a disc. The three sponges are of this kind: their tiles and their holes together are all faces of a packing of space with solids, so every closed way can be shrunk to a point. The *ring along a hole* consists of the tiles
```

**P8.** The proof for squares has to cover every motion of a corner.

Old:
```
By part 4 of Theorem 1 the sponge can follow each small motion of a corner.
```
New:
```
The sponge can follow every motion of a corner, not only a small one. Let `a_1, a_2, a_3, b_1, b_2, b_3` be the arrows of the six edges at the corner, so `<a_m, b_n> = 0` for `m ≠ n` at all times. Give every odd layer of direction `m` the arrow `a_m` and every even layer the arrow `b_m`. Then the sum of the three curves in Section 3 is a folding at each time, because every wall is a square with sides `a_m` and `b_n`, `m ≠ n`.
```

**P9.** The proof for S11.

Old:
```
So already two square holes with a common corner, with the tiles at their seven corners, are stiff.
```
New:
```
*One hole is enough.* Already one square hole with the tiles at its four corners is stiff. Let `v_1` be the edge from `P_0` to `P_1` and `v_3` the edge from `P_0` to `P_3`. Let `A` and `B` be the two hexagons at the edge `v_1`, `A` with `v_2` and `B` with `v_4`. By (a) `v_2 + v_4` is a multiple of `v_1 + v_3`, and the factor is negative, because the products of `v_2` and `v_4` with `v_1 + v_3` are `-1`. So, seen from the line `P_0P_1`, the direction in the middle between `A` and `B` is opposite to the direction of `P_3`. The same two hexagons meet the hole at `P_1`, so the direction in the middle between them is also opposite to the direction of `P_2`. So `P_2` and `P_3` lie in one plane with `P_0` and `P_1`, on the same side of the line `P_0P_1`. By (b) the angles at `P_0` and `P_1` are equal, so the distance of `P_2` and `P_3` is `|1 - 2 cos θ|`. It has to be `1`, so near the usual position `θ = 90°`, and by (a) `φ = 90°`. By (b) this holds at all four corners of the hole. As above, the times at which these corners have the usual shape form a closed and open set, so the corners keep their shape all the time.
```

### Suggestions

**S13.** "Can go on to the next one" is hard to understand.

Old:
```
six; each corner can go on to the next one
```
New:
```
six; they pass each motion of the corner on to the next corners
```

**S14.** The stronger fact in plain words. The present text may also stay.

Old:
```
In the sponge of hexagons with square holes two holes meet at each corner like two mouths: if one gets narrower, the other has to get wider. But no hole can get wider, because a ring of four equal sticks with four equal angles is widest when it is a flat square.
```
New:
```
In the sponge of hexagons with square holes two hexagons meet at each side of a hole, and they lean away from the hole evenly, one to the front and one to the back. This keeps the hole flat, and it makes its four angles equal. A flat ring of four equal sticks with four equal angles is a square, so the hole cannot change.
```

**S15.** With P8 more is true than S says.

Old:
```
In the sponge of squares they can follow each small motion.
```
New:
```
In the sponge of squares they can follow every motion.
```

**P10.** This closes the "if" for the two sponges of hexagons in one sentence.

Old:
```
For the converse we go through the three sponges.
```
New:
```
For the converse we go through the three sponges. If a corner keeps its shape, the whole sponge can follow it as one rigid body; so for the hexagons it is enough to show that the corner keeps its shape if the tiles named in the statement follow.
```

**Verdict after the third look.** The first line stays as it is, because S11, S12 and P7 to P9 are open. Theorem 0 is true as stated, and nothing in Theorems 1 to 5 is open. P7 to P9 are my own text and should be read by hand before they go in.

## Fourth look

**What I compared.** I read both files again in full. S11 to S15, P7, P8 and P10 are in, word for word, each once. P9 is in as the new step (c) of Section 8, with small changes of wording, and the argument with two holes is gone. The prover reports that they checked P7, P8 and P9 by hand.

**The part "Hexagons with square holes" of Section 8, as it stands now.** It is complete. (a) gives that `v_2 + v_4` is a multiple of `v_1 + v_3`. (b) gives equal angles at all four corners, because the hinge at an edge of the hole is the same at both ends. (c) gives that the hole is flat, with `P_2` and `P_3` on the same side of the line `P_0P_1`. So the distance of `P_2` and `P_3` is `|1 - 2 cos θ|`. It is `1` only for `cos θ = 0` or `cos θ = 1`, and the second is far from the usual position. The last step needs only the four corners of one hole, which are finitely many, so the set of times is open; it is closed because the shape changes continuously. The old argument with two holes is not needed for anything else in P or S.

**S against P.** They agree everywhere: the table in S, both parts of Theorem 0 and the plain words say what Section 8 proves. "Every motion" in Theorem 0 and "each small motion ... in one way" in Theorem 1 do not contradict each other: the first is about following at all, the second about following in only one way. I found no sentence in S that says more than is proved.

**Section 9 against the printed output of the script.** I compared text with text; I did not run the script. The output ends with exit code 0, its parts come in the order of the script, and it was written after the last change of the script. All numbers in Section 9 agree with it:

- 290 triples, largest error `1.0e-13`, quotients of volumes from `0.275` to `18.82` (in the text `18.8`), smallest quotient of distances `0.2133` (in the text "at least `0.21`");
- 512 hexagons, 3072 edges, no exception, and 51 solutions, all regular octahedra;
- 1024 hexagons, 85 corners, the facts hold, four of eight combinations, error of the fans `4.0e-15`;
- 3, 1 and 3 freedoms for one corner;
- for one and two periods 3 freedoms for the squares and 0 for both sponges of hexagons, each at the usual position and after three attempts to move away from it.

The numbers that are not printed (300 and 400 random starts, 40 pairs of points, twelve fans) I compared with the script; 300 is not mentioned in the text, the others agree. Since my first reading one line of the script has changed: it writes the sign of a layer in another way, with the same value. The test says nothing against the theorems, and it is rightly called a check for slips and not a part of the proof.

**Three suggestions about the wording of Section 9.** They do not concern the theorems or the proof.

**P11.** The script counts the sides of each hexagon, so an edge that belongs to two of the hexagons is counted twice.

Old:
```
all 3072 edges lie in columns as in Section 6 and have the arrows given there.
```
New:
```
all 3072 sides of these hexagons lie in columns as in Section 6 and have the arrows given there.
```

**P12.** The script counts angles of `60°`. A flat star of six edges would pass this test, too. That there are really two tetrahedra is proved in Section 7.

Old:
```
each of 85 corners has six edges in opposite pairs that form two tetrahedra, and each edge there belongs to two hexagons.
```
New:
```
each of 85 corners has six edges in opposite pairs, each of them has the angle `60°` with exactly two others, as it must be for two tetrahedra, and each edge there belongs to two hexagons.
```

**P13.** The list is not complete; for example, it is also not tested that two planes meet in a line of edges.

Old:
```
Not tested: foldings that do not repeat,
```
New:
```
Not tested, among other things: foldings that do not repeat,
```

**Not checked.** The literature in the table of sources and the sentence about the searches, the links, and the place of the picture on the site. The scripts were read, not run.

**Verdict after the fourth look.** Theorems 0 to 5 are true as stated, and the proof is complete. Nothing necessary is open.
