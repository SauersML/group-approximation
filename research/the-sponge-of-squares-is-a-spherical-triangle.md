---
rg: 2
id: the-sponge-of-squares-is-a-spherical-triangle
kind: claim
title: The endless sponge of squares folds exactly like a spherical triangle, and its two sisters are stiff
---
**The question.** Does what one corner can do extend to the whole? Take an endless surface of stiff tiles with a hinge at every edge. One corner with its tiles can usually move. Can the endless surface follow?

**The three sponges.** Coxeter and Petrie found three endless surfaces that are as regular as a cube: the same regular tile everywhere, the same number of tiles at each corner, and symmetries of the whole surface that take any corner, with an edge and a tile at it, to any other. Each of them divides space into two endless systems of tunnels, and is full of holes.

- *The sponge of squares*, `{4,6|4}`: squares, six at each corner, with square holes.
- *The sponge of hexagons with square holes*, `{6,4|4}`: hexagons, four at each corner.
- *The sponge of hexagons with triangular holes*, `{6,6|3}`: hexagons, six at each corner.

In each of them a single corner with its tiles moves freely: with three freedoms, with one, and with three.

**The answer.** In the sponge of squares, yes: one corner steers the endless whole. In the two sponges of hexagons, no: from their usual position they do not move at all. What decides is what a single hole can do.

As long as no square hole is shut, the endless sponge of squares moves with exactly three freedoms. Every position that it reaches from the usual one in this way is a triangle on a sphere: the three sides of the triangle are the openings of the tunnels on one side of the surface, its three angles are the openings of the tunnels on the other side, and the ratio in the law of sines is the ratio of the volumes on the two sides.

![The sponge of squares in three positions, each with its spherical triangle](artifacts/op-rings/the-sponge-is-a-triangle.svg)

*A small piece of the endless sponge of squares. A wall is painted red where one sees it from inside a red tunnel, and blue where one sees it from the blue side. Left: the triangle has small sides, and the red tunnels are narrow. Middle: three right angles, the usual sponge. Right: the triangle is large, and the blue tunnels are narrow.*

**What folding means.** All tiles have side `1`. A *folding* puts every tile into space as a rigid tile, and tiles with a common edge stay together along this edge. Tiles may pass through each other. A hole is a ring of three or four edges. A folding is *open* if no square hole is shut, that is, if opposite corners of a square hole are never at the same place. A motion is a continuous family of foldings.

**The reason: what a hole can do.** Fill all holes, and nothing is left around which one could walk in a circle. So the tiles fit together everywhere if they fit around each corner and around each hole. That is the first part of the next theorem, and it holds for all such surfaces. In the three sponges it is enough to look at the holes that meet at one corner. The table describes motions that start at the usual position, as long as no hole is shut.

| Sponge | One corner alone | The angles of one hole | The holes at one corner |
|---|---|---|---|
| squares, square holes | three freedoms | any angle; neighbouring corners of the hole have angles with sum `180°` | six; they pass each motion of the corner on to the next corners |
| hexagons, square holes | one freedom | always `90°` | two; each of them alone, with the tiles at its corners, holds the corner fast |
| hexagons, triangular holes | three freedoms | always `60°` | six; they hold the corner fast |

**Theorem 0 (the holes decide).**

1. *All surfaces of this kind.* Take a surface with two sides, made of rigid tiles, finitely many at each corner, and suppose that every closed way on it can be shrunk to a point after the holes are filled. Choose an angle for every hinge. There is a folding with these angles if and only if the ring of tiles around each corner closes and the ring of tiles along each hole closes.
2. *The three sponges.* Let one corner move, starting from the usual position. The endless sponge can follow if and only if the tiles at the corners of those holes that meet at this corner can follow. In the sponge of squares they can follow every motion. In the two others they can only if the corner keeps its shape.

**The sponge of squares, in coordinates.** Divide space into unit cubes `(i, j, k)`, with integers `i, j, k`. A cube is *red* if at most one of its three numbers is odd, and *blue* otherwise. The sponge consists of all squares between a red and a blue cube. A cube with three even or three odd numbers is a *room*; it has no wall at all. Every other cube is a *tunnel* between two rooms, with four walls; it runs in the direction `1`, `2` or `3` of the number that differs from the other two in being odd or even.

**Theorem 1 (all positions).** Let `b_1, b_2, b_3` be three unit vectors that do not lie in one plane, and let `a_1` be the unit vector at right angles to `b_2` and `b_3` with `<a_1, b_1> > 0`; `a_2` and `a_3` in the same way. In direction `1` let all edges of red tunnels become `a_1` and all edges of blue tunnels become `b_1`, and so on.

1. This gives an open folding of the endless sponge, and no two of its points come to the same place. So the sponge never touches itself.
2. Every motion of the usual sponge through open foldings consists of these positions, up to motions of the whole space. So the positions are given by three angles, those between the `b_i`. They form one connected piece: the inside of the "inflated tetrahedron" `1 + 2xyz > x² + y² + z²`, where `x, y, z` are the cosines of the three angles.
3. *All* open foldings, also those that no motion reaches, arise from these by signs: for each direction and each layer of cubes at right angles to it, the edges that cross this layer may all be reversed.
4. Three is also the number of freedoms of one corner with its six squares, and of one room with its six tunnels. So one corner steers the endless sponge: each small motion of one corner extends to the whole, in one way.

No repetition is assumed. That all rooms move in the same way is a result.

**Theorem 2 (the triangle).** Let `T` be the spherical triangle with corners `b_1, b_2, b_3`, let `t_i` be its angle at `b_i`, and let `s_i` be the side opposite to `b_i`, measured as an angle.

1. Every red tunnel of direction `i` has as cross section a rhombus with side `1` and angle `s_i`. Every blue tunnel of direction `i` has as cross section a rhombus with side `1` and angle `t_i`. So all hinges of the endless sponge together show only these six angles and their complements to `180°`.
2. Exchanging the two sides of the surface exchanges `T` with its polar triangle.
3. *Law of sines.* Let `V_red` and `V_blue` be the volumes of the two sides in one period, that is, in a block of `2 × 2 × 2` cubes. Then

   `sin s_1 / sin t_1 = sin s_2 / sin t_2 = sin s_3 / sin t_3 = V_red / V_blue.`

   So in every position a red tunnel has a cross section `V_red / V_blue` times as large as a blue one of the same direction, and this ratio is the same in all three directions.
4. The ratio takes all values between `0` and infinity. So one can press the tunnels of one side until almost no volume is left in them, and the other side then fills almost the whole space.

**Theorem 3 (when a hole shuts).** The condition "open" cannot be left out. From the usual sponge a motion leads to a position in which all red tunnels of one direction are pressed flat. From there each layer of these tunnels can turn by an angle of its own: endlessly many freedoms.

**Theorem 4 (hexagons with square holes).** The sponge `{6,4|4}` has exactly one open folding, the usual one, up to motions and mirror images of space. No motion leads away from it, even if holes may be shut on the way. So it is stiff, although one corner alone with its four hexagons has one freedom. (There are other foldings with shut holes, and some of them move. No motion leads to them from the usual position.)

The reason is a second sponge made of points. A folding of `{6,4|4}` is the same as three endless rows of points `α(i)`, `β(j)`, `γ(k)` in space such that any two points of different rows have the distance `1`; and no hole is shut if neighbours in a row are different. In our space only the six corners of a regular octahedron can do this. In a space of six dimensions the points of each row can move freely on a circle of their own (this is the construction of Lenz for many equal distances), and the sponge has endlessly many freedoms.

**Theorem 5 (hexagons with triangular holes).** Every folding of the sponge `{6,6|3}` arises from the usual one as follows: choose some of the parallel planes of one family that contain tiles of the sponge, and fold the whole space like a fan, by reflection at each chosen plane. These are all foldings, up to motions and mirror images of space. So there is no motion at all, although one corner alone with its six hexagons has three freedoms.

**In plain words.** Each edge of the sponge of squares belongs to one tunnel, and the four long edges of a tunnel always stay parallel. So a tunnel is an arrow. Where a tunnel ends, there is a hole, and its four edges are arrows of the four tunnels that cross there. The hole lies in a plane, and a ring of four equal sticks in a plane, if it is not shut, is a rhombus. So arrows on opposite sides are equal, and each arrow is handed on from tunnel to tunnel through the whole sponge. In the sponge of hexagons with square holes two hexagons meet at each side of a hole, and they lean away from the hole evenly, one to the front and one to the back. This keeps the hole flat, and it makes its four angles equal. A flat ring of four equal sticks with four equal angles is a square, so the hole cannot change. In the sponge with triangular holes a hole cannot change at all, because three sticks make a stiff triangle.

**What is known, and what we found here.**

| Statement | Source |
|---|---|
| The three sponges | Coxeter and Petrie, 1926; Coxeter, "Regular skew polyhedra in three and four dimensions" (1937) |
| The endless sponge of squares folds: a program that changes it by three angles | Izidor Hafner, "Flexing Petrie's Honeycombs", Wolfram Demonstrations Project, November 2012, https://demonstrations.wolfram.com/FlexingPetriesHoneycombs/ (without a proof and without a count of the freedoms) |
| A cube with six tunnels has three freedoms; so has the material that repeats it | Overvelde and others, Nature Communications 7, 10929 (2016) |
| Other endless surfaces made of rigid tiles that move, among them some whose repetition survives every motion | Miranda, "Rigidity and Flexibility of Polyhedral Structures", thesis, UCLA 2025, Chapter 3; with two periods Gaifullin and Gaifullin (2014), Glazyrin and Pak (2022) |
| Points in three circles at right angles to each other, all at distance `1` | Lenz, in work of Erdős on equal distances |
| Law of sines, polar triangle | classical |
| Tiles fit together if they fit around everything that can be filled | a standard argument with closed ways |
| Theorem 0, part 2, and Theorems 1 to 5 | [[the-sponge-of-squares-is-a-spherical-triangle-proof]] |

That the sponge of squares folds is known, and so are three parameters for it. What we did not find in earlier work: a proof that these are all open foldings, without assuming repetition; the triangle and the two volumes; and the answer for the two sponges of hexagons. We made six web searches on 2026-12-16 and read their results as excerpts only. We read Chapter 3 of the thesis named above. The work of Overvelde and others we know only from excerpts. Of Hafner's program we know the text and the controls, not the code.

**What stays open.** Which other endless surfaces of regular tiles move, and is the space of positions again a known figure? What are all foldings of the sponge of squares in which holes may be shut?
