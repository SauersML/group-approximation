---
rg: 2
id: the-sponge-of-squares-is-a-spherical-triangle-proof
kind: route
title: What one hole can do decides whether a corner steers the endless sponge
target: the-sponge-of-squares-is-a-spherical-triangle
requires: []
artifacts: [research/artifacts/op-rings/the-sponge-is-a-triangle.svg, research/artifacts/op-rings/sponge_picture.py, research/artifacts/op-rings/sponge_check.py]
---
A folding is given by the images of the corners. It puts every tile into space as a congruent tile. All tiles have side `1`. Sections 1 to 5 are about the sponge of squares, Sections 6 and 7 about the two sponges of hexagons, and Section 8 proves Theorem 0.

## 1. Tunnels and arrows

The cube `(i, j, k)` is `[i, i+1] × [j, j+1] × [k, k+1]`. It is red if at most one of `i, j, k` is odd, and blue otherwise. We describe direction `1`; the directions `2` and `3` are the same after exchanging the coordinates.

*Tunnels.* A red tunnel of direction `1` is a cube (odd, even, even), a blue one is a cube (even, odd, odd). The four neighbours of a tunnel across its long sides have the other colour, so there are four walls. Its two neighbours at the ends are rooms of the same colour. A room has only neighbours of its own colour. So each wall lies between a red tunnel and a blue tunnel, and these have different directions. All squares of the cubic lattice that are not walls lie between a room and a tunnel of the same colour; these are the holes.

*Edges.* An edge of direction `1` in the layer `i` lies in four cubes `(i, j', k')`, where `j'` takes two neighbouring values and so does `k'`. If `i` is odd, exactly one of them is red, the one with `j', k'` even, and it is a tunnel of direction `1`. If `i` is even, exactly one of them is blue, the one with `j', k'` odd, and it is a tunnel of direction `1`. In both cases exactly two walls contain the edge, and both are walls of this tunnel. So *every edge of direction `1` is a long edge of exactly one tunnel of direction `1`*.

*Arrows.* In a folding opposite sides of a wall are equal vectors. The four walls of a tunnel form a ring, so its four long edges become the same unit vector, the *arrow* of the tunnel. We write `a_1(i; j, k)` for the arrow of the red tunnel `(i, j, k)` of direction `1`, and `b_1(i; j, k)` for a blue one; the first number is always the one along the tunnel. For example, a blue tunnel of direction `2` is the cube `(i, j, k)` with `j` even and `i, k` odd, and its arrow is `b_2(j; i, k)`. A wall is a square whose sides are the arrows of its two tunnels. So

**(1)** if a red and a blue tunnel have a common wall, their arrows are at right angles.

*Holes.* Take the hole at one end of the red tunnel `(i, j, k)` of direction `1`. It has two edges of direction `2` in the layer `j`, and two of direction `3` in the layer `k`. As `j` and `k` are even, these belong to the blue tunnels around our tunnel: to `b_2(j; i, k-1)`, `b_2(j; i, k+1)`, `b_3(k; i, j-1)`, `b_3(k; i, j+1)`. It is the same at the other end. Since the ring closes up,

**(2)** `b_2(j; i, k-1) + b_3(k; i, j+1) = b_3(k; i, j-1) + b_2(j; i, k+1)`.

For a blue tunnel `(i, j, k)` of direction `1` the same holds with `a` in place of `b`.

## 2. An open hole is a rhombus

**Lemma 1.** In an open folding `b_2(j; i, k-1) = b_2(j; i, k+1)` and `b_3(k; i, j-1) = b_3(k; i, j+1)` in (2), and these two vectors are not parallel.

*Proof.* By (1) all four vectors are at right angles to `a_1(i; j, k)`. So the hole lies in a plane. Let `P_0, P_1, P_2, P_3` be its corners in order. All sides have length `1`. As the hole is open, `P_0 ≠ P_2` and `P_1 ≠ P_3`. The points `P_1` and `P_3` both have the distance `1` from `P_0` and `P_2`. In a plane there are at most two such points, and they are mirror images in the line `P_0P_2`. So `P_1 + P_3 = P_0 + P_2`, and opposite sides are equal vectors. If neighbouring sides were parallel, `P_0 = P_2` or `P_1 = P_3` would follow. ∎

**Lemma 2.** In an open folding every arrow depends only on its first number: `a_1(i; j, k) = a_1(i)`, `b_1(i; j, k) = b_1(i)`, and so on.

*Proof.* The blue tunnels of direction `3` in the layer `k` are the cubes `(i, j, k)` with `i, j` odd. By Lemma 1 for the red tunnels of direction `1`, `b_3(k; i, j-1) = b_3(k; i, j+1)` for `i` odd and `j` even. By Lemma 1 for the red tunnels of direction `2`, in the same way, `b_3(k; i-1, j) = b_3(k; i+1, j)` for `i` even and `j` odd. So `b_3` does not depend on `i` and `j`. The other cases are the same with exchanged coordinates and colours. ∎

**Lemma 3.** In an open folding there are independent unit vectors `b_1, b_2, b_3` such that `b_m(i) = ± b_m` for all `m` and all even `i`, and `a_m(i) = ± a_m` for all `m` and all odd `i`. Here `a_1` is the unit vector at right angles to `b_2` and `b_3` with `<a_1, b_1> > 0`, and so on.

*Proof.* A red tunnel of direction `m` in any layer `i` and a blue one of direction `n ≠ m` in any layer `j` have a common wall if the third coordinates are chosen well. So `a_m(i)` is at right angles to `b_n(j)` for all `m ≠ n`, all odd `i` and all even `j`. Let `b_m = b_m(0)`. By Lemma 1 any two of `b_1, b_2, b_3` are not parallel. So `a_1(i)`, at right angles to `b_2` and `b_3`, is one of two opposite vectors, for all `i`; the same holds for `a_2(i)` and `a_3(i)`. If `b_1, b_2, b_3` were in one plane, then `a_1(1), a_2(1), a_3(1)` would all be at right angles to this plane, so parallel, against Lemma 1 for the blue tunnels. So `b_1, b_2, b_3` are independent, and `a_1, a_2, a_3` are well defined, because a vector at right angles to `b_2` and `b_3` is not at right angles to `b_1`. Finally `b_1(i)` is at right angles to `a_2(1)` and `a_3(1)`, which are not parallel, and so is `b_1`. So `b_1(i) = ± b_1`. ∎

## 3. Proof of Theorem 1

*Sums of three curves.* Let `b_m` and `a_m` be as in Lemma 3, and give every layer of every direction a sign. Let `X_m : R → R^3` be the piecewise linear curve whose derivative on `[i, i+1]` is the sign of the layer `i` of direction `m` times `a_m` for `i` odd, and times `b_m` for `i` even. Put

`F(x, y, z) = X_1(x) + X_2(y) + X_3(z)`.

A wall lies between a red tunnel of one direction and a blue tunnel of another one, so `F` maps it to a square with the sides `± a_m` and `± b_n`, `m ≠ n`, which are at right angles. So `F` is a folding. The holes of the red tunnels of direction `1` become rhombi with the sides `± b_2, ± b_3`, which are not parallel. The holes of the blue tunnels become rhombi with the sides `± a_2, ± a_3`. If these were parallel, then `b_1, b_2, b_3` would all be at right angles to them, so in one plane. So `F` is open.

*Part 3.* Let `f` be an open folding. By Lemmas 2 and 3 it has the same edge vectors as one of the maps `F`. The sponge is connected along edges, so `f` and `F` differ by a translation.

*Part 1.* Let all signs be `+`, and let `F(p) = F(p')`. Going from the first coordinate of `p'` to that of `p`, let `σ_1` be the length of the way through odd layers and `τ_1` the length of the way through even layers, both counted negative if the way goes down. So `σ_1 τ_1 ≥ 0`, and `σ_1 = τ_1 = 0` only if the first coordinates are equal. The same for the other coordinates. Then

`0 = F(p) - F(p') = A + B`, with `A = σ_1 a_1 + σ_2 a_2 + σ_3 a_3` and `B = τ_1 b_1 + τ_2 b_2 + τ_3 b_3`.

As `<a_m, b_n> = 0` for `m ≠ n`, we get `<A, B> = Σ σ_m τ_m <a_m, b_m> ≥ 0`. But `B = -A`, so `<A, B> = -|A|² ≤ 0`. So `A = B = 0`. The `b_m` are independent, so all `τ_m` are `0`. Any vector at right angles to `a_1, a_2, a_3` is `0`: the `a_m` are independent, too, because `<Σ σ_m a_m, b_n> = σ_n <a_n, b_n>`. So all `σ_m` are `0`, and `p = p'`.

*Part 2.* In a motion through open foldings all arrows change continuously. By part 3 the product `<a_1(i), a_1(i')>` is always `1` or `-1`, so it stays `1` if it is `1` at the beginning, and the same holds for the other arrows. The product `<a_1(i), b_1(i')>` is never `0`, so it stays positive. In the usual sponge `a_m = b_m` are the three coordinate vectors, and all signs are `+`. So all signs stay `+`. The determinant of `b_1, b_2, b_3` stays positive. Up to a motion of space three independent unit vectors with positive determinant are given by their products `x = <b_2, b_3>`, `y = <b_3, b_1>`, `z = <b_1, b_2>`, and exactly those `x, y, z` in `[-1, 1]` occur for which the matrix of products is positive definite, that is `1 + 2xyz - x² - y² - z² > 0`. Positive definite matrices with `1` on the diagonal form a convex set. So any two positions are connected by a motion.

*Part 4.* A corner of the lattice lies in eight cubes, one for each choice of even or odd in the three coordinates. Its six edges have the arrows `a_1, a_2, a_3, b_1, b_2, b_3`, up to signs. The six squares at the corner are those with the sides `a_m, b_n`, `m ≠ n`. So a folding of these six squares is the same as six unit vectors with `<a_m, b_n> = 0` for `m ≠ n`. Near the usual position `b_1, b_2, b_3` are independent and can be chosen freely, and then the `a_m` are determined. Up to motions of space these are three angles, and by part 1 the position of the corner is that of exactly one position of the endless sponge near the usual one. The whole sponge can follow a motion of the corner from the usual position in this way only, even if holes may be shut: take any finite block of at least `4 × 4 × 4` cubes with the corner in its middle. As long as all holes in the block are open, Lemmas 2 and 3 hold inside the block, and all signs stay `+` as in part 2. So the sides of each hole in the block are two of the vectors `b_1, b_2, b_3` of the corner, or two of its vectors `a_1, a_2, a_3`. If a hole in the block were shut for a first time, its sides would be parallel at this time. This is impossible as long as `b_1, b_2, b_3` are independent, as we saw for `F`. So no hole of the sponge is ever shut in such a motion. For a room with its six tunnels, take a red one. It has twelve edges, which are arrows of blue tunnels, and near the usual position the holes to its six tunnels are open, so by Lemma 1 there are only three different ones, `b_1, b_2, b_3`. They determine the six tunnels. ∎

## 4. Proof of Theorem 2

*Part 1.* A red tunnel of direction `1` is spanned by `a_1, b_2, b_3`, where `a_1` is at right angles to the other two. So its cross section is a rhombus with the angle between `b_2` and `b_3`, which is the side `s_1` of `T`. A blue tunnel of direction `1` is spanned by `b_1, a_2, a_3`, and `b_1` is at right angles to `a_2` and `a_3`. Let the determinant of `b_1, b_2, b_3` be positive. Then `a_2` and `a_3` are the positive multiples of `b_3 × b_1` and `b_1 × b_2` of length `1`, and the angle between them is `180° - t_1`. So the rhombus has the angles `180° - t_1` and `t_1`. Every hinge is a long edge of a tunnel, and the angle there is an angle of the cross section.

*Part 2.* The triangle with the corners `a_1, a_2, a_3` is the polar triangle of `T`. The relation between the `a_m` and the `b_m` is symmetric: `b_1` is at right angles to `a_2` and `a_3`, and `<a_1, b_1> > 0`.

*Part 3.* First, `F` maps space onto space. By part 1 of Theorem 1, whose proof holds for all points of space, `F` is injective, and `F` is continuous. Also `F(q + 2e_m) = F(q) + a_m + b_m`, and the vectors `a_m + b_m` are independent, again by that proof with `σ_m = τ_m`. So `F` has a bounded distance from a linear bijection. Hence its image is closed, and it is open by Brouwer's theorem on invariance of domain. So `F` is a bijection, and the red and the blue cubes become two sets that fill space.

One period consists of `2 × 2 × 2` cubes: one red room, spanned by `b_1, b_2, b_3`; three red tunnels, with length `1` and the rhombi of part 1 as cross sections; and the same in blue. Let `[b]` and `[a]` be the volumes of the two rooms. So

`V_red = [b] + sin s_1 + sin s_2 + sin s_3`, `V_blue = [a] + sin t_1 + sin t_2 + sin t_3`.

Let `r = sin s_m / sin t_m`, the same for all `m` by the law of sines. The volume spanned by three unit vectors is `[b] = sin s_1 sin s_2 sin t_3`: the base has the area `sin s_1 · 1` with the sides `b_2, b_3`; the vector `b_1` makes the angle `s_2` with `b_3`, and the plane of `b_1, b_3` makes the angle `t_3` with the base. For the polar triangle, with the sides `180° - t_m` and the angles `180° - s_m`, this gives `[a] = sin t_1 sin t_2 sin s_3`. With `p = sin t_1 sin t_2 sin t_3` and `q = sin t_1 + sin t_2 + sin t_3` we get `[b] = r² p` and `[a] = r p`. So

`V_red = r² p + r q = r (r p + q) = r V_blue`.

*Part 4.* Take equilateral triangles with side `s` between `0` and `120°`. If `s` tends to `0`, then `t` tends to `60°`, so `r` tends to `0`. If `s` tends to `120°`, then the triangle tends to a great circle, `t` tends to `180°`, and `r` tends to infinity. In between `r` is continuous. ∎

## 5. Proof of Theorem 3

Fix `b_1`, and a plane `E` through `0` that does not contain `b_1`, but contains `b_2` and `b_3`; for the usual sponge this is the plane at right angles to `b_1`. Move `b_2` and `b_3` inside `E` to one common unit vector `b`, with positive determinant all the way. Then `a_1` does not change, because it is at right angles to `E`. The vectors `a_2` and `a_3`, positive multiples of `b_3 × b_1` and `b_1 × b_2`, tend to `n` and `-n`, where `n` is the unit vector in the direction of `b × b_1`. So the sponge moves to a limit position. In it the red tunnels of direction `1` have the cross section with the sides `b, b`: they are flat.

In this position the only conditions on the arrows `a_1(i)` are that they are at right angles to the arrows of direction `2` and `3` of blue tunnels, and these are all equal to `b`. So for every odd `i` we may turn `a_1(i)` about `b` by an angle of its own. The sum of three curves in Section 3 is still a folding, because all walls remain squares. ∎

## 6. Hexagons with square holes: proof of Theorem 4

*The sponge.* Divide space into cubes of side `2`: the cube `(i, j, k)` is `[2i, 2i+2] × [2j, 2j+2] × [2k, 2k+2]`. Let `s_i = (-1)^i`. Each cube is cut by the plane through its middle at right angles to `(s_i, s_j, s_k)` in a regular hexagon. Its corners are midpoints of edges of the cube, and in each face of the cube there is one edge of the hexagon. In neighbouring cubes the hexagons are mirror images, so they have a common edge in the common face. These hexagons are the sponge `{6,4|4}`, the walls between the truncated octahedra of the well known packing, without the square faces. Its corners are the points with integer coordinates of which one is odd, one is divisible by `4` and one is even but not divisible by `4`. Its edges have length `√2`; we divide all vectors by `√2`.

*Arrows.* Opposite edges of a hexagon lie in opposite faces of its cube. So the edges in the horizontal faces of the column of all cubes `(i, j, k)`, `k ∈ Z`, have one arrow `Z(i, j)`. In the usual position let `Z(i, j)` be `(s_i, -s_j, 0)/√2`. In the same way there are arrows `X(j, k)`, usually `(0, s_j, -s_k)/√2`, and `Y(k, i)`, usually `(-s_i, 0, s_k)/√2`. In the usual position the sum of the three arrows of a hexagon is `0`. This is a linear relation between edges of one rigid tile, so in every folding

`X(j, k) + Y(k, i) + Z(i, j) = 0` for all integers `i, j, k`.

*Three rows of points.* Put `α(i) = -Y(0, i)`, `β(j) = X(j, 0)` and `γ(k) = Y(k, 0) + α(0)`. The relation gives `Z(i, j) = α(i) - β(j)` (take `k = 0`), then `X(j, k) = -Y(k, 0) - Z(0, j) = β(j) - γ(k)`, and then `Y(k, i) = γ(k) - α(i)`. All arrows have length `1`. So any two points of different rows have the distance `1`.

Conversely three such rows give arrows whose sums in every hexagon are `0`. Three unit vectors with sum `0` have the angles `120°`, so each hexagon can be put into space with these edges. A square hole that lies in a plane `z = 2k` has its middle on a line `x = 2i, y = 2j`, and its edges have the arrows `Z(i, j), Z(i-1, j), Z(i, j-1), Z(i-1, j-1)`. Going around, the sum is `(α(i) - β(j)) - (α(i-1) - β(j)) + (α(i-1) - β(j-1)) - (α(i) - β(j-1)) = 0`. The hexagons and the square holes together are all faces of a packing of space, so every closed way on the sponge is a sum of ways around these faces, and the edges fit together. So the three rows give a folding.

*Open holes.* The opposite corners of this square hole differ by `α(i) - α(i-1)` and by `β(j) - β(j-1)`, up to signs. Such holes lie around the line `x = 2i, y = 2j` if `i` and `j` are both even or both odd: in the planes `z = 2k` for which `2k` is divisible by `4` if `i` and `j` are odd, and not divisible by `4` if `i` and `j` are even; if `i` and `j` are not both even or both odd, there is none. So for each `i` some hole gives `α(i) ≠ α(i-1)`, and an open folding is one in which neighbours in each of the three rows are different.

*The octahedron.* Now let the folding be open, in our space. Choose `α ≠ α'` in the first row. All points of the two other rows have the distance `1` from both, so they lie on a circle `K`; let `m` be its middle, which is the middle between `α` and `α'`. Choose `β ≠ β'` in the second row and `γ ≠ γ'` in the third. The points `γ, γ'` on `K` both have the distance `1` from `β`, so they are mirror images in the diameter through `β`. They are also mirror images in the diameter through `β'`. So `β'` is opposite to `β`, and in the same way `γ'` is opposite to `γ`. All four distances between them are `1`. So they form a square with side `1`, and `K` has the radius `1/√2`. Then `α` and `α'` have the distance `1/√2` from `m`, on the axis of `K`. So the six points are the corners of a regular octahedron. A point of the first row that has the distance `1` from `β, β', γ` lies on the axis of `K` at the distance `1/√2` from `m`, so it is `α` or `α'`. So each row consists of two opposite corners only. As neighbours in a row are different, the two alternate. So all distances between points of the rows are the same as in the usual position, where `α(i) = (s_i, 0, 0)/√2`, `β(j) = (0, s_j, 0)/√2`, `γ(k) = (0, 0, s_k)/√2`. Hence the arrows, and the folding, are the usual ones up to a motion or mirror image of space.

*No motion, even through shut holes.* The argument above needs only one pair of different points in each row: then these six points are the corners of a regular octahedron with edge `1`, and every other point of the rows is one of the two corners that belong to its row. Let a motion start at the usual position, and take the pairs `α(0), α(1)` and `β(0), β(1)` and `γ(0), γ(1)`. The times at which the points of each pair are different are the times at which the distance in each pair is `√2`. This set of times is open and closed, and it contains the beginning, so it contains all times. So at all times every point of the rows is at one of the two corners of its row, and as it moves continuously, it cannot change from one to the other. So all distances between points of the rows stay the same, and only the whole space moves.

*Foldings with shut holes.* Put all `α(i)` at one point `A`, all `β(j)` at one point `B` at the distance `1` from `A`, and each `γ(k)` anywhere on the circle of the points that have the distance `1` from `A` and `B`. This is a folding in which all holes are shut, and each `γ(k)` can move on its own.

In six dimensions take three circles with radius `1/√2` around `0` in three planes at right angles to each other. Points on different circles have the distance `1`. So the points of the rows may be any points of their circles.

*One corner.* The edges at a corner give four unit vectors `v_1, v_2, v_3, v_4`, and neighbours in this ring have the angle `120°`. In the usual position `v_1` and `v_3` are at right angles, and `v_2`, `v_4` are the two unit vectors that have the angle `120°` with both. If the angle between `v_1` and `v_3` changes a little, `v_2` and `v_4` follow. So there is one freedom. ∎

## 7. Hexagons with triangular holes: proof of Theorem 5

*The sponge.* Regular tetrahedra and truncated tetrahedra with edge `1` fill space face to face. The sponge `{6,6|3}` consists of the hexagons, and all triangles are holes. One can see the packing as follows, in coordinates in which the edges have the length `√2`. Let `l_0 = x + y + z`, `l_1 = x - y - z`, `l_2 = -x + y - z`, `l_3 = -x - y + z`; their sum is `0`. Cut space by all planes `l_0 = 4n + 2` and `l_m = 4n` for `m = 1, 2, 3` and all integers `n`. In one piece write `l_0 = 4n_0 - 2 + 4t_0` and `l_m = 4n_m + 4t_m` with all `t` between `0` and `1`. Then `t_0 + t_1 + t_2 + t_3` is `1/2`, `3/2`, `5/2` or `7/2`; the first and the last give a tetrahedron, the two others a truncated tetrahedron. In each plane the other three families cut out lines, and the pieces are triangles and hexagons. Where three planes meet, the point lies in the middle between two planes of the fourth family, so the packing is symmetric under the point reflection at each corner. This gives the following facts.

- (i) At each corner two tetrahedra `U` and `U'` meet, in opposite positions: if `u_1, u_2, u_3` are the edges of `U` at the corner, then `-u_1, -u_2, -u_3` are those of `U'`. For each pair `m ≠ n` one hexagon contains the edges `u_m` and `-u_n`. These are all hexagons at the corner.
- (ii) Every edge belongs to one tetrahedron and to two hexagons.
- (iii) All faces lie in four families of parallel planes, and no plane cuts a tile. In each plane the edges form a connected net. Two planes of different families meet in a line of edges.

*Tetrahedra stay rigid.* All six edges of a tetrahedron are edges of hexagons, so they keep the length `1`, and the tetrahedron stays regular.

*One corner.* In a folding let `u_1, u_2, u_3` be the images of the edges of `U`, and `v_1, v_2, v_3` those of the edges of `U'`, where in the usual position `v_m = -u_m`. We have `<u_m, u_n> = <v_m, v_n> = 1/2` and `<u_m, v_n> = -1/2` for `m ≠ n`. So `-v_1` is a unit vector whose products with `u_2` and `u_3` are `1/2`. In space there are two of them: `u_1` and its mirror image `u_1'` in the plane of `u_2, u_3`. The same for `v_2, v_3`. As `u_1 + u_1' = (2/3)(u_2 + u_3)`, a short calculation gives `<u_1', u_2'> = -7/18`, which is not `1/2`. So at most one of the three vectors is a mirror image. If it is `v_1 = -u_1'`, then `<u_1', u_2> = <u_1', u_3> = 1/2`, so all conditions hold. So a corner has exactly four positions: the *usual* one, and for each of the three planes through the corner one that is *folded* at this plane. Here the plane that belongs to `v_1 = -u_1'` is that of `u_2, u_3`: `U'` is the mirror image, in this plane, of its usual position.

*The fold runs through the whole plane.* Let `e` be an edge, and `U` its tetrahedron. Each of the two hexagons at `e` lies, in the usual position, in the plane of one face of `U` at `e`, on the other side of `e`. If this is still so in the folding, we call this hexagon *straight* at `e`, otherwise *bent*. This does not depend on the end of `e` from which we look. At a usual corner all hexagons are straight at all edges of the corner. Let the corner be folded at the plane `P` of `u_2, u_3`, so `v_1 = -u_1'`, `v_2 = -u_2`, `v_3 = -u_3`. The edges in `P` are `u_2, u_3, v_2, v_3`.

- At `u_2` the hexagon with `v_3` is in `P` and is straight. The hexagon with `v_1` is bent, because `u_1'` does not lie in the plane of `u_1, u_2`. The same at `u_3`.
- At `v_2` the hexagon with `u_3` is in `P` and is straight. The hexagon with `u_1` is bent, because `u_1` does not lie in the plane of `v_1, v_2`, which is the plane of `u_1', u_2`. The same at `v_3`.

So at an edge in `P` the hexagon in `P` is straight and the other one is bent. Now look at the other end of this edge. It is not a usual corner, since one hexagon is bent. So it is folded at one of its planes. At an edge that does not lie in this plane both hexagons are straight: at `u_1` the hexagons with `v_2 = -u_2` and `v_3 = -u_3` are, and at `v_1` those with `u_2 = -v_2` and `u_3 = -v_3`. So the edge lies in this plane, and the hexagon in this plane is straight. So the plane is `P`. By (iii) the edges in `P` form a connected net, so *all corners in `P` are folded at `P`*.

*End of the proof.* Let `M` be the set of planes at which corners are folded. Two planes of different families have a corner in common by (iii), and it cannot be folded at both. So all planes of `M` are parallel. Conversely let `M` be any set of planes of one family. Folding space like a fan, by reflection at each plane of `M` in turn, is a folding of the sponge, because each tile lies on one side of each plane of `M` or in it. It is folded exactly at the corners in planes of `M`. If two foldings have the same set `M`, then at every corner the two tetrahedra have the same position relative to each other. Every edge belongs to a tetrahedron and the sponge is connected, so the two foldings differ by a motion or mirror image of space.

*No motion.* In a motion the products `<u_1, v_1>` at every corner change continuously. But they take only two values, `-1` and `-<u_1, u_1'> = 1/3`. So they are constant, the set `M` is constant, and only the whole space moves.

*One corner without the rest.* The six edges at a corner form a ring of unit vectors in which neighbours have the angle `120°`. These are six conditions on six directions, twelve numbers. In the usual position three neighbours in the ring never lie in one plane. So the six conditions are independent: if a sum of their derivatives with factors `c_1, ..., c_6` were `0`, then for each vector `p` of the ring, with its neighbours `p'` and `p''`, the vector `c' p' + c'' p''` would be a multiple of `p`, where `c'` and `c''` are the factors of the two conditions that contain `p`; so `c' = c'' = 0`. Motions of space take away three. So there are three freedoms. ∎

## 8. What one hole can do: proof of Theorem 0

*Part 1.* Here a hole may be any closed ring of edges, and to fill it means to put in a disc. The three sponges are of this kind: their tiles and their holes together are all faces of a packing of space with solids, so every closed way can be shrunk to a point. The *ring along a hole* consists of the tiles that one meets on a walk on the surface once around the hole, close to its edges and always on the same side of them. If the rings around the corners close, it does not matter which of the two sides one takes.

Put a copy of each tile at a standard place, with one side up. A folding gives for each tile `T` a motion `g_T` of space that brings the copy to its place. If `T` and `T'` have a common edge, then `g_{T'} = g_T h`, where `h` depends only on the two tiles, the edge and the angle of the hinge; and `h` for the way back is the inverse. So for each way from tile to tile across edges we get a product of such motions `h`. A folding with the given angles exists if and only if this product is the identity for every closed way: then one can put down one tile anywhere, and all others follow. So the rings around the corners and along the holes have to close.

Conversely suppose that they do. Take the surface without its corners. A closed way in it can be moved so that it meets the edges only in single points, so it is a closed way from tile to tile, and the product does not change if the way is moved. So the product is a homomorphism from the fundamental group of the surface without its corners to the group of motions. If one puts back the corners and fills the holes, every closed way can be shrunk to a point. By the theorem of van Kampen this means that the small ways around the corners and the ways along the holes, with all their conjugates, generate the fundamental group of the surface without its corners. All of these have the product `1`. So every closed way has the product `1`. ∎

*Part 2.* If the sponge can follow, then the tiles named in the statement can follow. For the converse we go through the three sponges. If a corner keeps its shape, the whole sponge can follow it as one rigid body; so for the hexagons it is enough to show that the corner keeps its shape if the tiles named in the statement follow.

*Squares.* The sponge can follow every motion of a corner, not only a small one. Let `a_1, a_2, a_3, b_1, b_2, b_3` be the arrows of the six edges at the corner, so `<a_m, b_n> = 0` for `m ≠ n` at all times. Give every odd layer of direction `m` the arrow `a_m` and every even layer the arrow `b_m`. Then the sum of the three curves in Section 3 is a folding at each time, because every wall is a square with sides `a_m` and `b_n`, `m ≠ n`.

*Hexagons with triangular holes.* The edges of a hole have the length `1`, so its angles stay `60°`. At a corner the holes are the triangles of the tetrahedra `U` and `U'`. So `<u_m, u_n> = <v_m, v_n> = 1/2` for `m ≠ n` as in Section 7, where we saw that the corner then has only four positions and cannot move from one to another. So it keeps its shape.

*Hexagons with square holes.* Let `v_1, v_2, v_3, v_4` be the edges at a corner, in the order of the ring of the four hexagons, so neighbours have the angle `120°`. Two holes meet at the corner: one with the edges `v_1, v_3` and the angle `θ` between them, and one with the edges `v_2, v_4` and the angle `φ`. In the usual position `θ = φ = 90°`. Near the usual position we have three facts.

(a) *One wider, the other narrower:* `2 cos(θ/2) cos(φ/2) = 1`. For `v_2` and `v_4` have the product `-1/2` with both `v_1` and `v_3`. So they are at right angles to `v_1 - v_3`, and their products with `v_1 + v_3`, which has the length `2 cos(θ/2)`, are `-1`. As `v_2 ≠ v_4`, they are mirror images in the plane of `v_1` and `v_3`. So `v_2 + v_4` is a multiple of `v_1 + v_3` and has the length `1/cos(θ/2)`. This length is also `2 cos(φ/2)`.

(b) *All four angles of a hole are equal.* Let `D` be the angle of the hinge at `v_1`. In the spherical triangle `v_1, v_2, v_4` two sides are `120°` and the third is `φ`, so `cos φ = 1/4 + (3/4) cos D`. So the hinge at `v_1` determines `φ`, and by (a) it determines `θ`. Now `v_1` is an edge of the hole with the angle `θ`, and at the other end of this edge the hinge has the same angle. So the hole has the same angle `θ` there. Going around the hole we find it at all four corners.

(c) *The hole is flat.* Let `P_0, P_1, P_2, P_3` be the corners of the hole in order, `v_1` the edge from `P_0` to `P_1` and `v_3` the edge from `P_0` to `P_3`. Let `A` and `B` be the two hexagons at the edge `v_1`, `A` with `v_2` and `B` with `v_4`. By the proof of (a), `v_2 + v_4` is a multiple of `v_1 + v_3`, and the factor is negative, because the products of `v_2` and `v_4` with `v_1 + v_3` are `-1`. So, seen from the line `P_0P_1`, the direction in the middle between `A` and `B` is opposite to the direction of `P_3`. The same two hexagons meet the hole at `P_1`, so the direction in the middle between them is also opposite to the direction of `P_2`. So `P_2` and `P_3` lie in one plane with `P_0` and `P_1`, on the same side of the line `P_0P_1`.

By (b) the angles at `P_0` and `P_1` are both `θ`. So the distance of `P_2` and `P_3` is `|1 - 2 cos θ|`. It has to be `1`, so near the usual position `θ = 90°`, and by (a) `φ = 90°`. By (b) this holds at all four corners of the hole. So these corners have their usual shape.

Now let the tiles at the four corners of one hole move, starting from the usual position. The times at which these corners have the usual shape form a closed set. By what we have just seen it is open, and it contains the beginning. So the corners keep their shape all the time. In particular one square hole with the tiles at its four corners is already stiff. ∎

## 9. A test

The script `sponge_check.py` (run on 2026-12-16) tests the statements with numbers. This is a check for slips and not a part of the proof.

- *Theorems 1 and 2.* For 290 random triples `b_1, b_2, b_3` all squares of one period stay squares, the angles computed from the `a_m` are those that spherical trigonometry gives from the sides, and the three quotients of sines agree with the quotient of the volumes; the largest error is `1.0e-13`. The quotients `V_red / V_blue` go from `0.275` to `18.8`. For 40 random pairs of points of space in each case the distance after folding is at least `0.21` times the distance before.
- *Theorem 4.* For 512 hexagons of the sponge `{6,4|4}` all 3072 sides of these hexagons lie in columns as in Section 6 and have the arrows given there. An iteration from 400 random starts looked for three pairs of points with all distances between different pairs equal to `1`. In 51 cases it ended with a solution in which the points of each pair are different, and each of these is a regular octahedron with edge `1`.
- *Theorem 5.* For 1024 hexagons of the sponge `{6,6|3}` no plane of the four families cuts a tile; each of 85 corners has six edges in opposite pairs, each of them has the angle `60°` with exactly two others, as it must be for two tetrahedra, and each edge there belongs to two hexagons. Exactly four of the eight combinations of mirror images at a corner are possible. Twelve random fans keep all distances in all hexagons, up to `4.0e-15`.
- *One corner.* The ranks give 3, 1 and 3 freedoms for one corner alone.
- *Foldings that repeat.* For foldings that repeat after one or after two periods, where the periods themselves may change, the ranks give 3 freedoms for the sponge of squares and 0 for each of the two others, in the usual position and, for the sponge of squares, also in nearby positions.

Not tested, among other things: foldings that do not repeat, Theorem 3, the motions in Theorem 0, and that the edges in a plane form a connected net.
