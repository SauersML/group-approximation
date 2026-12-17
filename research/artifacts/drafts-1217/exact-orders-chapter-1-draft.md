# Exact orders, chapter 1. A map cut along two lines, irregular places, and the cost of moving a source
**Status, 17 December 2026: a written proof, final acceptance still missing.** Chapter 1 of 4 for the open question `shortest-routes-in-proximity-networks-have-kpz-exponents`. Two readers, AI agents who did not write it, have read every line of an earlier version independently. Both found the same misstated condition (chapter 3, (2.2)). One estimate was written for the line through the two ends instead of the segment between them (chapter 3, Corollary 5.2); one reader pointed it out, the other had missed it. The rest were small inaccuracies. All this is corrected here. The proofs of `mu > 1` and of the power lower bound (chapter 2, Section 7) were added afterwards. Until both readers have accepted this version, it proves nothing for this graph.

Goal of the four chapters: for the networks below, `c r^(1/3) <= sd(D_r) <= C r^(1/3)` and the wandering has order `r^(2/3)`, without
logarithms and with all proofs written out here. Outside input: Theorem 1 of Part 1 (`proximity-network-routes-are-at-most-linear`, with its proof), standard probability.
The plan (two sources, contacts, a recursion for their number) is that of `growth.tex` in github.com/scottnarmstrong/FPP-fluctuations. What this chapter adds
is a way to measure the irregularity of the network at each place separately, so that no scale depends on `n`.

`C, c > 0` depend only on the type of network; `a_0` is a large such constant. Scales `a, h, R` are powers of 2 and `>= a_0`. `B(x,r)` is the open disc.

## 1. Networks

`w` is a Poisson process of rate 1 in the plane. `G = G(w)` is one of the following graphs on `w`.

* *Template graphs.* `A(x,y)` is a convex open set, given by one symmetric shape through similarities, with `disc(x,y) ⊂ A(x,y) ⊂ lune(x,y)`; here `disc(x,y)` has the diameter `xy`. `xy` is
  an edge if `A(x,y)` holds no point of `w`. (Gabriel graph, relative neighbourhood graph RNG, beta-skeletons with `1 <= beta <= 2`.)
* *Delaunay.* `xy` is an edge if some open disc with `x, y` on its boundary holds no point of `w`.

Almost surely `RNG ⊂ G ⊂` Delaunay, and edges, drawn as segments, meet only in common ends. We use one consequence of emptiness.

**(1.1)** *Let `u` be a point of an edge `xy` with `|u-x|, |u-y| >= t`. Then some disc of radius `t/2`, with centre at distance `<= t/2` from `u`, holds no point of `w`.*

For a template graph `B(u,t) ⊂ disc(x,y)`. For Delaunay the empty disc contains one of the two half discs over `xy`, hence the half disc of radius `t` around `u` on that side, and this contains a disc of radius `t/2` that touches `xy` in `u`. QED

`mu` is the limit of the mean length of the shortest route between the vertices nearest to `0` and `r e_1`, divided by `r`; `1 <= mu < infinity`. **The cost of a road is its length divided by `mu`.** Put `m = 1/mu`. `T(x,y)` is the smallest cost of a
route from `x*` to `y*`, the vertices nearest to `x` and `y`. Theorem 1 of Part 1 reads

    P( T(x,y) > K(|x-y| + t) ) <= C exp(-ct)      (t >= 1),      K >= 1.                                       (1.2)

*Cells* are the unit squares `[i,i+1) x [j,j+1)`, `i, j` integers; `x_q` is the centre of the cell `q`.

## 2. How far one has to look

For a cell `q` let `s(q)` be the least integer `s >= 10` such that every square of the grid `x_q + s Z^2` that meets `B(x_q, 20 s)` holds a point of `w`. Put `rho(q) = 22 s(q)`.

**Lemma 2.1.** (a) Every edge that meets `q` lies in `B(x_q, 7 s(q))`. (b) The set of edges that meet `q` is determined by `w` in `B(x_q, rho(q))`, and the event `rho(q) <= r` by `w` in `B(x_q, r)`. (c) `P(rho(q) > r) <= C exp(-c r^2)`. (d) If `w` is
moved by an integer vector, all this moves along.

*Proof.* `s = s(q)`. (a) Let `z` be a point of the edge in `q`, `v` an end, and suppose `|z-v| >= 6s`. The point `u` of the edge at distance `3s` from `z` towards `v` has distance `>= 3s` from both ends. By (1.1) an empty disc of radius `1.5 s` has its centre within
`4.5 s + 1` of `x_q`. It contains the grid square of its centre, since `sqrt2 s < 1.5 s`; but this square holds a point.

(b) The squares that meet `B(x_q,20s)` lie in `B(x_q,22s)`; so `rho(q) <= r` is decided as stated, and a second configuration that agrees with `w` in `B(x_q,rho(q))` has the same `s(q)`. *Template graphs:* by (a) only pairs in `B(x_q,7s)` matter, and their lunes lie in `B(x_q,21s)`. *Delaunay:* let `D` be an empty open disc with centre `o` and radius
`r`, whose closure contains a point `z` of `q`. If `|z-o| >= 3s`, the convex hull of `z` and `D` contains a disc of radius `3s` around the point at distance `3s` from `z` on `zo`. If `|z-o| < 3s` and `r >= 6s`, then `B(o,3s) ⊂ D`. In both cases `D` contains an occupied grid square as in (a). So `|z-o| < 3s`, `r < 6s`, and `D` lies in `B(x_q, 10 s)`. Hence
the empty discs that matter are decided there. (c) At most `C` squares, each empty with probability `exp(-s^2)`. (d) The grids are centred at `x_q`. QED

## 3. Good squares

Let `Q` be a square of side `L >= C` with centre `z`, `tQ` the square with side `tL` and the same centre, `s = L^(1/10)`. `Q` is *good* if (i) every square of the grid `z + s Z^2` that meets `9Q` holds a point of `w`; (ii) there is no *descending path* `x_0, x_1, ..., x_k` of different points of `w`, with `x_0 in 4Q` and `3s >= |x_0 x_1| > |x_1 x_2| > ...`, that
leaves `B(x_0, L/4)` for the first time with `x_k`; (iii) `#w(9Q) <= L^3`.

**Lemma 3.1.** Goodness is decided by `w` in `10Q`, `P(Q not good) <= C exp(-c L^(1/5))`, and if `Q` is good, any two points of `w` in `3Q` are joined in `RNG ⊂ G` by a route in `4Q` of cost `<= L^4`.

*Proof.* (i) fails with probability `<= C (L/s)^2 exp(-s^2)`, (iii) with probability `<= exp(-L^2)`. A path as in (ii) has `k >= L/(12s)`; shorten it to `k = ceil(L/(12 s))` steps. By the Mecke formula the expected number of these is at most `16 L^2 (9 pi s^2)^k / k!`, because the lengths decrease. This is `<= C L^2 (C L^(1/5) / L^(9/10))^k <= exp(-c L^(9/10))`.

Let `Q` be good and `u, v in 3Q` points of `w`. The grid squares met by the segment `uv` hold points, so `u` and `v` are linked by steps `<= sqrt5 s` near this segment (at a corner of the grid take one more square). A pair `xy` that is not an edge of RNG has a point `p` of `w` in its lune; replace it by the shorter pairs `xp, py`, and repeat. Every pair that arises ends a sequence of pairs
`e_0, e_1, ..., e_j`, each shorter than the one before and with a common point. We claim that `e_j` lies within `L/4 + 3s` of `e_0`. Let `i_1` be the largest index `i` for which `e_i` meets `e_0`, `i_2` the largest for which `e_i` meets `e_(i_1)`, and so on. By the choice of `i_l`, the pair `e_(i_(l+1))` has no point of `e_(i_(l-1))`. So consecutive chosen pairs share exactly one point, which
is the new one, and the chosen pairs are the steps of a path with decreasing steps through different points. By (ii) it stays within `L/4` of its start. So everything happens in `4Q`, the process ends since there are finitely many pairs, and the result contains a route with at most `L^3` edges of length `<= 3s`. QED

## 4. Rings and fences

For a point `p` and `a >= a_0` put `L = a/400`. **`O_a(p)`** is the event that all squares of the grid `p + L Z^2` which meet the ring `1.1 a <= |x-p| <= 3.9 a` are good, and `w` has at most `a^(5/2)` points in the ring `a < |x-p| < 4a`. (So the rings for `a` and `2a` overlap.)

`O_a(p)` depends only on `w` in the ring `a < |x-p| < 4a`, and `P(O_a(p)^c) <= C exp(-c a^(1/5))`.

**Lemma 4.1.** Let `O_a(p)` hold.

1. *Short edges.* Every edge that meets the ring `1.15 a <= |x-p| <= 1.85 a` is shorter than `a/100`. So an edge with an end in `B(p, 1.2 a)` lies in `B(p, 1.25 a)`.
2. *The inside is not seen outside.* Let `w'` agree with `w` outside `B(p,a)`. Then `O_a(p)` holds for `w'`, and `G(w)` and `G(w')` have the same edges among those without end in `B(p,1.2 a)`.
3. *Fence.* `G` contains a simple closed path `Pi` in the ring `1.45 a < |x-p| < 1.55 a`, around `p`, of cost `<= a^4`. It is the same for `w` and `w'`.
4. *Way out.* Every vertex inside `Pi` is joined to `Pi` by a route of `G` inside `Pi`.

*Proof.* Put `s = L^(1/10)`. All small grid squares near the ring are occupied. (1) If a point `u` of an edge in `1.1a <= |u-p| <= 1.9a` had distance `>= 3s` from both ends, (1.1) would give an empty disc of radius `1.5s` that contains an occupied square. So a point `u` of the smaller ring is within `3s` of an end; if the edge were longer than `6s`, the point at
distance `3s` from this end would contradict what we just said.

(2) Let `|x-p|, |y-p| >= 1.2 a`. *Template graphs.* If `A(x,y)` does not meet `B(p,a)`, the points in this disc do not matter. Let `p' in A(x,y) ∩ B(p,a)`. We show that `A(x,y)` holds a point of `w` in the ring, so that `xy` is an edge neither for `w` nor for `w'`. Let `d = |xy|`; as `p'` is in the lune, `d > |x-p'| > a/5`. Let `u` be the point of the segment `xp'` with
`|u-p| = 1.15 a`, `n` the midpoint of `xy`, and `t = a/50`. Since `u` is in the closure of the lune, `|u-n| < d`. If `|u-n| >= t`, the convex hull of `u` and `disc(x,y)` contains the disc of radius `(d/2) t/|u-n| > t/2` around the point at distance `t` from `u` on `un`. If `|u-n| < t`, take `B(n,t/2)`. So `A(x,y)` contains a disc of radius `a/100` with centre in the ring `1.1a <= |x-p| <= 1.2a`,
and this contains an occupied grid square. *Delaunay.* In the same way every open disc with `x, y` on its boundary that meets `B(p,a)` holds a point of `w` in the ring: its radius is `> a/10`, and the hull of `u` and the disc contains a disc of radius `t` near `u`. So only discs that do not meet `B(p,a)` can be witnesses.

(3) The circle `|x-p| = 1.5 a` runs through a cyclic chain of at most `C` squares of side `L`, neighbours touching each other. Choose a point of `w` in each, and join neighbours by Lemma 3.1. The closed path stays within `4L` of the circle and winds once around `p`; it contains a simple closed path around `p`. All this is decided in the ring.

(4) Let `x` be inside, and `Z` the set of vertices joined to `x` by routes inside `Pi`; suppose it has no vertex on `Pi`. `Z` is finite. Let `bz`, `z in Z`, `b in w \ Z`, be a pair of smallest length. A point of `w` in its lune would give a shorter pair of this kind. So `bz` is an edge of RNG, hence of `G`. It does not cross `Pi`, so `b` is on `Pi` or inside, and `b in Z`; contradiction. QED

## 5. The irregularity at a cell

For a cell `q` let `In_a(q)` be the event that `rho(q) <= a` and `#w(B(x_q,a)) <= a^(5/2)`, and `Out_a(q)` the event that `O_(a')(x_q)` holds for all `a' >= a` (powers of 2). Let **`I(q)`** be the least `a` for which both hold. If both hold for `a`, they hold for `2a`. Hence

    { I(q) <= a } = In_a(q) ∩ Out_a(q),   In_a depends on w in B(x_q,a), Out_a on w outside,                    (5.1)
    P( I(q) > a ) <= C exp(-c a^(1/5)),    P( In_a(q) ) >= 1/2.

If `I(q) = 2a`, then `O_a(x_q)` or `In_a(q)` fails, and this is decided by `w` in `B(x_q, 4a)`.

**(5.2)** *If `I(q) <= a`, then `rho(q') <= C max(a, |x_q - x_(q')|^(1/10))` for all cells `q'`.* Let `t = |x_q-x_(q')|`. If `t >= 2a`, then `q'` lies in a ring `1.2a' <= |x-x_q| <= 3.8a'` with `a' >= a`, and around `q'` every square of side `3(a'/400)^(1/10)` contains a small square of a good square, hence a point. If `t < 2a`, every square of side `8a+1` at distance `<= 200a` from `q'` contains a good square of one of the
rings, because the rings overlap and cover everything outside `B(x_q,1.1a)`.

## 6. The map cut along two lines

`S = [0,n] x R`, `n` a positive integer, `n >= a_0`. The faces are the lines `x_1 = 0` and `x_1 = n`. The cells of the last column of `S` are taken closed on the right, so that the right face belongs to them. **The cut map** `M_n` is the part of `G` in `S` together with the two faces, which are roads as well. The points where edges cross the faces become crossings of the map. Moving along a face costs `K` per unit length, `K` from (1.2). `d(x,y)` is the smallest cost of
a route in `M_n` between `x, y in M_n`. Then

    m|x-y| <= d(x,y),      d((0,y),(0,y')) <= K|y-y'|   (always).                                              (6.1)

`M_n` is a planar map: **two routes that cross have a common point of the map.** It is connected, since a route of `G` that leaves `S` through a face comes back through the same face or not at all. Its law is invariant under vertical shifts.

**Lemma 6.1.** Let `q` be a cell in `S` with `I(q) <= a`. There is a connected set `Phi = Phi_a(q)` of roads of `M_n` in `B(x_q, 1.55 a)`, of total cost `<= a^5/10`, such that every route in `M_n` from `B(x_q,1.45a)` to the outside of `B(x_q, 1.55a)` meets `Phi`. Every point of `M_n` in `B(x_q, 1.45a)` is joined to `Phi` in `B(x_q,1.55a)` at a cost `<= a^5/10`. If `B(x_q,1.4a)` contains a point of a face, `Phi`
contains a point of this face. If `w` is changed inside `B(x_q,a)`, then `Phi` and the part of `M_n` outside `B(x_q,1.25 a)` stay as they are.

*Proof.* Replace every piece of `Pi` outside `S` by the segment of the face between its ends. This gives a closed path `Phi` in `M_n`. A piece with ends `z, z'` costs at least `m|z-z'|`, the segment `K|z-z'|`; so the cost of `Phi` is `<= mu K a^4`. A route in `S` from inside to outside meets `Pi ∩ S ⊂ Phi`. A face that has a point inside `Pi` crosses `Pi`. A point of `M_n` inside is on an edge or on a face.
From an edge go to one of its ends, or to `Phi` or to a face, whatever comes first; from a vertex take the route of Lemma 4.1(4) until it meets `Phi` or a face; it has at most `2a^(5/2)` edges of length `<= 3.1a`. On a face go straight to `Pi`. QED

We call the points of `M_n` inside `Pi` the *inside* of `Phi`.

**Lemma 6.2 (connections).** There is `K_2` such that for cells `q, q'` in `S` and `h >= a_0^5`: with probability `>= 1 - C exp(-c h^(1/25))`, `d(u,u') <= K_2 (|x_q - x_(q')| + h)` for all `u in M_n ∩ q`, `u' in M_n ∩ q'`.

*Proof.* Let `a` be the largest power of 2 with `a^5 <= h`. Let `I(q), I(q') <= a` and `T(x_q,x_(q')) <= K(|x_q-x_(q')| + h)`. If `q'` lies inside the fence of `q`, use this fence. Otherwise take the route of `G` from `x_q*` to `x_(q')*`. Its vertices `x_q*`, `x_(q')*` are inside the fences `Pi, Pi'`, because `rho(q), rho(q') <= a`. Let `J` be the part of the route between its last
point on `Pi` and the next point on `Pi'` (if `Pi` and `Pi'` meet, a point of both). Replace pieces of `J` outside `S` by pieces of the faces; this multiplies the cost by at most `mu K`. If an end of `J` is outside `S`, go from the face along the face to `Phi` or `Phi'`: the way has length at most `4a` plus the length of the piece of `J` outside. So `Phi` and `Phi'` are joined at a cost `<= C(T + a)`. Add the ways to the fences from `u` and `u'`. If the whole of `J` is outside `S`, both fences meet the
same face, and the way along the face does it. QED

## 7. Two sources and contacts

`o_j = (0,j)` for integers `j`. Fix `a < b`, integers, and a real `c`. For `x in M_n`

    A(x) = d(o_a,x),  B(x) = d(o_b,x),  D = min(A, B + c),  V(x) = cost from x to the right face,
    F(j) = V(o_j),    U = min(F(a), F(b) + c) = min over x of (D + V)(x).

`x` has *type A* if `A(x) < B(x) + c`, *type B* if `B(x) + c < A(x)`. All points of a shortest route from `o_a` to a point of type A have type A; the same for B. By (6.1)

    |A - B| <= d(o_a,o_b) <= K|a-b|,        |F(a) - F(b)| <= K|a-b|.                                           (7.1)

So for `|c| > K|a-b|` there is only one type.

**Contacts.** For a cell `q` in `S`, `E_q(h,c)` is the event that `I(q) <= h`; `B(x_q,h)` contains points of `M_n` of type A and of type B; and `D(x) + V(x) <= U + h^6` for some `x in M_n ∩ B(x_q,h)`. This event grows with `h`. Put

    J(h) = ∫ sum_q P( E_q(h,c) ) dc.

**Lemma 7.1 (erasing).** Let `R >= a_0`. Suppose the points of `w` outside `B(x_q,R)` admit a filling of this disc for which `E_q(R,c)` holds. Then for every filling with `In_R(q)` one of the following holds.
1. `E_q(R^7, c)`.
2. `|c + d(o_a,o_b)| <= R^7` and `|x_q - o_a| <= R^7`, or `|c - d(o_a,o_b)| <= R^7` and `|x_q - o_b| <= R^7`.

*Proof.* Let `w` have the first filling and `w'` the second, and mark by `'` what belongs to `w'`. `Out_R(q)` holds for both, so `I, I' <= R`. Both maps have the same fence `Phi = Phi_R(q)`, and they agree outside its inside. Put `e = R^5`.

*Costs.* A shortest route between two points on or outside `Phi` can go along `Phi` between its first and last point on `Phi`. If a source or the end on the right face is inside, use the way along the face to `Phi`, of cost `<= 4KR`. So `A, B, V` on and outside `Phi`, `U`, and `d(o_a,o_b)` change by at most `e/2`.

*Early points.* Let `delta = min over Phi of D`, so `|delta - delta'| <= e/2`. Let `v` be a point of type A outside `Phi` with `D(v) <= delta - e`. A route from `o_a` or `o_b` that leads to `v` with value (length, plus `c` for `o_b`) at most `D(v)` meets `Phi` in neither map, since the values on `Phi` are at least `delta` and `delta'`, both larger. So these routes are the same in both maps, and `v` has type A for `w'`. The same holds for type B.

*Type A for `w'`.* Let `y` be of type A in `B(x_q,R)` for `w`. By Lemma 6.1 `D(y) <= delta + e/5`. Take a shortest route from `o_a` to `y`; on it `D = A`, which grows from 0. If `o_a` is outside `Phi` and `0 <= delta - e`, let `v` be the point of this route with `D(v) = delta - e`. It comes before the first point on `Phi`, so it is outside and early, and of type A for `w'`. Moreover `m|v-y| <= D(y) - D(v) <= 2e`, so
`|v - x_q| <= R^6`. Otherwise `o_a` is inside `Phi`, or `D(y) - 0 <= delta + e/5 < 2e`; in both cases `|o_a - x_q| <= R^6`. For `w`, `o_a` has type A, that is, `d(o_a,o_b) + c > 0`. If also `d'(o_a,o_b) + c > 0`, then `o_a` has type A for `w'`. If not, `|c + d'(o_a,o_b)| <= e/2`, and we are in case 2.

*Type B* in the same way, with `D = c` at `o_b`; the type at `o_b` is decided by the sign of `d(o_a,o_b) - c`.

*Near the minimum.* For `x in B(x_q,R)` with `D(x) + V(x) <= U + R^6` and any `x' in Phi`: `D'(x') + V'(x') <= U' + R^6 + 3e <= U' + (R^7)^6`. QED

**Corollary 7.2.** Let `Y_q` be events with `P(Y_q | w outside B(x_q,R)) <= y`. Then `∫ sum_q P(E_q(R,c) ∩ Y_q) dc <= 2y (J(R^7) + R^22)`.

*Proof.* Let `H_q` be the event that the outside admits a filling with `E_q(R,c)`. It is decided outside, so `P(E_q ∩ Y_q) <= y P(H_q)`. Given the outside, `In_R(q)` has probability `>= 1/2`. So `P(H_q) <= 2 P(case 1) + 2 P(case 2)`. At most `C R^14` cells lie near a source, and for each of them the set of `c` in case 2 has length `<= 4R^7`. QED

## 8. The cost of moving a source by one step

**Proposition 8.1.** Let `a < b` be integers. Then

    E (F(a)-F(b))^2 - E (F(a+1)-F(b))^2  <=  C sum over R >= a_0 of  R^5 exp(-c R^(1/5)) ( J(R^7) + R^22 ).

*`J` belongs to the sources `o_a, o_b`; the constants do not depend on `n, a, b`.*

*Proof.* Let `M = K(|a-b| + 2)`. For `|c| <= M` we construct from `w` a new Poisson process `w~`, and compare `U` with `U~ = min(F~(a+1), F~(b) + c)`, formed with `w~`.

**Exploration.** We reveal the content of cells, one by one; every revealed cell gets a label, A or B. A cell `q` of `S` is *known* when all cells that meet `B(x_q, rho(q))` are revealed; by Lemma 2.1 we then know the part of `M_n` in `q`. Let `D(q)` be the smallest value of `D` on `M_n ∩ q`. At each stage take the cell `q` of `S` that is not known and has the smallest `D(q)`, with a fixed rule for ties. *We can find it:* a route
that leads to `q` with value `D(q)` runs through known cells before, because otherwise an unknown cell would have a smaller value. The route also tells the type `t` of the first point `y` in `q`. (For almost every `c` no point where a road meets the boundary of a cell has `A = B + c`.) Now reveal the cells around `q` in order of their distance until `rho(q)` is decided and all cells that meet `B(x_q,rho(q))` are revealed. All cells revealed in this
stage get the label `t`. Since `D >= m (distance to the sources) - |c|`, every cell of `S` that meets `M_n` is known after finitely many stages. Cells that are never revealed get no label.

**Copy.** Before a cell is revealed, the cell and its label are determined by what is known. Its *place* is the cell itself for label B, and the cell above it (shift by `e_2`) for label A. If the place is free, put the content there, moved accordingly; if not, throw it away. At the end fill all places that are still free with independent new contents. When a cell is revealed, its content is independent of everything known and is a Poisson process. So the contents of the places are
independent Poisson processes, one after the other: `w~` is a Poisson process. We need more:

**(8.1)** *Given `w` outside a disc `B(p,R)`, the restriction of `w~` to the cells `v` with `v, v - e_2 ⊂ B(p,R)` is a Poisson process.* Such a place is filled from `v` or `v - e_2` or by new points, and the contents of these cells are not known before they are revealed, even if everything outside the disc is given. The same argument applies.

**Copied cells.** Let `q` be a cell of `S` that meets `M_n`, and let `N(q)` be the set of cells that meet `B(x_q,rho(q))`. Suppose all cells of `N(q)` have label A and no cell of `N(q) + e_2` has label B (it may have none). Then the contents of `N(q)` are moved by `e_2`: no place in `N(q) + e_2` is taken by a cell with label B. By Lemma 2.1(d) the new map in `q + e_2` is the old map in `q`, moved by `e_2` (the faces are invariant). If all cells of `N(q)` have label B and no cell of `N(q) - e_2` has label A, the new map
in `q` is the old one. In these cases we call `q` *copied with A*, or *with B*.

**Contacts.** Take a shortest route `g` for `U` in the old map; say it starts in `o_a`, so all its points have type A. (The other case is the same without shift.) Let `q` be a cell which it visits and which is not copied with A. Then a cell in `N(q)` or `N(q) + e_2` has label B. It was revealed in the stage of a cell `q'` whose first point `y'` has type B. So `|x_q - x_(q')| <= rho(q) + rho(q') + 4`. Let `z` be the one of `q, q'` with the larger `rho`. A point
`x in q` of `g` and the point `y'` lie in `B(x_z, 2 rho(z) + 6) ⊂ B(x_z, 4 I(z))`. They have different types, and `D(x) + V(x) = U`. So `E_z(4 I(z), c)` holds. We say that `z` is *charged*. For a charged cell let `I~(z)` be the irregularity with respect to `w~`, and

    R_z = 4 max(I(z), I~(z)).

Then `q`, and `q + e_2`, lie in `B(x_z, R_z)`, and the new map has a fence `Phi_z` of scale `R_z` around `z`.

**The new route.** `g + e_2` starts in `o_(a+1)`, and it is a route of the new map wherever it is outside all these fences. We go along it as follows. When we come to a point inside or on a fence, we choose among the fences which contain this point inside or on them the one that `g + e_2` leaves last, and go along this fence to the last point of `g + e_2` on it (or to the right face, if `g + e_2` ends inside).

*This is possible.* If we come from a part outside all fences, we enter at a common point of `g + e_2` and `Phi_z`. If the starting point `o_(a+1)` is inside, go along the face to `Phi_z`. Suppose we come from a fence `Phi_(z')`, at the last point `x` of `g + e_2` on it, and `x` is inside `Phi_z`. If the two fences did not meet, `Phi_(z')` would lie inside `Phi_z`, and so would the point where we chose `z'`; but then we would have chosen `z`, which `g + e_2` leaves later. So the fences meet, and we change there.

Each fence is used at most once. With Lemma 6.1 this gives `U~ - U <= sum of R_z^5 over the charged z`.

**Expectation.** If `R_z = R > 4 a_0`, one of `I(z), I~(z)` is equal to `R/4`. So `O_(R/8)(x_z)` or `In_(R/8)(z)` fails for `w` or for `w~`. These events are decided in `B(x_z,R/2)`. Their probability, given `w` outside `B(x_z,R)`, is `<= C exp(-c R^(1/5))`, for `w~` by (8.1). Moreover `E_z(4I(z),c) ⊂ E_z(R,c)`. By Corollary 7.2

    ∫_(-M)^M (E U~ - E U) dc <= C sum_R R^5 exp(-c R^(1/5)) (J(R^7) + R^22).

**Second moments.** For `|c| <= M` formula `min(x, y+c) = x - (x-y-c)^+` gives `∫_(-M)^M U dc = 2M F(a) - (F(a)-F(b)+M)^2/2`, because `|F(a)-F(b)| <= M` by (7.1). The same holds for `U~`. All `F(j)` have the same mean, for `w` and `w~`; it is finite by Lemma 6.2. So the left side is `(E(F(a)-F(b))^2 - E(F(a+1)-F(b))^2)/2`. QED

**What is left for the upper bound:** `J(h) <= C h^C` for all `h >= h_1`, with constants that do not depend on `n, a, b`. Then `E(F(a)-F(b))^2 <= C|a-b|`.
