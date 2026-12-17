---
rg: 2
id: shortest-routes-in-proximity-networks-have-kpz-proof
kind: route
title: "Irregularity measured at each place, a map cut along two paved lines, and two sources: exact orders r^(1/3) and r^(2/3) for shortest routes in planar proximity networks"
target: shortest-routes-in-proximity-networks-have-kpz-exponents
requires: [proximity-network-routes-are-at-most-linear]
---

**A published simulation disagrees (note of 17 December 2026).** For networks of this class A. P. Kartun-Giles, M. Barthelemy and C. P. Dettmann ([Phys. Rev. E 100, 032315](https://doi.org/10.1103/PhysRevE.100.032315), 2019) report about `2/5` for the standard deviation of the length, where `1/3` is proved here, and about `7/10` for the straying, where `2/3` is proved. The proof does not say how large `r` has to be, so their distances may be too short. Our own simulation, at distances up to about 2400, gives about `0.30` and `0.65`: neither the values of 2019 nor yet those of the theorem. It does not decide between `1/3` and `2/5`, and larger distances are to follow; see the claim page and [`experiments/route-simulation-1217/`](../experiments/route-simulation-1217/README.md). After these first results a third reader, who had not seen the proof before, read all of it and found no error, and no step that the simulation contradicts.

# Exact orders, chapter 1. A map cut along two lines, irregular places, and the cost of moving a source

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

*Proof.* Replace every piece of `Pi` outside `S` by the segment of the face between its ends. This gives a closed path `Phi` in `M_n`. A piece with ends `z, z'` costs at least `m|z-z'|`, the segment `K|z-z'|`; so the cost of `Phi` is `<= mu K a^4`. A route in `S` from inside to outside meets `Pi ∩ S ⊂ Phi`. A face that has a point inside `Pi` crosses `Pi`. The points of a face inside `Pi` lie on `Phi`: the outermost piece of `Pi` around such a point outside `S` has its ends on both sides of it. A point of `M_n` inside is on an edge or on a face.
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

**Lemma 7.1 (erasing).** Let `R >= a_0`. Suppose the points of `w` outside `B(x_q,R)` admit a filling of this disc for which `E_q(R,c)` holds. Then for every filling with `In_R(q)` one of the following holds, in the map with this second filling.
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

**Expectation.** For `R_z = 4 a_0` the constant `C` below is enough. If `R_z = R > 4 a_0`, one of `I(z), I~(z)` is equal to `R/4`. So `O_(R/8)(x_z)` or `In_(R/8)(z)` fails for `w` or for `w~`. These events are decided in `B(x_z,R/2)`. Their probability, given `w` outside `B(x_z,R)`, is `<= C exp(-c R^(1/5))`, for `w~` by (8.1). Moreover `E_z(4I(z),c) ⊂ E_z(R,c)`. By Corollary 7.2

    ∫_(-M)^M (E U~ - E U) dc <= C sum_R R^5 exp(-c R^(1/5)) (J(R^7) + R^22).

**Second moments.** For `|c| <= M` formula `min(x, y+c) = x - (x-y-c)^+` gives `∫_(-M)^M U dc = 2M F(a) - (F(a)-F(b)+M)^2/2`, because `|F(a)-F(b)| <= M` by (7.1). The same holds for `U~`. All `F(j)` have the same mean, for `w` and `w~`; it is finite by Lemma 6.2. So the left side is `(E(F(a)-F(b))^2 - E(F(a+1)-F(b))^2)/2`. QED

**What is left for the upper bound:** `J(h) <= C h^C` for all `h >= h_1`, with constants that do not depend on `n, a, b`. Then `E(F(a)-F(b))^2 <= C|a-b|`.

---

# Exact orders, chapter 2. Costs in the free plane and in the cut map

Notation and results of chapter 1. The arguments of Sections 2 to 6 are those of Sections 3 and 4 of `growth.tex` (github.com/scottnarmstrong/FPP-fluctuations), written out for networks; earlier sources for the single
steps are named there (Armstrong and Bou-Rabee arXiv:2610.42124, Basu, Sidoravicius and Sly arXiv:2312.14143, Howard and Newman, Newman and Piza). New here: networks instead of densities, and the faces of the cut map.

`T_s = T(0, s e_1)`. For a random variable `X`, `|X|_1 = inf{ a > 0 : E exp(|X|/a) <= 2 }`. The maximum of `N` variables of norm `<= a` has norm `<= C a log(2N)`. `E T_s >= s`, because `E T_s` is subadditive and `E T_s / s -> 1`. The law of `T(x,y)` depends on `|x-y|` only.

## 1. Local errors and local events

**(1.1)** *For cells `q, q'` and `t >= 1`, with probability `>= 1 - C e^(-ct)` we have `T(u,u') <= K(|x_q-x_(q')| + t)` for all vertices `u in q`, `u' in q'` and also for `u = x_q*`, `u' = x_(q')*`.*
In the proof of Theorem 1 in Part 1 take for `S` the squares that meet `q`, `q'` or the segment between their centres. The points `y*, z*` are used there only through the fact that they lie in the region `W`, and `W` contains `S`.

For a cell `q` let `e(q)` be the largest cost of a way from a point of a road in `q` to `x_q*`. By Lemma 2.1 of chapter 1 and (1.1), `P(e(q) > t) <= C e^(-ct)`. If a route of `G` leads from a point in `q` to a point in `q'`, then

    cost >= T(x_q, x_(q')) - e(q) - e(q').                                                                      (1.2)

The maximum of `e(q)` over `N` cells has norm `<= C log(2N)`. We call such terms *local errors*.

*The event `N_a(x)`,* with a constant `B`, for `a >= 1`: every disc of radius `a/100` with centre in `B(x, (C_1 - 1/100) a)` holds a vertex, and any two vertices `u, v in B(x, B a)` are joined by a route in `B(x, C_1 a/2)` of cost `<= K(|u-v| + a)`. Here `C_1` is large, depending on `B`. By (1.1) of chapter 1 all roads in `B(x, C_1 a/2)` are determined by `w` in `B(x,C_1 a)`, so `N_a(x)` is decided there.
On it, a shortest route between two such vertices stays in `B(x, C_1 a/2)`, since leaving costs more; so these costs are determined in `B(x,C_1 a)`. By (1.1), `P(N_a(x)^c) <= C a^C e^(-ca)`. The rate is linear in `a`; this will be needed.

## 2. The size of the deviation

`q(s) = |T_s - s|_1` for integers `s >= 1`. It is finite by (1.1). By the subadditive ergodic theorem `T_s/s -> 1` in probability, and `E exp(lambda T_s/s)` is bounded for every `lambda`, for `s >= s(lambda)`. So `q(s) = o(s)`. For real `s >= 1`, `|T_s - s|_1 <= q([s]) + C`.

Let `alpha = 1/100` and

    R(t) = t^alpha max(1, max over integers u <= t of q(u) u^(-alpha)),    w(t) = (t R(t))^(1/2).

`R(t) = o(t)`, `R(t) >= t^alpha`, and `R(t) t^(-alpha)` is nondecreasing. An integer `L` with `q(L) = R(L)` is a *record*.

**Setting for Lemmas 2.1 and 2.2.** `0 < alpha <= 1/3`; `L -> infinity`; `A_L >= L^alpha`, `A_L/L -> 0`; `Q_s = (s/L)^alpha A_L`, `W_s = (s Q_s)^(1/2)`; and `q(s) <= Q_s` for the integers `s <= L`. So `Q_s >= s^alpha`. The choice `A_L = R(L)` is always possible. We fix an upper bound for `s/L`; `s ~ L` means that `s/L` is also bounded below. Constants may depend on the upper bound and on `alpha`; how
large `L` has to be may depend on both bounds.

**Lemma 2.1 (cells).** Let `s ~ L`, and let `I, J` be intervals of length `<= W_s` on two parallel lines at distance `s`, whose centres differ along the lines by at most `B s`. Let `Z(I,J) = sup |T(v,w) - |v-w||` over `v in I`, `w in J`. For every `lambda`, `E exp(lambda Z(I,J)/Q_s) <= C(B,lambda)`. For some `lambda > 0` this holds also for two rectangles with the same
centres, of diameter `<= s/128`, within distance `C_0 W_s` of the line through the centres.

*Proof.* **Short connections.** Let `e` be a unit vector, `16 <= t <= L`, and let `P` be a rectangle with centre `te`, a side parallel to `e`, diameter `<= t/8`, within distance `D W_t` of the axis `Re`. We claim

    sup over z in P of ( T(0,z) - e.z )  <=  C D^2 Q_t + U,      |U|_1 <= C Q_t,   C independent of D >= 1.    (2.1)

Halve both sides again and again. For a rectangle of generation `j` with centre `z_j` put `y_j = z_j - 2^(-j) t e`; so `y_0 = 0`. If `z_(j+1)` is a child, `y_(j+1) - y_j` is `2^(-j-1)` times a corner of `P`. Its length is between `2^(-j) t/3` and `2^(-j) t`, and it exceeds its projection to `e` by at most `C D^2 2^(-j) Q_t`. There are at most `C 4^j` such steps; the maximum of the
errors has norm at most `C (j+1) Q_(2^(-j) t) = C (j+1) 2^(-j alpha) Q_t`. Stop when `2^(-j) t < t^(alpha/2)`, and reach all points of the small rectangle by (1.1), with an error of norm `<= C t^(alpha/2) log t <= C Q_t`. The series converge. This is (2.1).

**First bound.** Prolong the segment of the centres by `s/16` on both sides to `v_0, w_0`. Then `T(v,w) >= T(v_0,w_0) - T(v_0,v) - T(w,w_0)`; with (2.1) for the last two, and since the projections add up, `T(v,w) >= |v-w| - C Q_s - U'`. For an upper bound shorten the segment by `s/16` and add two connections. So `|Z(I,J)|_1 <= C Q_s` if `s <= c(B) L`, and the same for the rectangles.

**Larger exponents.** Let `a ~ L`, `a <= c L`, and `l = ka` with an integer `k >= 1`. We show for small fixed `theta`

    E exp( theta (l - T_l)/Q_a ) <= C^k   for all k,                                                          (2.2)
    E exp( theta (T_l - l)/Q_a ) <= C^k   if also k <= a^(alpha/2).                                           (2.3)

*(2.2).* Draw cuts perpendicular to the segment at distances `a`, and divide each into cells of length `W_a` centred at the multiples of `W_a`. Cut a shortest route from `0*` to `(l e)*` at its first hits of the successive cuts. The piece number `i` leads from a cell `j` to a cell `j'`; put `d = j' - j`. Let `Y_i(j,j')` be the infimum of the costs of such pieces (for the first and the last step the given
vertices take the place of a cell). If `|d| W_a > B_0 a`, with `B_0` large, a piece costs at least `m(|d|-1) W_a >= a + c|d| W_a`. If `|d| W_a <= B_0 a`, the first bound, (1.2) and the length of the chord give

    Y_i(j,j') >= a + c d^2 Q_a - C Q_a - Z_i,      |Z_i|_1 <= C Q_a.

If `N_a` holds around the initial cell (with `B = 3 B_0 + 3`), `Y_i(j,j')` is determined in a disc of radius `C_1 a` around it. If `N_a` fails, replace `Y_i(j,j')` by the lower bound `m a`; the disc is large enough to decide this. After this change `Y_i` is local, and since `Q_a >= a^alpha`,

    E exp( b theta (a - Y_i)/Q_a ) <= C e^(-c d^2) + e^(b theta a^(1-alpha)) C a^C e^(-ca) <= C e^(-c|d|),

because `|d| <= B_0 a/W_a <= C a^(1/2)`. For a fixed list of cells the variables with `i` in one residue class modulo a constant `b` are independent. By Hölder the exponential moment for this list is at most `prod C e^(-c|d_i|)`. Sum over all lists.

*(2.3).* If `N_a` holds around all `k+1` points of division, `T_l - l` is at most the sum of local variables `(T_i - a) 1_(N_a)`, and Hölder gives `C^k`. The probability that one of these events fails is `<= k C a^C e^(-ca)`. By (1.1), `E exp(2 theta T_l/Q_a) <= C exp(C k a^(1-alpha))` for small `theta`. By Cauchy-Schwarz the failure contributes at most `C a^C exp(C a^(1-alpha/2) - ca/2) <= 1`.

Now let `l ~ L`. Since `Q_(l/k) = k^(-alpha) Q_l`, a large fixed `k` gives `E exp(lambda |T_l - l|/Q_l) <= C(lambda)`.

**Back to sets.** For intervals repeat the first bound with prolongations of length `tau s`, `tau` small and fixed; `W_s = o(tau s)`. By (2.1) with `D = tau^(-(1+alpha)/2)` the connections have a deterministic cost `C tau^(-1) Q_s` above the projection and a random error of norm `<= C tau^alpha Q_s`. With Hölder and `tau` small every `lambda` is possible. For rectangles keep `s/16`; if this is larger than `L`, treat
the boundedly many generations above `L` with the bound just proved. QED

**Lemma 2.2 (tube).** For intervals as in Lemma 2.1 with `B = 1` and `1 <= H <= s/W_s`: outside an event of probability `<= C exp(-c H^2)`, every route of `G` from a road point (or nearest vertex) in `I` to one in `J`, whose cost is within 1 of the smallest, stays within `H W_s` of the line through the centres.

*Proof.* Outside probability `C e^(-cs) <= C e^(-cH^2)` all these routes lie in a disc of radius `C s`. Take `v_0, w_0` on the line so far outside that the disc lies between them, at distances comparable to `s`. Prolong the routes to `v_0, w_0`. By Lemma 2.1 the total cost is at most `|v_0 - w_0| + C Q_s + U`, `|U|_1 <= C Q_s`. Cover the disc by rows of rectangles at heights `j W_s`, of width `W_s` across and length `c s/(1+|j|)` along the line;
row `j` has at most `C(1+|j|)` of them. Each lies within `C W_s` of the two lines from its centre to `v_0` and `w_0`. By Lemma 2.1 and (1.2), a route through a road point of such a rectangle costs at least `|v_0-w_0| + c j^2 Q_s - C Q_s - U_j` with `|U_j|_1 <= C Q_s`, since `(jW_s)^2/s = j^2 Q_s`. So a visit forces `U + U_j >= (c j^2 - C) Q_s`. Sum over the rectangles with `|j| >= H-1`. QED

## 3. Limits at records

Let `L` run through a sequence of records tending to infinity, `Q = R(L)`, `W = (LQ)^(1/2)`. For rational `u < v` let

    D^L_(u,v)(x,y) = ( T((uL,xW),(vL,yW)) - (v-u)L )/Q,       K_r(x,y) = (y-x)^2/(2r).

**Lemma 3.1.** On a subsequence these fields converge jointly in law, locally uniformly in `x, y`, to continuous fields `D_(u,v)`.
1. The law is stationary in time; intervals without common interior points give independent fields; `D_(u,v)(x,y) = min_z ( D_(u,r)(x,z) + D_(r,v)(z,y) )` for `u < r < v`.
2. `S_(u,v) = D_(u,v) - K_(v-u)` at a fixed `(x,y)` has the law of `D_(0,v-u)(0,0)`. For fixed `v-u` the supremum of `|S_(u,v)|` over a product of two unit intervals has exponential moments of all orders, bounded uniformly in the intervals. `E exp|D_(0,1)(0,0)| = 2`.
3. Let `r > 0` be rational, `h, lambda > 0`, `I_j = [hj - h/2, hj + h/2]`, `Y_j = min of D_(0,r) over I_0 x I_j`. With a constant `b`, `sum_j ( E exp(-lambda Y_j) )^(1/b) >= 1`.

*Proof.* `T` is constant in cells of nearest points; on unit scale it varies by local errors, `O(log L) = o(Q)`. So we may interpolate it from a unit grid.

*Compactness.* For duration `t` and shift `b` the chord gives `phi(t,b) = b^2/((t^2 + (Q/L) b^2)^(1/2) + t) -> b^2/(2t)`. By Lemma 2.1 the difference from this has exponential moments, bounded on compact sets, and for unit intervals uniformly in their position. Now compare two end points, whose times differ by `dt` and places by `db`. Cut at the common time `tau` before the first of them, `|dt| <= tau/2`. By Lemma 2.2 with probability close to 1 all routes needed cross this
cut in `[-HW,HW]`. Replace the last piece of one route by a connection from its crossing to the other end. By Lemma 2.1 at length `tau L`, where `Q_(tau L) = tau^alpha Q`, with at most `C_H tau^(-C)` pairs of cells, the random error is at most `C_H tau^alpha log(2/tau) Q` in norm; the change of `phi` is `<= C_H(|db|/tau + |dt|/tau^2)`. Choose `H`, then `tau`, then the changes. The same at the other end. This gives compactness in the uniform topology, and it shows that small changes of the times do not matter.

*Item 2.* Turn the segment to the axis; its length differs from the duration by `O(Q)`, which is accounted for by `K`. At a record, `E exp(|T_L - L|/Q) = 2`, since this moment is finite and continuous near the parameter `1/Q` by Lemma 2.1. Pass to the limit with a larger parameter.

*Item 1.* Before the limit, composition holds up to local errors: cut a shortest route at its first hit of the cut. By Lemma 2.2 the minimum may be restricted to a compact set. In the limit the suprema of `|S|` over pairs of integer unit intervals grow at most like the logarithm of the indices; so the quadratic term keeps the minimum in a compact set for all `x, y`. *Independence.* For groups of intervals at positive distance divide into steps of a small length `tau`. By `N_(tau L)`, with probability tending to 1 the
step costs for finitely many places depend on `w` within `C tau L` of the cut. So they are asymptotically independent, and by composition so are the fields of the intervals. If intervals touch, shorten one of them and use continuity in time.

*Item 3.* Use steps of length `rL` and cells of length `hW` in the proof of (2.2), with `Y_j^L` in place of `Y_i`, reduced by `rL` and divided by `Q`. For all `k`

    E exp( (lambda/(bQ)) (krL - T_(krL)) ) <= ( sum_j ( E exp(-lambda Y_j^L) )^(1/b) )^k .

By Jensen the `k`-th root of the left side is at least `exp( (lambda r L/(bQ)) (1 - E T_(krL)/(krL)) )`, which tends to 1 for `k -> infinity`. So the sum is `>= 1` for every `L`. Its terms converge by Lemma 2.1 and are at most `C e^(-c|j|)`. QED

**Lemma 3.2.** There are `p_*, c_* > 0` such that `P(T_L <= L - c_* R(L)) >= p_*` for every large record `L`. Every limit has `Var D_(0,1)(0,0) >= c > 0`, uniformly.

*Proof.* Otherwise there are records on which the negative part of `(T_L-L)/Q` tends to 0 in probability. In the limit `S_(0,1) >= 0` everywhere. By item 2, `S_(0,1)(0,0) > 0` with positive probability. So for some `d, p_0 > 0`, `S_(0,1) > 0` on `[-2d,2d]^2` with probability `>= p_0`. Use item 3 with `h = d` and an integer `r = k`. As the corrections are `>= 0`, `Y_j >= d^2 (|j|-1)_+^2/(2k)`. If `Y_j = 0`, there is a
minimizing chain of `k` steps with no shift and no correction, starting in `I_0`; this is impossible if one of the `k` independent unit fields is positive on `[-2d,2d]^2`. Let `lambda -> infinity`: only `j = -1, 0, 1` remain, and `1 <= 3(1-p_0)^(k/b)`. This is false for large `k`. As `E T_L >= L`, the first claim and uniform integrability give the second. QED

**Proposition 3.3.** With `beta = 7/10`: `(t/s)^alpha <= R(t)/R(s) <= C (t/s)^beta` for `1 <= s <= t`.

*Proof.* The left side is clear. *A fixed ratio.* Let `L` run through records, `s <= L`, `s/L -> a in (0,1]`, `R(s)/R(L) -> b in [0,1]`, and let the fields converge. We show

    1 <= C b a^(-1/2) log(2/a).                                                                                  (3.1)

Divide `[0,1]` into `N = ceil(4/a)` steps. `L/N` lies between `s/6` and `s/2`, so the correction of a step at a fixed place has norm `<= b`. If `b = 0`, all steps are deterministic, and so is `D_(0,1)(0,0)`, against Lemma 3.2. Let `b > 0`. Take cells of length `(b/N)^(1/2)`, and let `U_i(j,k)` be the supremum of the correction of step `i` on the cells `j, k`, divided by `b`. By Lemma 2.1 with reference length `s` its norm is `<= C`.

`D_(0,1)(0,0)` is the minimum over chains `0 = z_0, z_1, ..., z_N = 0` of the sum of `N(z_i - z_(i-1))^2/2` and the corrections. The minimum is attained, since the quadratic part is at least half the square of the largest height and the corrections grow only logarithmically. Choose a minimizing chain by a fixed rule; let `j_i` be its cells and `P = sum (j_i - j_(i-1))^2`. The quadratic part is at least `b(cP - CN)`. So

    c P <= C N + D_(0,1)(0,0)/b + sum_i U_i(j_(i-1),j_i).

The chain 0 shows that the expectation of the middle term is `<= CN`. The supremum over all lists of `sum U_i - cP/2` has expectation `<= CN`: take a small exponential moment and sum over lists; the steps are independent. So `E P <= CN`. Now replace the field of step `i` by an independent copy, with suprema `U'_i`. The old chain shows that the minimum grows at most by `b (U_i + U'_i)(j_(i-1),j_i)`. The supremum over `i,j,k` of `(U_i+U'_i)(j,k)/log(2+N+|j|+|k|)` has a bounded fourth moment, the cells
in question are at most `(NP)^(1/2)`, and `log(2+N+P)` has fourth moment `<= C log^4(2+N)`. By the Efron-Stein inequality `Var D_(0,1)(0,0) <= C N log^2(2+N) b^2`. With Lemma 3.2 this is (3.1).

*Iteration.* Let `B` be a large constant and suppose `R(Bt) > B^beta R(t)` for a sequence `t -> infinity`. The maximum in the definition of `R(Bt)` is then attained at some `L in (t,Bt]`, and `L` is a record. Take limits with `t/L -> a in [1/B,1]`. As `R(Bt) = (Bt/L)^alpha R(L)`, (3.1) gives `B^beta <= C (Ba)^alpha a^(-1/2) log(2/a) <= C B^(1/2) log(2B)`, which is false for large `B`. Iterate. QED

## 4. Many steps, and the shape

**Lemma 4.1.** Let `l/k >= C(B,nu)` and `k <= (l/k)^(alpha^2/4)`. For `0 <= d <= B l` and `u >= nu`

    P( |T_d - d| > u k R(l/k) ) <= C(B,nu) exp(-c(B,nu) u k).

*Proof.* Let `a = d/j`. Use (2.2) and (2.3) with `L = a/c`, `A_L = R(L)`, where `Q_a >= c R(a)` and `Q_a <= R(a/c) <= C R(a)` by Proposition 3.3: `E exp(theta |T_d - d|/R(d/j)) <= C^j` if `d/j` is large and `j <= (d/j)^(alpha/2)`. If `d <= c nu k R(l/k)`, use (1.1): the probability is at most `C exp(-c u k R(l/k))`. Otherwise let `j = max(1, [gamma k])`, `gamma` small. Then `d/j >= c R(l/k) >= c(l/k)^alpha`, so the conditions hold, and `R(d/j) <= C_B gamma^(-beta) R(l/k)`. By Markov the
probability is `<= exp(C gamma k + C - c gamma^beta u k)`. As `beta < 1`, a small `gamma` does it. QED

**Lemma 4.2 (shape).** Fix `C_1`. There is `sigma > 0` such that for large `r`, outside an event of probability `<= C exp(-c r^sigma)`, for a fixed disc `B` of radius `C_1 r`:
1. every route of `G` between two road points `x, y in B` costs at least `|x-y| - r^(0.9)`, and `T(x,y) <= |x-y| + r^(0.9)`;
2. if `n >= r/C_1`, then `d(x,y) <= |x-y| + C r^(0.96)` for all `x, y in M_n ∩ B`.

*Proof.* (1) `q(s) <= C s^(0.7)`; union over pairs of cells, with (1.2). (2) Move `x, y` by at most `C r^(0.95)` to points at distance `>= r^(0.95)` from the faces; by Lemma 6.2 of chapter 1 this costs `C r^(0.95)`. Divide the new segment into at most `C r^(0.05)` steps of length `<= c r^(0.95)`. Shortest free routes for them stay in `S`. By (1) each costs at most its length plus `r^(0.9)`. QED

## 5. Directions

A route in `M_n` that starts on the left face has a last point `z_0` on this face. **From `z_0` on, until it reaches the right face, it is a route of `G`**, so Lemma 4.2(1) applies. Before `z_0` we use only `d >= m|x-y|`. In this way it does not matter whether the paved face is a fast lane.

**Lemma 5.1.** For large `R_0`, uniformly in `n` and `a`: outside an event of probability `<= C exp(-c R_0^sigma)`, for every route from `o_a` to the right face of cost `<= F(a) + R_0^(1/2)`
1. the last point `z_0` on the left face satisfies `|z_0 - o_a| <= R_0^(0.6)`;
2. every point `x` of the route with `|x - o_a| >= R_0` satisfies `(x-o_a).e_1 >= |x-o_a|/2`.

*The same is true for free routes from `0` to `n e_1` within 1 of the smallest cost, at both ends, with `z_0 = 0`.*

*Proof.* Write `o = o_a`. We may assume that some point of the route has distance `>= R_0^(0.6)` from `o`. For `r = 2^i R_0^(0.6)`, `i >= 0`, assume Lemma 4.2 for discs of all radii between `r^(0.01)` and `C r` with centres in a unit net of `B(o, Cr)`, as long as `r <= C n`. The failure has probability `<= C exp(-c R_0^sigma)`, with a smaller `sigma`. As `F(a) <= C(n + R_0^(0.1))` outside such an event (Lemma 6.2 of chapter 1), the route has length `<= C(n + R_0^(1/2))`, so `n >= c R_0^(0.6)`. The piece between two points of the
route is within `R_0^(1/2)` of the smallest cost.

*Stable directions.* Let `Y = max(|z_0-o|, R_0^(0.6))`. Let `x, y` be points after `z_0`, in this order, with distances from `z_0` between `d_0` and `4d_0`, `d_0 >= Y^(0.9)`. Then `|x-z_0| + |y-x| <= |y-z_0| + C d_0^(0.96)`, since `R_0^(1/2) <= d_0^(0.96)`. By the cosine law the directions from `z_0` to `x` and `y` differ by at most `C d_0^(-0.02)`. Double the distance again and again until the end `f` on the right face. So the direction to `x` differs from the direction to `f` by at most
`C Y^(-0.018)`.

*The direction of the end.* `m|z_0-o| + |f-z_0| - C|f-z_0|^(0.96) <= F(a) + R_0^(1/2) <= n + C n^(0.96)`, and `|f-z_0| >= n`. So `f - z_0` has an angle `<= C n^(-0.02)` with `e_1`, and `|z_0-o| <= C n^(0.96)`.

*Item 1.* Suppose `y_0 = |z_0-o| > R_0^(0.6)`. Take the point `x` after `z_0` with `|x-z_0| = d_0 = (4/m) y_0`; it exists, since `d_0 < n`. Then `x = z_0 + d_0 e_1 + O(d_0 y_0^(-0.018))`, so `|x-o| <= d_0 + y_0^2/(2d_0) + O(d_0 y_0^(-0.018)) <= d_0 + (m/8) y_0 + o(y_0)`. But the cost from `o` to `x` along the route is at least `m y_0 + d_0 - C d_0^(0.9)` and at most `|x-o| + C d_0^(0.96) + R_0^(1/2)`. This is
impossible for large `y_0`.

*Item 2.* The part up to `z_0` costs at most `K R_0^(0.6) + R_0^(1/2)`, so it stays in `B(o, R_0/4)`. A later point `x` with `|x-o| >= R_0` has distance `>= R_0/2` from `z_0`, and its direction from `z_0` is nearly `e_1`. For free routes `z_0 = 0`, the direction of the end is given, and at the other end one reads the route backwards. QED

**Corollary 5.2.** `E F(0) >= n - C (log n)^C`.

*Proof.* Let `g = (log n)^2`. Put strips `S_i = [i(n+g), i(n+g) + n] x R`, `i = 0,...,k-1`, one after the other. Let `F_i(j)` be the cost across strip `i` from height `j`, computed with the points of `w` within `g/3` of the strip only. Different strips are independent. With probability `>= 1 - e^(-c g)` this change does not affect costs from a given height, since the routes stay in a square of side `Cn` and `rho(q) <= g/3` for all its cells. Start in strip 0 at height 0; from the end point in strip `i` go to the nearest integer
height at the beginning of strip `i+1`. This height is independent of strip `i+1`. By Lemma 5.1 the part of each route on and near the left face, up to `z_0`, can be replaced by a free route at a mean cost `<= C`; the passages between the strips have mean cost `<= C g`. This gives a free route from `0` to the line `x_1 = k(n+g) - g`, and with Lemma 4.2

    k(n+g) (1 - o(1)) <= E(cost) <= k ( E F(0) + C g + 1 )      (k -> infinity).      QED

## 6. Crossings of a rectangle, and flat ends

For a rectangle `X` call a route of `G` *certified in `X`* if `B(x_q,rho(q)) ⊂ X` for every cell `q` which it meets. By Lemma 2.1 of chapter 1, whether there is such a route with given properties depends on `w` in `X` only.

**Lemma 6.1 (fast crossing).** There are `B_1, c_1, p_1 > 0` such that for every large record `s`, with probability `>= p_1`, there is a route certified in `[0,s] x [-B_1 w(s), B_1 w(s)]`, from a point within `s^(alpha/2)` of `0` to a point within `s^(alpha/2)` of `s e_1`, of cost `<= s - c_1 R(s)`. The same holds, with the same constants, for every rectangle which arises from this one by a rigid motion: the law of `G` is invariant under rigid motions, and the numbers `rho(q)` enter the proof only through their tails.

*Proof.* By Lemma 3.2 and Lemma 2.2, with `B_1` large, with probability `>= p_*/2` the shortest route from `0*` to `(s e_1)*` costs at most `s - c_* R(s)` and stays within `B_1 w(s)/2` of the axis. Apply Lemma 5.1 with `R_0 = s^(alpha/2)/2`: outside a small event the part between the last visit to `B(0,R_0)` and the next visit to `B(s e_1,R_0)` stays at distance `>= R_0/3` from the lines `x_1 = 0` and `x_1 = s`. All `rho(q)` that matter are `<= R_0/10`, outside a small event. Take this part. QED

**Lemma 6.2 (flat).** Along records `n -> infinity`, with `Q = R(n)`, `W = w(n)`: `E|F(0)-n|^4 <= C Q^4`; `P(F(0) <= n - c_1 Q/2) >= p_1/2`; and for large fixed `H`, outside an event of probability `<= C exp(-c H^2) + o(1)`, every route for `F(0)` of cost within 1 of the smallest stays in `|x_2| <= H W`.

*Proof.* *Upper side.* Take the shortest free route from `0*` to `(n e_1)*`. By Lemma 5.1 outside an event of probability `C exp(-c n^sigma)` it lies in `S`, except within `n^(alpha/2)` of its ends. So `F(0) <= T_n + C n^(alpha/2)`. Since `|T_n - n|_1 = Q`, `P(F(0) > n + uQ) <= C e^(-cu) + C e^(-c n^sigma)`; on the exceptional event use that all moments of `F(0)/n` are bounded. This gives the upper fourth moment, and with Lemma 6.1 the second claim.

*Lower side.* Let `z_0` be the last point on the left face and `f` the end, in the cells `j` and `j'` of length `W`. If `|j|, |j'| <= C n/W`, the cost is at least

    m(|j|-1)W + n + c(j'-j)^2 Q - C Q - Z,      |Z|_1 <= C Q,

by Lemma 2.1. (Beyond this range use (1.1) and `F(0) <= Cn`.) As `W >= Q`, the sum over `j, j'` gives `P(F(0) < n - uQ) <= C e^(-cu)`. If one of `|j|, |j'|` is `>= H`, compare with the upper side at `u = cH^2`: the error must be of order `(H + (j'-j)^2)Q`. For `j`, Lemma 5.1 with `R_0 = n^(alpha/2)` even gives `z_0` near `0`, outside a small event; so `j = 0`, and the sum over `|j'| >= H` is `<= C e^(-cH^2)`.

*The whole route.* Up to `z_0` it stays within `n^(alpha/2)` of `0`. From `z_0` on it is a free route between cells with `|j'| <= H`. As in the proof of Lemma 2.2, prolong it to distant points on the axis, at an extra cost `<= C H^2 Q`, and sum over the rectangles in the rows `|j| >= C H`. Rename `H`. QED

## 7. A lower bound by a power, and many records

**Lemma 7.0.** `mu > 1`.

*Proof.* Here lengths are not divided by `mu`. Let `l` be large; tile the plane by squares of side `l`. A square `Q` is *bad* if a disc of radius `sqrt(l)/4` with centre in `4Q` is empty, or if `3Q` contains a path of `G` whose ends have a distance between `l/4` and `l` and whose length exceeds this distance by at most `l^(-8)`.
By (1.1) of chapter 1 an edge of length `>= sqrt(l)` with a point in `3Q` gives such an empty disc. Without such edges the path has at least `sqrt(l)/4 - 1` further vertices, all within `2 l^(-7/2)` of the segment between its ends, a region of area `<= 8 l^(-5/2)`. By the Mecke formula for the two ends the probability of this is `<= 81 l^4 P(Poisson(8 l^(-5/2)) >= 10) <= C l^(-21)`. So `P(Q bad) -> 0` for `l -> infinity`, and far squares are independent.

Take a shortest route from `0*` to `(r e_1)*`. Outside a small event its length is `<= Cr`, so it meets at most `C r/l` squares, a connected set, `C` independent of `l`. For each line `x_1 = 2lj`, `1 <= j <= r/(2l) - 1`, take the edge with which the route first crosses it. If this edge is longer than `sqrt(l)`, assign to `j` the square in which it crosses the line; it is bad. Otherwise assign to `j` the square of the first vertex beyond the line, and follow the route from this vertex until it has distance `>= l/4` from it. Different `j` have different squares, and these pieces of
the route are disjoint. If the square of `j` is not bad, the piece is longer than the distance of its ends by at least `l^(-8)`. If more than half of these squares are bad, a connected set of at most `C r/l` squares contains `r/(8l)` bad ones; this has probability `<= C^(r/l) P(Q bad)^(c r/l) -> 0`, if `l` is large. Otherwise replace the pieces by their chords. The result is still a curve from `0*` to `(r e_1)*`, so the route has length at least `r - o(r) + (r/(8l)) l^(-8)`. QED

**Proposition 7.1.** `q(n) >= c n^(1/20)` for large `n`.

The idea, fast discs in a tube, is that of Newman and Piza, in the form given to it in `growth.tex`. Constants are chosen in the order `tau, delta, eps, eta, delta', r`; then `n -> infinity`.

*Proof.* **A fast disc.** Let `tau = min(1/100, (mu-1)/10)`; then `kap = 1 - (1+5 tau)/mu > 0`. In the unit disc take a finite `eta`-net without three points on a line, with all segments between its points; dilate by `r`. Remove from each segment what lies within a constant `C_eta` of its ends and of its crossings with other segments, so that the remaining *pieces* have distances `>= 10` from each other; for large `r` this is possible. Let `F` consist of points with spacing `1/2` on the pieces and of the points of `Z^2` at distance `>= 3` from the pieces, all inside `B(0,r-1)`.
Let `S_z` be the event that `w` has in `B(z,r)` exactly one point within `tau` of each point of `z + F`, and no others; `p_r = P(S_z) > 0`. Given `S_z`, these points are independent and uniform in their discs. Neighbours on a piece have an empty lune, so they are joined in RNG, and a route along a piece costs at most `1 - kap` times its length plus a constant.

Let `w^z` be `w` outside `B(z,r)` and an independent sample of `S_z` inside. Theorem 1 of Part 1 holds for `w^z`, with constants that depend on `tau` only: by the remark at its end the proof uses three properties of the points, and `w^z` has them (the density of finding points at `k` given places is `<= C^k`; far regions are independent; a square of side `s` is empty with probability `<= C exp(-c s^2)`). The routes given there consist of edges of RNG. So the connections at the ends of the pieces, at the crossings, and from the points of `B(z,(1+8 delta)r)` to the net cost at most
`K(distance) + delta' r` each, outside an event of probability `<= C r^C exp(-c delta' r)`. With `eta` small, then `delta'` small (the number of crossings depends on `eta`), then `r` large, outside such an event

    T^z(x,y) <= (1-kap)|x-y| + C delta r     for all x, y in B(z,(1+8 delta) r),                                (7.1)

*also if only edges of RNG of length `<= r/4` in `B(z,2r)` may be used.* These are determined by the points in `B(z,3r)`.

**The ring.** Let `O*_z` be the event that
(i) every disc of radius `delta r/100` inside `{r < |x-z| < 3r}` holds a point of `w`;
(ii) there is a closed route `Pi_z` of `G` around `z` in the ring `(1+4 delta) r < |x-z| < (1+6 delta) r`, of cost `<= Cr`, `C` independent of `delta`, and it is the same for every content of `B(z,r)`;
(iii) given `w` outside `B(z,r)`, the sample inside satisfies (7.1), with the restriction named there, with conditional probability `>= 1 - delta`.

*`O*_z` depends only on `w` in `B(z,4r)` outside `B(z,r)`, and `P(O*_z) -> 1` for `r -> infinity`.* (iii) follows from (7.1) by Markov's inequality. (ii): let (i) hold. As in the proof of Lemma 4.1(2) of chapter 1, *an edge with both ends outside `B(z,(1+2 delta)r)` does not depend on the points in `B(z,r)`*: otherwise its template, or an open disc with its ends on the boundary, meets `B(z,r)`; let `u` be a point of its closure with `|u-z| = (1+delta) r`; the convex hull of `u` and this disc, or the disc over the edge, whose radius is `>= delta r`, contains a disc of radius `delta r/40`
within `delta r/10` of `u`, and this is not empty. Now take points on the circle `|x-z| = (1+5 delta) r` at distances `a = c delta r`, with the events `N_a` around them, and join neighbours. These routes stay in the ring and cost `<= C (r/a) K a` together. All this is decided in `B(z,4r)`.

**What a change costs.** Let `0` and `n e_1` have distance `>= 4r` from `z`, let `O*_z` hold, and let `T_n^z` belong to `w^z`. If a shortest route `g` for `T_n` does not come inside `Pi_z`, it is still there after the change, and `T_n^z <= T_n`. Otherwise let `x, y` be its first and last common point with `Pi_z`; they exist, as `G` is planar, and the parts of `g` before `x` and after `y` stay. Going from `x` to `y` along `Pi_z` gives `T_n^z - T_n <= Cr` in any case.

Let `Reg_z` be the event that `N_r(z)` holds and `|T(x,y) - |x-y|| <= delta r` for all `x, y in B(z,3r)`. It is local, and `P(Reg_z) -> 1` by Lemma 4.2. On `O*_z ∩ Reg_z`, if `g` comes inside `Pi_z`, the average of `T_n^z - T_n` over the sample is at most `C delta r - kap |x-y|`. If moreover `g` comes within `r/4` of `z`, its part from `x` to `y` costs at least `mr`; so `|x-y| >= mr - delta r >= mr/2`.

**The covariance.** Let `f_z = 1_(O*_z) (1_(S_z) - p_r)`. `O*_z` and `S_z` are independent, so `E f_z = 0` and

    E( T_n f_z ) = p_r E[ 1_(O*_z) (T_n^z - T_n) ].                                                              (7.2)

Take all `z` in a grid of spacing `r/10` within `2 n^(9/10)` of the segment from `0` to `n e_1`, with distance `>= 4r` from `0` and `n e_1`. Outside an event of probability `o(1)`:

* `g` stays within `n^(9/10)` of the axis, by Lemma 2.2 with `L = n`, `A_L = R(n)`, since `w(n) <= C n^(0.85)` by Proposition 3.3;
* its length is `<= Cn`; so it comes inside `Pi_z` for at most `C n/r` of the `z`, and within `r/4` of at least `c n/r` of them;
* at most `eps n/r` of the `z` with `Pi_z` visited fail `O*_z` or `Reg_z`: these are local events whose probability is small for large `r`, and the visited `z` form a connected set of at most `C n/r` places; count connected sets.

So the sum over `z` of `1_(O*_z)(T_n^z - T_n)`, averaged over the samples, is at most `-c kap m n + C delta n + C eps n <= -c' n`. On the exceptional event it is at most `Cr` times the number of visited `z`, so `<= C(n + T_n)`; as `E T_n^2 <= C n^2`, this contributes `o(n)`. By (7.2), `E( T_n sum_z f_z ) <= -c'' p_r n`. The `f_z` are local and have mean 0, so `sum_z f_z` has variance `<= C_r n^(19/10)`. By Cauchy-Schwarz `sd(T_n) >= c_r n^(1/20)`, and `q(n) >= c sd(T_n)`. QED

**Corollary 7.2.** For large `h` at least `c log h` of the intervals `(2^j, 2^(j+1)]` inside `[h^100, h^4000]` contain a record. For all these records `R(s) >= h^4`.

*Proof.* `b_j = log_2( R(2^j) 2^(-alpha j) )` is nondecreasing with bounded increments, and it grows only if `(2^j,2^(j+1)]` contains a record. By Propositions 7.1 and 3.3, `(1/20 - alpha) j - C <= b_j <= (beta - alpha) j + C`. As `4000 (1/20 - 1/100) = 160 > 69 = 100 (7/10 - 1/100)`, `b_j` grows by at least `c log h` over the range. `R(s) >= c s^(1/20) >= c h^5`. QED

---

# Exact orders, chapter 3. The number of contacts, and the upper bound

We prove `J(h) <= C h^C` for all `h >= h_1` with constants that do not depend on `n, a, b`, and then `q(n) <= C n^(1/3)`. The plan is that of Sections 2 and 5 to 8 of `growth.tex` (github.com/scottnarmstrong/FPP-fluctuations). What changes: irregular places are admitted
everywhere except near the contact itself, and the network has no upper bound for local costs.

`h` is a large power of 2. Constants called `C` may be exponents of `h`.

## 1. Contacts with two tolerances

For `g >= h^6` let **`E_q(h,g,c)`** be the event that `I(q) <= h`, that `B(x_q,h)` contains points of `M_n` of both types, and that `D(x) + V(x) <= U + g` for some `x in M_n ∩ B(x_q,h)`. So `E_q(h,c) = E_q(h,h^6,c)`. On this event let `x(q)` be such a point (chosen by a fixed rule), and `r(q) = D(x(q))`, the *time* of the contact.

**(1.1)** If `I(q) <= h` and `h' >= h` is a power of 2, two points of `M_n` in `B(x_q, 1.45h')` are joined at a cost `<= h'^5/2`, by Lemma 6.1 of chapter 1.

**(1.2)** At a contact, `A(x) <= D(x) + h^5` and `B(x) + c <= D(x) + h^5` for `x = x(q)`, because there are points of both types nearby. So `A(x) + V(x) <= U + 2g <= F(a) + 2g`, `B(x) + c + V(x) <= U + 2g`, and `|F(a) - F(b) - c| <= 2g`.

**(1.3)** `J(h) <= C h^6 (n + h^6)^2`: by (1.2) the contacts lie within `mu(F(a) + 2h^6) + h` of `o_a`, `E F(a)^2 <= C n^2`, and for each `w` the set of possible `c` has length `<= 4h^6`.

**Lemma 1.1 (contacts with similar times are close).** For contacts `q, q'` at the same `h, g, c`: `|x_q - x_(q')| <= C (g + |r(q) - r(q')|)^5`. So at most `C(g + t)^10` contacts have their times in a given interval of length `t`.

*Proof.* Let `p = x_q`, `p' = x_(q')`, `t = |r(q)-r(q')|`. For `q` take shortest routes from `o_a` to a point of type A in `B(p,h)`, from `o_b` to a point of type B in `B(p,h)` (*prefixes*), and from `x(q)` to the right face (*tail*). The same for `q'`. On a prefix for `q'` that ends in `y'`, `D(x) = D(y') - d(x,y') <= r(q') + h^5 - d(x,y')`. On the tail of `q`, `D(x) >= U - V(x) >= r(q) - g + d(x(q),x)`.

*Crossings.* The routes lie in a planar map; if two of them cross, they have a common point. Prefixes of different type have none, since all their points have the type of the end. If a prefix for `q'` and the tail of `q` have a common point `x` (here `q' = q` is allowed), then `d(x(q),x) + d(x,y') <= t + g + h^5`. So `x` is within `R/2` of `p` and of `p'`, where `R` is the least power of 2 above `C_1(g + t)`.

*Wrong discs.* Suppose `|p-p'| > C_2 R^5`. By the last sentence only routes for the same contact can have common points, and these lie in its disc of radius `R/2`. If a point `x` of a prefix for `q` is in the closed disc `B(p',R)`, then `D(x) >= r(q') - R^5` by (1.1) and `D(x) <= r(q) + h^5 - m(|p-p'| - R - h)`; this is impossible. If `x` is on the tail of `q`, `D(x) >= r(q) - g + m(|p-p'|-R-h)` and `D(x) <= r(q') + R^5`; impossible too. So the routes for `q` avoid the
closed disc of radius `R` around `p'`, and vice versa. In particular `o_a, o_b` are in neither disc.

*A forbidden map.* Prolong the prefixes from `o_a` and `o_b` horizontally to the left, the tails from their ends on the right face horizontally to the right, and join the two tails far away. These lines are outside `S` and move away from `p` and `p'`; so they do not enter a disc whose routes they do not belong to. Go along each route from outside towards its contact and stop at the first point of the closed disc of radius `R` around it. We get three disjoint connected sets: the two prefixes from `o_a`, the two from `o_b`, the two tails. Each of them touches both
discs and is accessible from infinity. Joining them to the two centres and to a point at infinity draws `K_(3,3)` in the plane, which is impossible. QED

## 2. The change

**Parameters.** By Corollary 7.2 of chapter 2, applied to `h^2`, at least `c log h` of the intervals `(2^j,2^(j+1)]` inside `[h^200, h^8000]` contain a record `s`, and `R(s) >= h^8` for them. For such an `s` let

    k = ceil(A_* log h),   l = ks,   H = k R(s),   W = (lH)^(1/2) = k w(s).

So `h^6 = o(H)`, `H = o(l)`, `W = o(l)`. Fix `0 < g_0 <= min(1,c_1)/2` with `c_1` from Lemma 6.1 of chapter 2, and `th = g_0/100`. The constants `B_2, N, P, gamma, G, delta, nu, A_*` are chosen later, in the order: `B_2`; then `N, P` large; `gamma` small; `G` large; `delta` small; `nu` small (Lemma 3.2); `A_*` large. (`B_2` depends only on the estimates of chapter 2 and `p_1`.)

Let `q` be a contact at `(h,h^6,c)`, `p = x_q` at distance `> h^10000` from both faces, `x_0 = x(q)`, `r = D(x_0)`, and `p_A, p_B in B(p,h)` points of the two types. For a unit vector `e` from a fixed net of at most `C l^2` vectors with mesh `l^(-2)` let `xi(x) = (x-p).e`, `eta(x) = (x-p).e'`, `e'` the quarter turn of `e`. For a sign `sg` let

    X = { P l <= xi <= (P+1) l,  |eta - sg N W| <= W },     X^ = the closed h-neighbourhood of X,

`z_-, z_+` the centres of the two short sides of `X`. The points of `w` in `X` are replaced; the new quantities get a prime.

**Conditions on the old map.**

    | d(x,y) - |x-y| | <= delta H     for all x, y in M_n ∩ B(p, 2Gl);                                          (2.1)
    *(2.2)* all squares of side h/400 of a fixed grid that meet { h/10 <= dist(x,X) <= 9h/10 } are good, and every disc of
            radius h/2 which does not meet X, with centre at distance between Pl/2 and 2Pl from p, holds a point of w.

Since `p` is far from the faces, `d` in (2.1) is the free cost. By (2.2) and the proof of Lemma 4.1(1),(2) of chapter 1, which uses only that the inner set is convex, **the old and the new map agree outside `X^`.**

**Conditions on the new map.**

    d'(x,y) >= |x-y| - B_2 H                   for x, y in M'_n ∩ X^ ;                                            (2.3)
    d'(x,y) <= l - g_0 H                       for some x within h' of z_-, y within h' of z_+ ;                    (2.4)
    d'(x,y) <= K_2(|x-y| + h')                 for x, y in M'_n within 10 gamma H of z_-, and also for z_+ ;       (2.5)
    I'(q) <= h.                                                                                                      (2.6)

Here `h' = s^(alpha/2)`, which is `o(R(s))` and larger than `h`.

**Proposition 2.1.** Let `q` be as above, with (2.1). There are `e` in the net and a sign `sg` such that for *every* filling of `X` with (2.2) to (2.6): `E'_q(h, th H, c)` holds, and `r'(q') <= r'(q) + C l` for all `q'` with `E'_(q')(h, th H, c)`.

*Proof.* **The old map near `p` is linear.** Let `x_+` be the first point of the tail of `x_0` at distance `E = G l` from `p`. Take the vector `e` of the net nearest to `(x_+ - p)/E`; the difference does not matter. Then for `x in M_n`, `|x-p| <= E/3`, and for each of the functions `J = A, B+c, D`

    |J(x) - r - xi(x)| + |V(x) - V(x_0) + xi(x)| <= C_2 ( h^6 + delta H + eta(x)^2/E ),                            (2.7)

`C_2` independent of `N, P, G, delta`. *Proof.* Going through `x_+`, `V(x) <= |x-x_+| + delta H + V(x_+)` and `V(x_0) = d(x_0,x_+) + V(x_+)`; this bounds `V(x)` from above. As `J(x) + V(x) >= U >= r + V(x_0) - h^6`, it bounds `J` from below. Let `x_-` be a point at distance `E` from `p` on the shortest route from the source of `J` to `p_A` or `p_B`. By (1.1), `J(x_-) + d(x_-,x_0) <= r + 2h^5`, and `J(x_-) + d(x_-,x_+) + V(x_+) >= U`. So
`d(x_-,x_0) + d(x_0,x_+) <= d(x_-,x_+) + C h^6`, and by (2.1) `2E - |x_- - x_+| <= C(h^6 + delta H)`. Hence `xi(x_-) = -E + O(h^6 + delta H)`, `eta(x_-)^2 <= C E (h^6 + delta H)`, and `|x-x_-| <= E + xi(x) + C(h^6 + delta H + eta(x)^2/E)`. The way through `x_-` bounds `J(x)` from above, and `D + V >= U` bounds `V(x)` from below.

Let `P >= 20`, `G >= 100P`. In `|xi| <= (P+10) l`, `|eta| <= 2NW` we want the right side of (2.7) to be `<= gamma H`, where

    gamma <= min( th/100, N^2/(1000 P), g_0/(1000 K_2) ).                                                         (2.8)

As `eta^2/E <= 4 N^2 H/G`, a large `G` and a small `delta` do it.

**Which sign.** For `sg = +1, -1` let `Y_sg` be the set of points of `M_n` with `xi = (P-2) l`, `|eta - sg N W| <= NW/2`. *Claim: for one of the signs all points of `Y_sg` have type A.* Let `f` be the curve that consists of the prefix from `o_a` to `p_A`, a route from `p_A` to `x_0` of cost `<= h^5`, and the tail from `x_0` to the right face. Suppose `y in Y_sg` with `B(y) + c <= A(y)`, and let `f_y` be a shortest route from `o_b` to `y`. Then `B + c <= A` on `f_y`, so `f_y` does not meet
the prefix. On the rest of `f`, `D(x) >= r + d(x_0,x) - 2h^6`. If `f_y` met it in `x`,

    D(y) = D(x) + d(x,y) >= r + d(x_0,y) - 2h^6 >= r + xi(y) + N^2 H/(12P) - 2 delta H - 2h^6,

against (2.7) and (2.8). So `f_y` and `f` have no common point; both lie in the planar map, so they do not cross. If the claim is false, there are such `y_+ in Y_(+1)`, `y_- in Y_(-1)`. The routes to `y_+` and `y_-` and the segment `y_- y_+` form a closed curve in `S`. We count the points where `f` crosses it; they lie on the segment. On the prefix and the connection `D <= r + 2h^5`, on the points of `M_n` in the segment `D >= r + (P-2)l - gamma H`: no crossing. On the tail behind
`x_+`, `D >= r + E - delta H - 2h^6`: no crossing. For `x` on the tail between `x_0` and `x_+`, `|x-x_0| + |x_+-x| <= |x_+-x_0| + 3 delta H`, so `|eta(x)| <= C (delta E H)^(1/2) + C h < NW/4`, if `delta` is small depending on `G`. This part leads from `xi <= h` to `xi >= E - Ch`, so it crosses the line `xi = (P-2)l` an odd number of times, always inside the segment. (Almost surely no vertex lies on the line, and no edge is parallel to it.) So `f` crosses the closed curve an odd number of times. But both ends of `f` lie on the
boundary of `S` and not on the curve, and the curve lies in `S`; so they are in the unbounded component of its complement, and the number is even. Contradiction. We fix a sign with the claimed property.

**What the change keeps.** A route in the new map is a route of the old map until it first visits `X^`. By (2.7) the value (cost, plus `c` when starting in `o_b`) of a route at a point of `X^` is at least `r + P l - h - gamma H` when it first gets there. So `D'(x_0) = r`; the points `p_A, p_B` keep their types; for `y in Y_sg`, `D'(y) = D(y)`, and `y` keeps type A. The shortest routes from `x_0` to `y in Y_sg` do not visit `X^`, so

    d'(x_0,y) <= xi(y) + C N^2 H/P + 2 delta H.                                                                    (2.9)

**All good routes use the crossing.** Take `v_-, v_+ in M_n` within `h` of `z_- - 4 gamma H e` and `z_+ + 4 gamma H e` (there are such points by (2.2)). By (2.7), `D(v_-) <= r + P l - 2 gamma H - h`, less than at any first visit to `X^`; so `D'(v_-) <= D(v_-)`. Also `V(v_+) <= V(x_0) - (P+1) l - 2 gamma H - h`, less than `V` anywhere in `X^`; so `V'(v_+) <= V(v_+)`. With (2.4) and (2.5)

    U' <= D(v_-) + V(v_+) + l - g_0 H + 12 K_2 gamma H <= U + h^6 - g_0 H + 12 K_2 gamma H <= U - 3 g_0 H/4.       (2.10)

A route that does not visit `X^` has value `>= U`. So every route in the new map with value `<= U' + 2 th H` visits `X^`. Let `z, z'` be its first and last points in `X^`, `t_z` its value at `z`. The last part costs at least `V(z') >= V(x_0) - xi(z') - gamma H`, the middle part at least `xi(z') - xi(z) - B_2 H` by (2.3). As `U' + 2 th H <= U <= r + V(x_0)`,

    t_z <= r + xi(z) + (B_2 + 1) H.                                                                                (2.11)

*Every such route passes through `Y_sg` before `z`.* Let `u` be a point before `z`, at distance `<= 5l` from `z`. Then `t_z >= D(u) + d(u,z) >= r + xi(u) + |z-u| - C_2(h^6 + delta H + eta(u)^2/E) - delta H`. So `|z-u| - (xi(z)-xi(u)) <= C_3 H + C_2 eta(u)^2/E`, with `C_3` independent of `N, P, G`. Multiply by `|z-u| + xi(z) - xi(u) <= 10 l`: with `x = |eta(u)-eta(z)|` and `|eta(z)| <= 2NW`,

    x^2 <= 10 C_3 W^2 + (20 C_2/G) x^2 + (80 C_2 N^2/G) W^2 ,   so  x <= C_4 W  for G large,

`C_4` independent of `N, P, G`. The sources are far away. So the route has a last point `u` at distance `5l` from `z` before `z`; there `xi(z) - xi(u) >= 5l - O(H)`, so `xi(u) < (P-2) l`. Between `u` and `z` the route crosses the line `xi = (P-2)l`, in a point `y` with `|eta(y) - sg N W| <= (C_4 + 2) W <= NW/2`, if `N >= 2C_4 + 4`. So `y in Y_sg`.

**Conclusion.** Take a shortest route for `U'` and such a point `y` on it. Then `V'(y) = U' - D'(y)`, and by (2.9), (2.7)

    D'(x_0) + V'(x_0) <= r + d'(x_0,y) + U' - D'(y) <= U' + (C N^2/P + 2 delta + gamma) H <= U' + th H,

if `P` is large depending on `N`. With (2.6) and the types of `p_A, p_B` this is `E'_q(h, th H, c)`. Now let `E'_(q')(h, th H, c)` hold and let `x` be a point of type B in `B(x_(q'),h)`. Go from `o_b` to `x` by a shortest route, and then to the right face. By (1.1) the value is `<= U' + th H + 2h^5 <= U' + 2 th H`. So this route visits `X^`, and before that it passes a point of type A. All points up to `x` have type B; so `X^` is visited after `x`, and `D'(x) <= t_z`. Hence `r'(q') <= t_z + h^5 <= r + C l`, and `|r'(q) - r| <= h^5`.
QED

## 3. The right scale

Fix a cell `q` with `p = x_q` at distance `> h^10000` from the faces. In each dyadic interval that contains a record in `[h^200,h^8000]` choose one. Index them by `i`, `2^i < l <= 2^(i+1)`, keeping one for each `i`. The set `II` of indices has between `c log h` and `C log h` elements.

**Lemma 3.1 (the chance for a crossing).** Let `B_2` be large (depending on the estimates of chapter 2 and on `p_1`), then `P >= C`, then `A_*` large. For `i in II`, outside an event of probability `<= exp(-ck)`, for all candidates `X` at `i`: (2.2) holds, and for a filling of `X` by new points, (2.3), (2.4), (2.5) and "`O'_a(p)` for all `a in [Pl/8, 2Pl]`" hold together with conditional probability `>= p_1^k/2`. This test depends on `w` at distances between `Pl/16` and `16 P l` from `p` only.

*Proof.* In `X` place `k` copies of the rectangle of Lemma 6.1 of chapter 2 one after the other along the middle line; this is possible since `W = k w(s) >= B_1 w(s)`. With probability `p_1^k` each of them has a certified route, whatever is outside. If moreover any two points within `4h'` of a common end of two copies are joined at a cost `<= C h'`, we get (2.4), since `k C h' = o(H)`. The new map as a whole has the law of the old one. So the following have small probability, on the average over the old points:

* some of these connections fail, or (2.5), or `O'_a(p)` for one of the `a`: at most `l^C exp(-c h^(1/25))`, by Lemma 6.2 of chapter 1;
* (2.3) fails: at most `C l^C exp(-c_0 B_2 k)`, by Lemma 4.1 of chapter 2 with `B = 3` (distances `<= 3l`), `nu = 1` and `u = B_2/2 >= 1`, and local errors. So `c_0` does not depend on `B_2`.

Let `f_X` be the conditional probability that one of these occurs. `P(f_X > p_1^k/2) <= 4 C l^C exp(-(c_0 B_2 - |log p_1|) k)`. Choose `c_0 B_2 > 2 + |log p_1|`. Since `l <= h^8001`, and there are `<= C l^2` candidates, `A_*` large absorbs the powers of `l`. (2.2) fails with probability `<= l^C exp(-c h^(1/5))`. All these costs are decided within `C l` of `X`, outside an event `N_a^c` of chapter 2 with `a = 2l`; count it as a failure too. For `P` large the distances from `p` are as stated. QED

**Tests in rings.** Let `r_j = 2^j >= h`. Let `N*_j` be the event that `N_a(x)` of chapter 2 holds with `a = c_6 r_j`, `c_6 = 1/(4 C_1)` with `C_1` from the definition of `N_a`, for all `x` of a net in the ring `r_j <= |x-p| <= 2r_j`; it is decided at distances between `r_j/2` and `4r_j` from `p`, and `P(N*_j fails) <= e^(-c r_j)` for large `h`. For `r_j >= h^5` let

    Z_j = sup | T(x,y) - |x-y| | / ( k R(r_j/k) )   over r_j <= |x-p| <= 2r_j, |x-y| <= c_6 r_j   (x, y points of the plane or of roads),

and `Z_j = infinity` if `N*_j` fails. (All points of the plane are admitted, so that a segment may be divided anywhere. In particular the distance from `x` to its nearest vertex `x*` is at most the error allowed, since `T(x,x*) = 0`.) For `h <= r_j < h^5` let `Z_j = 0` or `infinity`, according to `N*_j`. By Lemma 4.1 of chapter 2, for every `nu > 0`, if `A_*` is large depending on `nu`,

    P(Z_j > u) <= exp(-c(nu) u k) + e^(-ch)     for u >= nu.                                                          (3.1)

**Lemma 3.2.** There is a constant `C_5`, depending on `G`, and `nu > 0`, such that (2.1) holds for the index `i` if `I(q) <= h` and

    Z_j <= nu 2^((alpha/2)(i + C_5 - j))     for all j <= i + C_5 with r_j >= h.                                        (3.2)

*Proof.* On `I(q) <= h` and `N*_j` for all these `j`, two points of `M_n` in `B(p,2r_j)` are joined at a cost `<= C r_j + h^5`: go outwards from ring to ring, with (1.1) in `B(p,1.45h)`. In particular two points of `B(p,2h^5)` are joined at a cost `<= C h^5`. Let `x, y in M_n ∩ B(p,2Gl)`. For the upper bound follow the segment `xy`, for the lower bound a shortest route. The part between the first and the last visit to `B(p,h^5)` counts as one piece, with an error `<= C h^5`. Cut the rest: from a point
in the ring `r_j <= |.-p| < 2r_j` go on until the distance `c_6 r_j` is reached. Every full piece costs at least `c r_j` and lies in `B(p,3r_j)`, and by what was said a shortest route spends at most `C r_j` between its first and last visits there. So a bounded number of pieces starts in each ring. The sum of the errors is at most

    C h^5 + C nu k sum over j <= i+C_5 of R(r_j/k) 2^((alpha/2)(i+C_5-j)) <= C h^5 + C(G) nu k R(s),

because `R(r_j/k) <= C 2^(-alpha(i-j)) R(s)` for `j <= i`, and Proposition 3.3 of chapter 2 covers the last `C_5` rings. As `h^5 = o(H)`, choose `nu` small. QED

**Lemma 3.3.** There is an event `Bad_q`, decided by `w` in `B(p, h^9000)`, with `P(Bad_q) <= exp(-c (log h)^2)`. If `I(q) <= h` and `Bad_q` does not occur, there is an index `i in II` for which (2.1) and the test of Lemma 3.1 hold.

*Proof.* `Bad_q`: for no `i in II` both (3.2) and the test of Lemma 3.1 hold. For each `j` let `N_j` be the number of `i in II` for which the inequality of (3.2) at `j` fails, plus 1 if `j in II` and the test of Lemma 3.1 fails at `j`. If `N_j >= t >= 2`, some inequality fails with `i + C_5 - j >= t-2`. So `P(N_j >= t) <= exp(-c k 2^((alpha/2)(t-2))) + e^(-ch)`, and `P(N_j >= 1) <= C e^(-ck)`. As `N_j <= C log h`, the terms `e^(-ch)` add at most `exp(C (log h)^2 - ch)` to an exponential moment,
and for a small constant `t_0`, `E exp(t_0 k N_j) <= 1 + e^(-ck)`. `N_j` depends on `w` at distances between `c r_j` and `C r_j` from `p`; so for `j` in one residue class modulo a constant `b` the `N_j` are independent. On `Bad_q` the sum of the `N_j` over one of the classes is at least `|II|/b`. Hence

    P(Bad_q) <= b e^(-t_0 k |II|/b) (1 + e^(-ck))^(C log h) <= exp(-c (log h)^2).      QED

## 4. The recursion

**Proposition 4.1.** There are `C, h_1`, independent of `n, a, b`, with `J(h) <= C h^C` for `h >= h_1`.

*Proof.* We show for large `h`

    J(h) <= h^C + exp(-c (log h)^2) J(h^63000).                                                                     (4.1)

*Near the right face.* Let `p` have distance `<= h^10000` from it. By Lemma 6.1 of chapter 1 at the scale `2h^10000 >= I(q)`, `V(x(q)) <= h^C`. So `U - h^C <= r(q) <= U + h^6`, and by Lemma 1.1 there are at most `h^C` such contacts for given `c`. For given `w`, `c` lies in a set of length `<= 4h^6` by (1.2).

*Near the left face.* Let `p` have distance `<= h^10000` from it. The cells with `|p-o_a| <= h^20000` are few; use (1.2) again. For the others, `d_0 = |p-o_a|`, (1.2) gives a route from `o_a` through `x(q)` to the right face of cost `<= F(a) + 2h^6 <= F(a) + (d_0/2)^(1/2)`, and `(x(q)-o_a).e_1 <= h^10000 + h < |x(q)-o_a|/2`. By Lemma 5.1 of chapter 2 the probability of this event, which does not depend on `c`, is `<= C exp(-c d_0^sigma)`. Multiply by `4h^6` and sum over the cells.

*Inside, tests succeed.* Let `L_(q,i)(c)` be the event that `E_q(h, th H, c)` holds and `r(q) >= r(q') - C l` for all `q'` with `E_(q')(h, th H, c)`; `H, l` belong to `i`. Let `E_q(h,c)` hold without `Bad_q`. Then Lemma 3.3 gives an `i`, and Proposition 2.1 a candidate `X`, such that a new filling of `X` gives `L_(q,i)(c)` with conditional probability `>= p_1^k/2`; for (2.6) note that `In_h(q)` and `O_a(p)` for the other `a` are not touched. Sum over all candidates and all `i`: a map with a new
filling has the same law, so

    P(E_q(h,c) without Bad_q) <= 2 p_1^(-k) sum_i C l^2 P(L_(q,i)(c)).

For given `w, c, i` the times of all `q` with `L_(q,i)(c)` lie in one interval of length `C l`. By Lemma 1.1 their number is `<= h^C`, and by (1.2) `c` lies in a set of length `<= 4 th H`. So the integral over `c` of the sum over `q` is `<= h^C`, since `p_1^(-k) <= h^C`.

*Inside, tests fail.* `Bad_q` is decided in `B(p,R_0)`, `R_0 = h^9000`, and `E_q(h,c) ⊂ E_q(R_0,c)`. Corollary 7.2 of chapter 1 with `Y_q = Bad_q` gives at most `2 exp(-c (log h)^2)(J(R_0^7) + R_0^22)`. This proves (4.1).

*Iteration.* Let `C_7` be the exponent in (4.1), `d = C_7 + 1`, `j(h) = J(h) h^(-d)`. For large `h`, `j(h) <= 1/2 + j(h^63000)/2`. By (1.3), `j(u) <= C(n)` for all `u`, if `d >= 18`. So `j(h) <= 1`. QED

**Corollary 4.2.** `E (F(a) - F(b))^2 <= C|a-b|` for all integers `a, b` and all `n >= 1`.

*Proof.* `J` is monotone, so `J(R^7) <= C R^C` for all `R >= a_0`. By Proposition 8.1 of chapter 1 each unit step costs at most a constant. (For `n < a_0` the left side is `<= C(1+|a-b|)`, trivially.) QED

## 5. The upper bound

**Theorem 5.1.** `| T_s - s |_1 <= C s^(1/3)` for all `s >= 1`.

*Proof.* Suppose `q(n)/n^(1/3)` is unbounded. It takes new maxima at a sequence `n -> infinity`. As `1/3 > alpha`, these are records for large `n`. Put `Q = q(n) = R(n)`, `W = (nQ)^(1/2)`. Then `W/Q^2 = (q(n)/n^(1/3))^(-3/2) -> 0`.

Let `H` be large and fixed, `b = ceil(6HW)`. For `j = 0, b` let `X_j = (F(j) - n)/Q`. Let `F*(j)` be the smallest cost of a route from `o_j` to the right face which meets only cells `q'` with `B(x_(q'),rho(q')) ⊂ {|x_2 - j| <= 2HW}`, and `Y_j` the value of `(F*(j)-n)/Q`, cut off at `H` and `-H`. `Y_0` and `Y_b` are independent. By Lemma 6.2 of chapter 2, and since `rho(q') <= HW/2` for all cells on the way outside an event of probability `o(1)` (Lemma 2.1 of chapter 1), `F*(j) = F(j)` outside an event of probability `<= C e^(-cH^2) + o(1)`, and `E X_j^4 <= C`. So

    limsup ( E (X_j - Y_j)^2 )^(1/2) <= C/H + C H e^(-cH^2),        so   limsup |Cov(X_0,X_b)| -> 0   for H -> infinity.

By stationarity and Corollary 4.2, `2 Var F(0)/Q^2 = E(X_0-X_b)^2 + 2 Cov(X_0,X_b) <= C(1+6HW)/Q^2 + 2 Cov(X_0,X_b)`. Let `n -> infinity`, then `H -> infinity`: `Var F(0) = o(Q^2)`. But `E F(0) >= n - C (log n)^C` and `P(F(0) <= n - c_1 Q/2) >= p_1/2` by Corollary 5.2 and Lemma 6.2 of chapter 2. This is a contradiction. QED

**Corollary 5.2.** For `r >= 1`: `0 <= E D_r - mu r <= C r^(1/3)`, `sd(D_r) <= C r^(1/3)`, and for `1 <= H <= c r^(1/3)` every shortest route stays within `H r^(2/3)` of the segment from `0` to `r e_1`, outside an event of probability `<= C exp(-c H^2)`.

*Proof.* `D_r = mu T_r`. By Lemma 2.2 of chapter 2 with `alpha = 1/3`, `A_L = C L^(1/3)`, the routes stay within `H r^(2/3)` of the *line* through `0` and `r e_1`. If a route also passes a point `z` which lies more than `H r^(2/3)` beyond an end of the segment, then `|z| + |z - r e_1| >= r + 2H r^(2/3)`, while the errors of `T(0,z)`, `T(z, r e_1)` and `T_r` have norm `<= C r^(1/3)` for `|z| <= C r`. A union over the cells of `z` gives a probability `<= C r^C exp(-c H r^(1/3)) <= C exp(-c H^2)`, as `H <= c r^(1/3)`. (Rename `H`.) QED

---

# Exact orders, chapter 4. The lower bound, all lengths, and the wandering

**Main Theorem.** For the networks of chapter 1 `mu > 1`, and there are `c, C > 0` such that for all large `r`

    c r^(1/3) <= sd(D_r) <= C r^(1/3),        0 <= E D_r - mu r <= C r^(1/3).

Let `T_r` be the largest distance of a point of the shortest route from the segment between its ends. For every `eps > 0` there are `0 < c' < C'` with

    P( c' r^(2/3) <= T_r <= C' r^(2/3) ) >= 1 - eps      for all large r.

All this holds for the shortest route between the vertices nearest to `0` and `r e_1`. It also holds for two vertices at distance exactly `r`, that is, for points put at `0` and `r e_1`; then the bound for the mean reads `|E D_r - mu r| <= C r^(1/3)`.

Both bounds are proved by contradiction, along subsequences; so none of the constants gets an explicit value. The upper bounds are Corollary 5.2 of chapter 3. For the lower bounds we move one source *away* from the other. The plan of Sections 1 to 5 is that of the draft `research/archive/20261213T021053Z/separating.tex` in github.com/scottnarmstrong/FPP-fluctuations (for bounded densities of unit range, without a Lean proof). Written here: the local scales, the network version of the transfer, a way to let two routes meet at an irregular place (Section 5), and Section 7.

**Order of the constants.** `b_* >= 1` (Section 5); then `C_b` (Lemma 2.2); `B`; small `gamma`, then small `lam`; `k`; then `L` large; `D_*` = first power of 2 above `L^(10^6)`; `R_*` = a power of 2 with `R_* >= D_*^8`; and at last `n -> infinity`. In this chapter `C, c` do not depend on `L, R_*, n, a, b`.

## 1. The coupling

Fix integers `a < b` and a real `c`. We compare `U = min(F(a), F(b)+c)` with `U~ = min(F~(a-R_*), F~(b)+c)`. The exploration is that of Section 8 of chapter 1. The place of a cell with label A is the cell `R_*` below; the place of a cell with label B is the cell itself. Every cell `v` has an independent Poisson content `t(v)`, which is used in `w~` if the place `v` stays free. The labels depend on `w` only.

*Two more fields, on the old coordinates.* `w^A` has in the cell `u` the points of `w` if `u` has label A, and otherwise the points of `t(u - R_* e_2)`, moved up. `w^B` has in `u` the points of `w` if `u` has label B, and otherwise those of `t(u)`.

**(1.1)** `w~, w^A, w^B` *are Poisson processes. Given `w` outside a disc `B(p,R)`, the restrictions of `w^A` and `w^B` to the cells inside the disc are Poisson processes; so is the restriction of `w~` to the cells `v` with `v, v + R_* e_2 ⊂ B(p,R)`.* As in Section 8 of chapter 1: when a cell inside is revealed, it has been decided whether its content or the substitute is used, and both are independent of all that is known.

**(1.2)** *If no cell which meets `B(x_z - R_* e_2, r)` has label B, then `w~` in this disc is `w^A` in `B(x_z,r)`, moved down by `R_*`. If no cell which meets `B(x_z + R_* e_2, r)` has label A, then `w~ = w^B` in `B(x_z,r)`.* In the first case a place there can only be taken by the cell `R_*` above it, if this has label A. The second case is similar.

`I^A(q), I^B(q), I~(q)` are the irregularities with respect to these fields.

## 2. The price of the transfer

**Rough directions.** For a cell `q` and a power of 2 `r` let `Sh_r(q)` be the event that, for all `x, y in M_n ∩ B(x_q, C_0 r)` (`C_0 >= 8` a constant), every route of `G` from `x` to `y` costs at least `|x-y| - r^(0.95)`, and, if `n >= r/C_0`, `d(x,y) <= |x-y| + r^(0.97)`. By Lemma 4.2 of chapter 2 it fails with probability `<= C exp(-c r^sigma)`; with the event `N_r` of chapter 2 in its definition it is decided in `B(x_q, C r)`. For a source `o` let `Dir(o,R_0)` be the conclusion
of Lemma 5.1 of chapter 2 for `R_0` and all routes from `o` of cost `<= F(o) + b_*`. It fails with probability `<= C exp(-c R_0^sigma)`, and it does not depend on `c`.

**Lemma 2.1 (rough directions).** Let `l_0` be large (depending on `b_*`), `|x_q - o| >= 8 l_0`, and suppose `Sh_r(q)` for all `r >= l_0` and `Dir(o, |x_q-o|/4)`. Let `g` be a route from `o` to the right face of cost `<= F(o) + b_*`, and `x` a point of `g` with `|x-x_q| <= mu + 2`. Then for every point `y` of `g` with `r = |x-y| >= 8 l_0`, the angle between `e_1` and the direction from the earlier to the later of the two points is at most `C r^(-1/100)`.

*Proof.* `d_0 = |x-o|`. Let `f` be the first point of `g` on the right face. Up to `f` the route costs at least `F(o)`, so after `f` at most `b_*`, and it stays within `mu b_*` of `f`. If one of `x, y` comes after `f`, put `f` in its place: this changes the direction by at most `C b_*/r`, which is less than `r^(-1/100)` for large `l_0`. (Then `mu + 2` becomes `mu + 2 + mu b_*` and `r` drops by at most `mu b_*`, which is harmless for large `l_0`. Both cannot come after `f`, as `r >= 8 l_0`.) So we may assume that `g` ends in `f`. Let `z_0` be its last point on the left face. By `Dir`, `|z_0-o| <= d_0^(0.6)`, the part up to `z_0` stays within `C d_0^(0.6)` of `o`, and `x` comes after `z_0`. After `z_0` the route is free. By `Dir` every point `x'` of `g` with `|x'-o| >= |x_q-o|/4` satisfies `|x'-o| <= 2 (x'-o).e_1 <= 2n`. This holds for `x`; so `|x_q-o| <= 2n + mu + 2`, all of `g` lies in `B(x_q, 5n)`, and `r <= 4n`. By `Sh` at a multiple of `n`, for points `z_0, ..., f` of the route in order the sum of the distances is at most `n + C n^(0.97)`. So a chord between two such points (up to three points between `z_0` and `f`) is longer than its projection to
`e_1` by at most `C n^(0.97)`; if its length is `>= n/8`, its angle with `e_1` is `<= C n^(-0.015)`.

One of `z_0, f`, say `e`, has distance `>= n/2` from `x`. *`y` on the side of `e`.* If `r < n/8`, choose a point `y_1` further on this side at distance `2r` from `x`. The triangle `x, y, y_1` has excess `<= C r^(0.97)`, so by the cosine law the directions from `x` to `y` and to `y_1` differ by `<= C r^(-0.015)`. Repeat until the distance is `>= n/8`, and sum. *`y` on the other side, not before `z_0`.* If `r < n/8`, compare with the point at distance `r` on the side of `e`: the triangle through `x` has excess `<= C r^(0.97)`. *`y` before `z_0`.*
It is within `C d_0^(0.6)` of `z_0`, and `r` is comparable to `d_0`; so its direction differs from that of `z_0` by `<= C d_0^(-0.4)`. QED

**Fences.** Let `h_b` be the least power of 2 with `h_b >= a_0`, `h_b^6 >= b_*`; `R_*` is taken so large that `4 h_b <= R_*/100`. For a cell `q`

    R^A(q) = 4 max(I(q), I^A(q), h_b),    R^B(q) = 4 max(I(q), I^B(q), h_b),    R'(q) = 4 max(I(q), I~(q), 64 R_*).

`q` is *bad* if one of `I(q), I^A(q), I^B(q)` is `> R_*/400`, or `Sh_r(q)` fails for some `r >= R_*^(1/2)`, or `Dir(o, max(|x_q-o|/4, R_*/100))` fails for `o = o_a` or `o = o_b`. Let

    L(c) = sum over q with E_q(R^A(q),c) of R^A(q)^6  +  the same with R^B  +  sum over bad q with E_q(R'(q),c) of R'(q)^6.      (2.1)

**Lemma 2.2.** `∫ E L(c) dc <= C_b` for all large `R_*` (depending on `b_*`), all `n, a, b`; `C_b` depends on `b_*` only.

*Proof.* `J(h) <= C h^C` by Proposition 4.1 of chapter 3. We use Corollary 7.2 of chapter 1.
*First sum.* If `R^A(q) = R > 4h_b`, then `I(q)` or `I^A(q)` is `R/4`. This is decided in `B(x_q,R/2)`, and has probability `<= C exp(-c R^(1/5))` given `w` outside `B(x_q,R)`, by (1.1). So the sum contributes at most `C sum_R R^6 exp(-c R^(1/5)) (J(R^7) + R^22) + (4h_b)^6 J(4h_b)`. The second sum in the same way.
*Third sum, `R'(q) = R > 256 R_*`.* Then `I(q)` or `I~(q)` is `R/4 >= 128 R_*`. For `I~` use the last part of (1.1); the cells in `B(x_q,R/2)` satisfy its condition. The same sum over `R > 256R_*` is `<= 1`.
*Third sum, `R'(q) = R = 256 R_*`.* If `I, I^A` or `I^B` has the value `a' > R_*/400`, or if `Sh_r(q)` fails, erase the disc of radius `C(a'+R_*)` or `C(r + R_*)`: the contribution is at most the sum over `a'` or `r` of `(256R_*)^6 exp(-c r^sigma) C (r+R_*)^C`, with `r >= R_*^(1/2)`; it is `<= 1` for large `R_*`. If the event `Dir` in this definition fails, use that for given `w, t` the set of possible `c` has length `<= 4 (256R_*)^6`, by (1.2) of chapter 3: at most `R_*^C sum_q exp(-c max(|x_q-o|,R_*)^sigma) <= 1`. QED

**Lemma 2.3 (transfer).** For almost every `c` the following holds. Let `g` be a route of the old map from `o_a` to the right face, of value `<= U + b_*`, all of whose points have type A. Write `x^-` for `x - R_* e_2`. There is a set of cells `z` in (2.1), each with a fence `Phi~_z` of the *new* map of scale `R_z` (the number belonging to `z` there), such that

1. `g^-` is a route of the new map wherever it is outside these fences;
2. any part `g[x,y]` can be replaced by a route of the new map from `x'` to `y'` of cost at most `cost(g[x,y]) + sum of R_z^5`. Here `x' = x^-` if `x^-` is outside all fences, and otherwise `x'` may be any point of a certain fence which has `x^-` inside or on it; the same for `y'`. If `x = o_a`, then `x' = o_(a-R_*)`; if `y` is on the right face, so is `y'`.

*For routes from `o_b` with type B the same holds with `x^- = x`. In particular `U~ <= U + L(c)`.*

*Proof.* Type A. As in chapter 1, `g^-` agrees with the new map in the cells `q` for which all cells of `N(q)` have label A and no cell of `N(q) - R_* e_2` has label B. Let `q` be another cell visited by `g`, `x in q` a point of `g`. As `g` has type A and value `<= U + b_*`, `D(x) + V(x) <= U + h_b^6`. We look for a cell `z` whose fence surrounds `q - R_* e_2`.

**(G)** *Suppose there is a point `y'` of type B with `|y' - x^-| <= R_*/10`. Then `q` is bad.* A shortest route from `o_b` to `y'` has type B and does not meet `g`. Prolong `g` by horizontal rays to the left of `o_a` and to the right of its end. This curve divides the plane; `o_b`, and so `y'`, is above it, while points far below are below. So the vertical ray down from `y'` meets `g` in a point `x''` with `|x''_1 - x_1| <= R_*/10`, `x''_2 <= x_2 - 0.9R_*`. If `|x_q-o_a| > R_*/25` and `q` is not bad, this contradicts Lemma 2.1 with `l_0 = R_*^(1/2)`. If
`|x_q-o_a| <= R_*/25`, then `|x''-o_a| >= 0.85 R_*` and `(x''-o_a).e_1 <= 0.15 R_*`, and `Dir(o_a, R_*/100)` fails.

*Case 1: a cell of `N(q)` has label B.* It got it from a cell `q'` with a first point `y'` of type B. Let `z` be the one of `q, q'` with the larger `rho`. As in chapter 1 `x, y' in B(x_z, 2rho(z)+6)`. If `R^A(z) > R_*/100`, then `z` is bad and `E_z(R'(z),c)` holds; its fence of scale `R'(z) >= 256R_*` in the new map surrounds `q - R_* e_2`. Let `R^A(z) <= R_*/100`; then `E_z(R^A(z),c)` holds. If no cell that meets `B(x_z - R_*e_2, 4R^A(z)+2)` has label B, then by (1.2) the new map has there the fence of scale `R^A(z)`
that `w^A` has around `z`, moved down, and it surrounds `q - R_*e_2`. (The larger rings around `z` may look different in the new map. They are not needed: for a fence of scale `a` the proof of Lemma 6.1 of chapter 1 uses only `O_a` and the number of points in the disc of radius `a`, and both are decided in the disc of radius `4a`.) If there is such a cell `v`, it got its label from a cell `q''` with a first point `y''` of type B. If `rho(q'') > R_*/400`, then `q''` is bad, `E_(q'')(R'(q''),c)` holds, and its fence surrounds `q - R_*e_2`. If not, `|y'' - x^-| <= 2rho(z) + 6 + 4R^A(z) + 2 + R_*/400 + 4 <= R_*/10`, since `rho(z) <= I(z) <= R_*/400`. By (G) `q` is bad, `E_q(R'(q),c)` holds, and we take `z = q`.

*Case 2: all cells of `N(q)` have label A, but a cell `u - R_*e_2`, `u in N(q)`, has label B.* It got it from `q'`, with `y'` of type B. If `rho(q)` or `rho(q')` is `> R_*/400`, take the cell with the larger one; it is bad, and as before its fence of scale `>= 256R_*` does it. If not, `|y'-x^-| <= R_*/10`, and `q` is bad by (G).

So item 1 holds. Item 2: go along `g^-` and the fences as in the proof of Proposition 8.1 of chapter 1; each fence is used at most once and costs at most `R_z^5`. Type B: the same after a reflection, with `w^B`, points of type A near `x + R_*e_2`, and rays upwards. For the last sentence take a shortest route for `U`. QED

## 3. Tests at a place

Fix a cell `q`, `p = x_q`, at distance `>= D_*^2` from both faces. `xi = x_1 - p_1`, `eta = x_2 - p_2`. Let `h_L` be the power of 2 next to `L^(1/100)`, and `tau = eps = alpha/10`. For `r_j = 2^j >= L^(1/2)` let

    Z_j = sup | T(x,y) - |x-y| | / ( R(r_j) (1 + (|eta(x)| + |eta(y)|)/w(r_j))^tau )    over r_j <= |x-p| <= 2r_j, |x-y| <= c_0 r_j

(points of the plane and of roads; `c_0 <= c_6`, the constant of chapter 3, Section 3), and `Z_j = infinity` if the event `N*_j` defined there fails. For `L^(1/10) <= r_j < L^(1/2)` let `Z_j = 0` or `infinity`, according to `N*_j`. `Z_j` is decided at distances between `r_j/2` and `4r_j` from `p`.

**Lemma 3.1.** Where `N*_j` holds, `Z_j` is bounded by a variable of norm `<= C`; and `P(N*_j fails) <= e^(-c r_j)`.

*Proof.* Let `r = r_j`. Let `|x-y|` be between `u` and `2u`, `u = 2^i >= r^(alpha/2)`, and `|eta(x)|, |eta(y)| <= Y w(r)`, `Y >= 1` a power of 2. Cover by rectangles of height `c w(u)` and length `c u min(1, w(u)/(Y w(r)))`. The angle of such a chord with `e_1` has sine `<= C Y w(r)/u`; so both rectangles lie within `C w(u)` of the line through their centres. By Lemma 2.1 of chapter 2 (rectangles, reference length `u`) the supremum of the error for a pair has norm `<= C R(u)`. There are at most `(2Yr/u)^C` pairs; the maximum has norm `<= C R(u) log(2Yr/u)`. Since
`R(u) <= (u/r)^alpha R(r)`, the sum over `u` and `Y` of `(u/r)^alpha Y^(-tau) log(2Yr/u)` converges. Shorter chords have errors of norm `<= C r^(alpha/2) log r <= C R(r)`. QED

**The scales.** `k` is fixed. By Corollary 7.2 of chapter 2 at least `c log L` dyadic intervals in `[L^100, L^4000]` contain a record `s`. For each chosen record let `l = ks`, `H = kR(s)`, `W = kw(s) = (lH)^(1/2)`, `2^i <= l < 2^(i+1)`, one for each `i`; `II` is the set of the `i`, `c log L <= |II| <= C log L`, with constants independent of `k`. `R(s) >= c L^5`.

**Test at `i`** (for one field): `Z_j <= B 2^(eps|j-i|)` for all `j` with `L^(1/10) <= r_j <= C D_*`.

**Lemma 3.2.** For every `A_0` there is `B` (independent of `k`) such that for large `L` in a Poisson field at least a third of the tests fail with probability `<= L^(-A_0)`.

*Proof.* Let `N_j` be the number of `i in II` which fail at `j`. Among `u` different `i` one has `|i-j| >= (u-2)/2`. So `P(N_j >= u) <= C exp(-cB 2^(eps(u-2)/2)) + exp(-c L^(1/10))`, and `E exp(cB N_j) <= 1 + C e^(-cB)` with a small `c`, since `N_j <= C log L`. The `N_j` with `j` in one residue class modulo a constant are independent. If a third fails, the sum over one class is `>= c log L`. There are `<= C log L` values of `j`. So the probability is `<= C exp(-cB log L + C e^(-cB) log L)`. QED

**Lemma 3.3 (chords).** Let `I(q) <= h_L` and let the test at `i` hold. Let `l/2 <= r <= D_*`, `2^j <= r < 2^(j+1)`, `b_j = B 2^(eps|j-i|)`. For `x, y in M_n ∩ B(p,C_0 r)`

    | T(x,y) - |x-y| | <= C b_j^2 R(r) (1 + (|eta(x)|+|eta(y)|)/w(r))^tau.

*Proof.* As in Lemma 3.2 of chapter 3, cut the segment, or a shortest route, into pieces of length `c_0 r_d` in the ring `r_d`, a bounded number for each ring outside `B(p,L^(1/2))`, and one piece for this disc. As there, two points of `B(p,2L^(1/2))` are joined at a cost `<= C L^(1/2)`: by the rings from `L^(1/10)` on, and inside by (1.1) of chapter 3, at a cost `<= C L^(1/2)`. So the error of this piece is `<= C L^(1/2) <= R(r)`. Let `Y` be the largest `|eta|` on the segment or route. For `d <= j`: `b_d <= b_j 2^(eps(j-d))`, `R(r_d) <= C 2^(-alpha(j-d)) R(r)`, `w(r) <= C 2^(0.85(j-d)) w(r_d)`. As `eps + 0.85 tau < alpha`, the errors add up to at most `C b_j R(r)(1 + Y/w(r))^tau`. For the segment `Y <= Y_0 = max(|eta(x)|,|eta(y)|)`; this is the upper
bound. The route passes a point at height `Y`, so the lengths of its chords add up to at least `|x-y| + c(Y-Y_0)^2/r`. With the upper bound, `((Y-Y_0)/w(r))^2 <= C b_j (1+Y/w(r))^tau`, hence `Y/w(r) <= C(1 + Y_0/w(r) + b_j)`. Insert this. QED

**Lemma 3.4 (alignment).** Suppose also `Sh_r(q)` for `r >= D_*/16` and `Dir(o, |p-o|/4)`. Let `g` be a route from `o` to the right face of cost `<= F(o)+b_*` through a point `z` with `|z-p| <= mu+2`. All points `x` of `g` with `-5l <= xi(x) <= -l` satisfy `|eta(x)| <= C_B w(l)`, with `C_B` independent of `k`.

*Proof.* Let `kap = 1/100`, `a_j = w(r_j)/r_j`. For a point `x` of `g` with `r = |x-z| in [l/2,D_*]`, `2^j <= r < 2^(j+1)`, let `v(x)` be the direction from the earlier to the later one of `x, z`. Let `M_1` be the supremum of `|v(x)-e_1| / ( D_*^(-kap) + 2^(2eps|j-i|) a_j )`. For `r >= D_*/2` the quotient is bounded by Lemma 2.1. For `r < D_*/2` take `y` further on the same side at distance `2r` from `z`; it exists, since both ends are far. (`z` comes before the first point `f` of `g` on the right face, because after `f` the route stays within `mu b_*` of `f`.) By Lemma 3.3 the triangle `z, x, y` has excess at most `C b_j^2 R(r) (1 + ...)^tau`, and `|eta(x)|/w(r) <= C |v(x)-e_1|/a_j + 1`. By the cosine
law, since `R(r)/r = a_j^2` up to constants,

    |v(x)-v(y)| <= C B 2^(eps|j-i|) a_j [ 1 + M_1( D_*^(-kap)/a_j + 2^(2eps|j-i|) ) ]^(tau/2).

Sum over the doublings `d = j, j+1, ...` up to `D_*`. By Proposition 3.3 of chapter 2 `a_d <= C 2^(-0.15(d-j)) a_j`. So the sum is at most `C B (1+M_1)^(tau/2)` times

    2^((1+tau)eps|j-i|) a_j + 2^(eps|j-i|) a_j^(1-tau/2) D_*^(-kap tau/2)  <=  2 ( 2^(2eps|j-i|) a_j + D_*^(-kap) ).

Hence `M_1 <= C + C B (1+M_1)^(tau/2)`, and `M_1 <= C_B`. As `D_*^(-kap) <= L^(-10000) <= w(l)/l`, all these angles are small, a point with `-5l <= xi <= -l` has distance between `l/2` and `6l` from `z`, and `|eta(x)| <= C_B w(l)`. QED

*Small errors.* By Proposition 3.3 of chapter 2 `R(l) <= C k^(beta-1) H`, so `w(l)/W = (R(l)/H)^(1/2) -> 0` for `k -> infinity`. If a field passes the test at `i` (and its irregularity at `q` is `<= h_L`), then by Lemma 3.3

    | T(x,y) - |x-y| | <= delta_k H     for x, y in B(p,Cl), |eta(x)|, |eta(y)| <= CW,      delta_k -> 0,                  (3.1)

for fixed `B`, uniformly in large `L`. In Lemma 3.4, `|eta(x)| <= delta_k W`.

## 4. The gain

**The rectangle.** For `i in II` let `X = X_i = { -3l-2 <= xi <= -2l+2, lam W/2 <= eta <= 3 lam W/2 }`, `h_2` the power of 2 next to `L^(1/2)`, `X^` its closed `h_2`-neighbourhood. (`h_2` must be small against `H >= c k L^5`; a power of `l` would not do, since only `R(s) >= c s^(1/20)` is known.) Consider for the field `w^A` the test

**(4.1)** *all squares of side `h_2/400` of a grid which meet `{h_2/10 <= dist(x,X) <= 9h_2/10}` are good; and if the points of `w^A` in the cells inside `X` are replaced by new ones, then with conditional probability `>= p_1^k/2` the resulting map contains a route of cost `<= l - g_0 H` from a point within `C s^(alpha/2)` of `u_-` to one within `C s^(alpha/2)` of `u_+`, the centres of the left and right side of `X`, and any two of its points within `10 gamma H` of `u_-`, or within `10 gamma H` of `u_+`, are joined at a cost `<= K_2(|x-y| + s^(alpha/2))`.*

As in Lemma 3.1 of chapter 3 (with `k` fast crossings in a row; now `k` is fixed), (4.1) fails with probability `<= exp(-L^c)` in a Poisson field.

**The switch.** Let `P` and `Q` be the shortest routes for `F(a)` and `F(b)`, `Delta = F(a)-F(b)`, `b_* = M + 1`, and

    Delta + M < c < Delta + M + 1.                                                                                         (4.2)

Then `U = F(a)`, and `Q` has value `F(b)+c <= U + b_*`. Suppose that `o_b` has type B and that `Q` contains a point of type A. Along `Q` the function `A - B` does not increase. So for almost every `c` there is a point `z` of `Q` such that `Q` has type B before `z` and type A right after it. Let `z'` be a point of `Q` after `z`, at a cost `<= 1` from it, of type A. Let `P_*` be a shortest route from `o_a` to `z'`, followed by `Q` from `z'` on. It has type A and value `A(z') + V(z') <= F(b) + c <= U + b_*`.

Let `q` be the cell of `z`, and `p = x_q`. We call `z` *good at `i`* if: `q` has distance `>= D_*^2` from both faces; `I(q), I^A(q) <= h_L`; `Sh_r(q)` for all `r >= D_*/16`, and `Dir(o, |p-o|/4)` for both sources; for all cells `q'` in `B(p,6l)` the number `rho(q')` is `<= h_2/8`, for `w` and for `w^A`; the test at `i` holds for `w` and for `w^A`, and (4.1) holds. `P_*` and `Q` pass within `mu+2` of `p`, so Lemmas 2.1 and 3.4 apply to both (with `o_a` and `o_b`).

**Lemma 4.1 (gain).** `gamma, lam, k` can be chosen, then `L` large, with the following property. Let `z` be good at `i`. Replace the contents `t(v)`, `v + R_*e_2 ⊂ X_i`, by new independent ones. With conditional probability `>= p_1^k/2`, given `w` and the old `t`,

    U~ <= U + L(c) - g_0 H_i/2,       where U~ and L(c) belong to the new t.

*Proof.* **Labels.** By (5.2) of chapter 1, `rho(q') <= C max(h_L, |x_(q')-p|^(1/10))` for all cells.

(a) *No cell inside `X` has label A.* We show that all points `x` of `M_n` in `X^` have type B; the label of a cell in `X` comes from a point in a cell `q'` within `rho(q') + 2` of it; by (5.2) `q'` is in `B(p,6l)`, so `rho(q') <= h_2/8`, and the point is in `X^`. `Q` crosses the vertical line through `x` before `z`, at a point `y` with `|eta(y)| <= delta_k W` (Lemmas 2.1 and 3.4), and `D(y) <= D(z) - 3ml/2`. By (3.1) `d(x,y) <= CW = o(l)`, so `D(x) <= D(z) - ml`. Suppose `A(x) <= B(x)+c`, and take a shortest route `f` from `o_a` to `x`. On it `A <= B+c`, so it does not meet `Q` before `z`. After `z`, `D >= U - V >= D(z) - b_*` on `Q`, but `D = A <= D(z) - ml`
on `f`. So `f` does not meet `Q`. Prolong `Q` horizontally to both sides. `o_a` is below this curve. The vertical ray up from `x` does not meet `Q`, since on `Q` in this range of `xi` only heights `<= delta_k W < lam W/2 - h_2` occur; so `x` is above it. Contradiction.

(b) *No cell that meets `B(p - R_*e_2, R_*^(1/4))` has label B.* Its label comes from a point within `R_*^(1/2)` of `p - R_*e_2`, by the bound on `rho`. Let `x` be such a point and suppose `B(x)+c <= A(x)`. A shortest route from `o_b` to `x` does not meet `P_*`; so `x` is above `P_*`, and the vertical ray down from `x` meets `P_*` in a point `y` with `|y_1-z'_1| <= 2R_*^(1/2)`, `z'_2 - y_2 >= R_*/2`. This contradicts Lemma 2.1.

By (b) and (1.2), in `B(p, D_*)` the new map, moved up by `R_*`, is the cut map of `w^A` (all look-out radii of `w^A` there are `<= D_*`, and `R_*^(1/4) >= D_*^2`). By (a) the new contents `t(v)` are the points of `w^A` in the cells inside `X`. So the replacement is that of (4.1). It does not change the map of `w^A` outside `X^`. Suppose it has the properties in (4.1).

**Large fences.** Let `R_z` belong to the cells in Lemma 2.3 for `P_*`, with the new `t`. If one of them is `>= H^(1/2)`, then `U~ <= U + b_* + sum R_z^5 <= U + b_* + L(c) - H`, since `R_z^6 - R_z^5 >= H` for this cell. This is enough. So let all be `< H^(1/2)`. (In particular none of these cells is bad.)

**Connections.** Let `x_-` be the last point of `P_*` with `xi = -4l` before `z'`, and `x_+` the next one with `xi = -l`. By Lemma 3.4 `|eta(x_-)|, |eta(x_+)| <= delta_k W`. Use Lemma 2.3 for the parts of `P_*` from `o_a` to `x_-` and from `x_+` to the end. The end `x'_-` of the first one, moved up by `R_*`, is within `4H^(1/2)` of `x_-`, and it is a point of the map of `w^A`; the same for `x'_+`. Let `v_-, v_+` be points of this map within `h_2` of `u_- - gamma H e_1`, `u_+ + gamma H e_1`. In the map of `w^A` before the replacement connect `x'_-` with
`v_-` and `v_+` with `x'_+` by shortest routes. As `W^2/l = H`, by (3.1) each costs at most

    l - gamma H + C lam^2 H + 2 delta_k H + C H^(1/2).

A route from `x'_-` that comes to `X^` costs at least `l - 2h_2 - 2 delta_k H - C H^(1/2)`. If `gamma > 2C lam^2 + 8 delta_k` and `L` is large, the connections do not come to `X^`, and they are still there after the replacement.

**Sum.** Join `v_-` to the crossing of `X` and the crossing to `v_+`, at a cost `<= 2K_2 gamma H` each. In the old map the part of `P_*` from `x_-` to `x_+` costs at least `3l - delta_k H` by (3.1). So

    U~ <= U + b_* + 2 sum R_z^5 - 3l + delta_k H + 2(l - gamma H + C lam^2 H + 2 delta_k H + C H^(1/2)) + 4K_2 gamma H + l - g_0 H
       <= U + L(c) - g_0 H + (4K_2 gamma + 2C lam^2 + 5 delta_k) H + b_* + C H^(1/2).

Choose `gamma <= g_0/(40K_2)`, then `lam`, then `k` (also with `k lam >= 4B_1 + 4`, so that the crossings fit), then `L`. QED

## 5. The two routes meet

**Lemma 5.1.** Let `n` run through records, `Q_n = R(n)`, `W_n = w(n)`. On a subsequence `(F([x W_n]) - n)/Q_n` converges in law, locally uniformly in `x`, to a continuous stationary process `Phi`, and `Phi(0)` is not constant.

*Proof.* Take a subsequence as in Lemma 3.1 of chapter 2, and `Phi(x) = min_y D_(0,1)(x,y)`. For bounded `x` the shortest routes end in `|x_2| <= HW_n` outside a small event: the proof of Lemma 6.2 of chapter 2 treats all starting points in an interval of length `W_n` at once, because Lemma 2.1 there does. By Lemma 5.1 of chapter 2, outside an event of probability `C exp(-c n^sigma)`, for all integers `j` in question: `F(j)` is at most the free cost from `(0,j)` to any point `(n,y)` with `|y| <= HW_n`, plus `C n^(alpha/2)`; and at least the smallest of these costs minus `C n^(alpha/2)`, since a shortest route is free from its last point `z_0` on the left face on, and
`|z_0 - o_j| <= n^(alpha/2)`. (The free routes to `(n,y)` are tilted against `e_1` by an angle `<= C H W_n/n`, which tends to 0. Lemma 5.1 there, used in their own direction, says that seen from an end they stay within an angle of 60 degrees of it; so they lie in `S` except near their ends.) So the limit is as stated. It is continuous, since `D_(0,1)(x,y) - (x-y)^2/2` grows only logarithmically. By Corollary 5.2 and Lemma 6.2 of chapter 2, `E Phi(0) >= 0` and `P(Phi(0) <= -c_1/2) >= p_1/2`. QED

Fix the subsequence, and a point `u` where the law of `Phi(0)` has no atom and `p_2 = P(Phi(0) <= u) in (0,1)`. As `Phi` is continuous, `P(Phi(0) <= u, Phi(x) <= u) -> p_2 > p_2^2` for `x -> 0`. So there are `delta_0, c_2 > 0` such that for large `n` in the subsequence and all integers `a, b` with `delta_0 W_n <= b-a <= 2 delta_0 W_n`

    P( F(a) <= n + uQ_n and F(b) <= n + uQ_n ) >= p_2^2 + c_2.                                                               (5.1)

**Lemma 5.2 (meeting).** There is `M`, depending on `c_2` only, such that for every fixed `d_0` and all large `n` in the subsequence, for these `a, b`: with probability `>= c_2/4` there is a point `y` of `Q` before its first visit to the line `x_1 = n - d_0`, with `A(y) - d(o_b,y) <= Delta + M`.

*Proof.* *Disjoint routes.* For a set `Y` of cells let `G_(a,Y)` be the event that there is a route from `o_a` to the line `x_1 = n-d_0`, of cost `<= n + uQ_n`, with `N(q') ⊂ Y` for all cells `q'` which it visits. By Lemma 2.1 of chapter 1 it is decided by `w` in `Y`. Suppose `F(a), F(b) <= n+uQ_n`, and let `Y_P` be the union of the `N(q')` for the cells which `P` visits before the line, `Y_Q` in the same way. If they are disjoint, `G_(a,Y_P)` and `G_(b,Y_Q)` occur. By Reimer's inequality the probability that `G_(a,Y)` and
`G_(b,Y')` occur for some disjoint `Y, Y'` is at most the product of the probabilities that there is a route from `o_a`, and one from `o_b`, to the line with cost `<= n+uQ_n`. (The inequality is for finite products of finite spaces. Outside a small event only cells in a fixed box matter. There are finitely many `Y`; approximate each `G_(a,Y)` by an event that depends on a finite partition of the contents of each cell in `Y`, apply the inequality, and let the error go to 0. See also Arratia, Garibaldi and Hales, arXiv:1508.05337.) From the
line to the right face one needs at most `C(d_0 + log^C n) = o(Q_n)`, outside a small event. So the product is `<= p_2^2 + o(1)`. With (5.1): with probability `>= c_2/2` some cells `q` of `P` and `q'` of `Q`, before the line, have `N(q) ∩ N(q')` not empty.

*A place where they are near.* Let `x in q` be a point of `P`, `y in q'` a point of `Q`, and `z` the one of `q, q'` with the larger `rho`; `x, y in B(x_z, 2rho(z)+6)`. Let `g(v) = A(v) - d(o_b,v)`. As `F(a) = A(x) + V(x)` and `F(b) <= d(o_b,x) + V(x)`, `g(x) <= Delta`. In the same way `g(y) >= Delta`. If `g(y) <= Delta + 1`, we are done, if `M >= 1`. Let `g(y) > Delta + 1`. Then for every `c` with `Delta < c < Delta+1` the point `x` has type A and `y` has type B, and `D(x) + V(x) = F(a) = U`. So **`E_z(4I(z),c)` holds for all `c` in an interval of length 1.** If
`4I(z) <= h`, then `g(y) <= g(x) + 2d(x,y) <= Delta + h^5`. So if `h^5 <= M`, either we are done or `4I(z) > h`. By Corollary 7.2 of chapter 1 the last case has probability at most

    ∫ sum_z P( E_z(4I(z),c), 4I(z) > h ) dc <= C sum over R > h of exp(-c R^(1/5)) (J(R^7) + R^22) <= c_2/4,

if `h` is large. Let `M = h^5`. QED

## 6. Records

Let `C_n(r) = E(F(a)-F(a+r))^2/2`.

**Proposition 6.1.** Let `b_* = M+1`. For suitable fixed `L, R_*`, and for large `n` in the subsequence, `C_n(r+R_*) - C_n(r) >= 1` for all integers `r in [delta_0 W_n, 2 delta_0 W_n]`.

*Proof.* Let `b = a + r`, `d_0 = D_*^2 + 2`, and let `c` be as in (4.2). By (6.1) of chapter 1 `A(o_b) >= mr`, and `Delta = O(Q_n) = o(r)` in probability; so `o_b` has type B, outside an event of probability `o(1)`. With probability `>= c_2/4`, by Lemma 5.2, `Q` has a point `y` before the line `x_1 = n-d_0` with `A(y) <= d(o_b,y) + Delta + M < d(o_b,y) + c`, of type A. So there is a switch `z`, at distance `>= D_*^2+1` from the right face. It has distance `>= 2D_*^2` from the left face, outside an event of probability `o(1)`: one of `|z-o_a|, |z-o_b|` is `>= r/3`; apply Lemma 5.1 of chapter 2 with
`R_0 = r/4` to `P_*` or to `Q`.

At the switch `D(z)+V(z) <= U + b_*`, and both types occur near `z`. So `E_q(max(4I(q),h_L),c)` holds for its cell `q`, if `L` is large. We show that the integral over `c` of the expected number of cells `q` with `E_q(max(4I(q),h_L),c)`, at distance `>= D_*^2` from both faces, which are not good at any `i in II`, tends to 0 for `L -> infinity`, uniformly in `R_* >= D_*^8`, `n, a, b`:

* `I(q)` or `I^A(q)` is `> h_L/4`: by Corollary 7.2 of chapter 1 and (1.1), at most `C sum over R >= h_L of exp(-c R^(1/5)) R^C`.
* `Sh_r(q)` fails for some `r >= D_*/16`: at most `sum_r exp(-c r^sigma) (C r)^C`.
* `Dir(o,|x_q-o|/4)` fails: `|x_q-o| >= D_*^2`; for given `w` the `c` lie in a set of length `<= 4h_L^6`; so at most `C h_L^6 sum_q exp(-c|x_q-o|^sigma)`.
* A third of the tests fails for `w` or for `w^A`: these are decided by the field in `B(p,CD_*)`; by (1.1) and Lemma 3.2 at most `C L^(-A_0) D_*^C`; choose `A_0`, and then `B`, so that this is `<= 1/L`. (4.1) or the bound for `rho` in `B(p,6l)` fails for some `i`: `|II| exp(-L^c) D_*^C`.

So `∫ P(there is a switch, good at some i) dc >= c_2/8` over the window (4.2), of length 1, if `L` and then `n` are large. (The window depends on `w`; integrate for each `w`.)

`Z(c) = U + L(c) - U~ >= 0` by Lemma 2.3. For one `i`, replacing the contents in Lemma 4.1 at the switch does not change the joint law of `(w,t)`, because the switch, the labels and the set of cells depend on `w` only. (If there is no switch, replace nothing.) So

    ∫ E Z(c) dc >= (p_1^k/2) (g_0 H_i/2) ∫ P(good at i) dc   for each i,   and summing over i,   ∫ E Z(c) dc >= c p_1^k g_0 c_2 min_i H_i / |II| >= c(k) L^5/log L.

As in Proposition 8.1 of chapter 1, over `|c| <= K(r+R_*+2)` (the window (4.2) lies in there, since `|Delta| <= Kr` and `R_* >= b_*`),

    C_n(r) - C_n(r+R_*) = ∫ (E U~ - E U) dc = ∫ E L(c) dc - ∫ E Z(c) dc <= C_b - c(k) L^5/log L,

and `C_b` depends on `b_*` only. Choose `L` so large that the right side is `<= -1`, then `R_*`. QED

**Theorem 6.2.** `q(n) >= c n^(1/3)` for all large records `n`.

*Proof.* Otherwise take records with `q(n)/n^(1/3) -> 0`, and a subsequence as in Lemma 5.1. Summing Proposition 6.1 over steps of length `R_*`, `C_n(r) >= delta_0 W_n/R_* - 1` for some `r`. By Lemma 6.2 of chapter 2, `C_n(r) <= C E(F(0)-n)^2 <= C q(n)^2`. So `q(n)^2 >= c W_n = c (n q(n))^(1/2)` and `q(n) >= c n^(1/3)` along the subsequence. Contradiction. QED

**Theorem 6.3.** `sd(T_n) >= c n^(1/3)` for all large real `n`.

*Proof.* *Records are dense.* Let `s < N` be two consecutive records. `R(t) t^(-alpha)` is constant for `s <= t < N`, and at `N` it is at most `C` times larger, by Proposition 3.3 of chapter 2. So `c N^(1/3) <= R(N) <= C R(s)(N/s)^alpha <= C s^(1/3) (N/s)^alpha`, and `N <= C s`.

Let `eps_0` be small. Choose a record `s` between `c eps_0 n` and `eps_0 n`, and `j = [n/s] - 1`. With probability `>= p_1^j` the `j` rectangles of Lemma 6.1 of chapter 2 along the axis have certified routes, each with a saving `c_1 R(s) >= c s^(1/3)`. The rest, of length `n' = n - js in [s,2s)`: by Lemma 5.1 of chapter 2, outside a small event the shortest free route from `(js,0)` to `n e_1` contains a part which is certified in `[js, infinity) x R` and begins within `s^(alpha/2)` of `(js,0)`; by Theorem 5.1 of chapter 3, with probability `>= 1/2` it costs at most
`n' + C s^(1/3)`. This depends on the points in `x_1 > js` only, so it is independent of the rectangles. The joints cost `C s^(alpha/2)` each, outside a small event. So with probability `>= c(eps_0) > 0`

    T_n <= n - c j s^(1/3) + C s^(1/3) + C j s^(alpha/2) <= n - ( c eps_0^(-2/3) - C eps_0^(1/3) ) n^(1/3) + o(n^(1/3)).

Choose `eps_0` so that the bracket is positive. As `E T_n >= n`, the claim follows. QED

## 7. The wandering from below

**Theorem 7.1.** For every `eps > 0` there is `delta > 0` with `P( T_r <= delta r^(2/3) ) <= eps` for all large `r`. (`T_r` is the wandering; costs are called `X_r` here.)

*Proof.* Suppose there are `p > 0`, `r_i -> infinity`, `delta_i -> 0` with `P(T_(r_i) <= delta_i r_i^(2/3)) >= p`. By Theorem 5.1 of chapter 3, Lemmas 2.1 and 2.2 of chapter 2 hold with `alpha = 1/3`, `A_L = C L^(1/3)`. So the compactness in Lemma 3.1 of chapter 2 holds for the fields

    D_(u,v)(x,y) = lim ( X( (ur, x r^(2/3)), (vr, y r^(2/3)) ) - (v-u) r ) / r^(1/3)

along a subsequence of `r = r_i`, with items 1 and 2 there, except for the last sentence of item 2, which needs records. (That proof uses `q(s) <= Q_s` only.) Let `k` be a positive integer. If `T_r <= delta_i r^(2/3)`, the shortest route crosses the lines `x_1 = jr/k` first at heights `<= delta_i r^(2/3)`, and `X_r` is the sum of the costs between these points, up to local errors. The limits are continuous in `x, y`. So with probability `>= p`

    D_(0,1)(0,0) = S_k := sum over j = 1, ..., k of D_((j-1)/k, j/k)(0,0).                                                      (7.1)

The `k` terms are independent with the same law. It is the limit of the law of `(X_(r/k) - r/k)/r^(1/3)`. By Theorem 6.3 and the bounded exponential moments each term has standard deviation between `c k^(-1/3)` and `C k^(-1/3)`, and a third absolute central moment `<= C/k`. So `S_k` has variance `>= c k^(1/3)`, and by the theorem of Berry and Esseen, for every `K`,

    P( |S_k| <= K ) <= C K k^(-1/6) + C k^(-1/2).

Choose `K` with `P(|D_(0,1)(0,0)| > K) <= p/2`; this does not depend on `k`. By (7.1), `p <= p/2 + C K k^(-1/6) + C k^(-1/2)` for all `k`. For large `k` this is false. QED

In words: a route that stays close to the line would be a chain of `k` independent pieces. Their sum would vary by `k^(1/2) (r/k)^(1/3) = k^(1/6) r^(1/3)`, more than the length does.

**Proof of the Main Theorem.** `mu > 1` is Lemma 7.0 of chapter 2. `D_r = mu T(0, r e_1)`. Corollary 5.2 of chapter 3 gives the upper bounds, Theorem 6.3 the lower bound for the standard deviation, and Theorem 7.1 the lower bound for the wandering. This is for the vertices nearest to `0` and `r e_1`; for two vertices at distance exactly `r` see Corollary 8.1. QED

## 8. Two vertices at distance r

So far the ends of the route are the vertices nearest to `0` and `r e_1`. Now let them be two vertices at distance exactly `r`. By the Mecke formula this means: put points at `0` and `r e_1`, and take the shortest route between them in the network on `w' = w ∪ {0, r e_1}`.

**Corollary 8.1.** What the Main Theorem says for the vertices nearest to `0` and `r e_1` holds for these routes too, with `|E D_r - mu r| <= C r^(1/3)` for the mean.

*Proof.* `X_r` is the cost for `w` as before, `X'_r` the cost of the shortest route from `0` to `r e_1` for `w'`. Let `q_0, q_1` be the cells of `0` and `r e_1`, and `i_0 = I(q_0)`, `i_1 = I(q_1)`, both for `w`. We show

    |X_r - X'_r| <= C (i_0^4 + i_1^4).                                                                                      (8.1)

*First case: `i_0 + i_1 <= r/8`.* The discs `B(x_(q_0), 4i_0)` and `B(x_(q_1), 4i_1)` are disjoint, and each new point lies in the disc of radius `i_0` or `i_1` around the centre of its cell. Use Lemma 4.1 of chapter 1 at both places, one after the other. Both maps have the same fences `Pi_0`, `Pi_1`, of cost `<= i_0^4` and `<= i_1^4`, and the same edges outside them. The four ends lie inside the fences, the nearest vertices because `rho(q_0) <= i_0`, `rho(q_1) <= i_1`. Inside a fence of scale `a` there are at most `2a^(5/2) + 1` vertices, and edges there are shorter than `3.1a`. So by item 4 of the lemma every vertex inside is joined to the fence at a cost `<= a^4`, in both maps. Take the shortest route in one map, from its last point on `Pi_0` to the next one on `Pi_1`. This part lies outside both fences, so it is a route of the other map. Add ways along the fences and to the ends; they cost at most `2(i_0^4 + i_1^4)`.

*Second case: `i_0 + i_1 > r/8`.* Let `a` be the least power of 2 with `a >= max(i_0, i_1, 2r)`; so `a <= 64 max(i_0, i_1)`. All four ends lie in `B(x_(q_0), a)`: the vertex nearest to `r e_1` is within `sqrt2 s(q_1) <= i_1/15` of it, because the grid square that contains `r e_1` holds a point, and `r + 1 + a/15 < a`. And `In_a(q_0)` and `Out_a(q_0)` hold. So by the fence of scale `a` around `x_(q_0)` both costs are at most `3a^4`.

*Length.* By (8.1) and (5.1) of chapter 1 every moment of `X_r - X'_r` is bounded, uniformly in `r`. So standard deviation and mean change by at most a constant.

*Straying.* Given `eps`, there is a constant `A` with `i_0, i_1 <= A` outside an event of probability `<= eps/2`. Then we are in the first case for large `r`, and the shortest route for `w'` gives a route for `w` between the nearest vertices whose cost is at most `X_r + C_A`. The two agree except within `C_A` of the ends: up to its last point on `Pi_0` the first one costs at most `2i_0^4`, and in the same way at the other end. So it is enough to have both bounds for all routes of `w` of cost `<= X_r + C_A`. *From above:* in Lemma 2.2 of chapter 2 and in Corollary 5.2 of chapter 3 a larger excess only adds a constant, and `C Q_s` or `C r^(1/3)` absorbs it. *From below:* in the proof of Theorem 7.1 the sum of the costs between the lines is then `X_r` up to `C_A` and local errors. After division by `r^(1/3)` this vanishes, and (7.1) follows as before. QED

---

