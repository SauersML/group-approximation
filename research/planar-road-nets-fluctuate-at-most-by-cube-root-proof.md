---
rg: 2
id: planar-road-nets-fluctuate-at-most-by-cube-root-proof
kind: route
title: "The proof for bounded densities with two growing regions is carried over to road networks: all local irregularities are absorbed by counting contacts from an allowance (log n)^C upwards"
target: planar-road-nets-fluctuate-at-most-by-cube-root
requires: [proximity-network-routes-are-at-most-linear, planar-passage-times-fluctuate-at-most-by-cube-root]
---

**Theorem 2.** Let `G` be a proximity graph on a Poisson process of rate 1 in the plane whose template is convex and lies between the open disc with diameter
`xy` and the lune of `x, y` (this includes the Gabriel graph, the relative neighbourhood graph and the beta-skeletons with `1 <= beta <= 2`), or the Delaunay triangulation. Let `D_r` be the route length between the points nearest to `0` and `r e_1`, and
`mu = lim E D_r / r`. There is `C` such that for `r >= 2`

    E |D_r - mu r|^2 <= C r^(2/3) (log r)^C ,

and with probability `>= 1 - C/r` every shortest route stays within `C r^(2/3) (log r)^C` of the segment from `0` to `r e_1`.

**Source.** [growth] = [`paper/growth.tex`](https://github.com/scottnarmstrong/FPP-fluctuations/blob/b2064d14d9cbde80b6406c311108ebe90cc466c4/paper/growth.tex) in the repository FPP-fluctuations. "Part 1" is `proximity-network-routes-are-at-most-linear` with its proof. [growth] proves the bound without logarithm for bounded densities of unit range.
The plan, the two-source coupling, the count of contacts, the gate and the recursion are theirs. We list for each statement there what changes. Labels in
brackets are the labels in that file. Where we write "as there", the computation is the same after the changes named.

**Why a logarithm is cheap.** In [growth] an increment of the point-to-line cost is bounded by `J(h_0)`, the expected number of contacts at a *constant* allowance `h_0`, and
`J(h) <= C h^C` for all larger `h`. If we start with `h_0 = (log n)^C` instead, we lose only a power of `log n`. All local irregularities of the network on scale `n` are smaller than that, outside an event of probability smaller than every power of `n`.

## 0. Conventions

Divide lengths of routes by `mu`. For vertices `m|x-y| <= T(x,y)` with `m = 1/mu`; this holds always. For points of the plane, `T(x,y) = T(x*,y*)`. By Part 1

    P( T(x,y) > K(|x-y| + t) ) <= C e^(-ct)    (t >= 1).                                    (0.1)

`T` satisfies the triangle inequality, so `E T_s >= s` where `T_s = T(0, s e_1)`. An edge `xy` is decided by the points in the disc of radius `|xy|` around `x` (Delaunay: with a witness disc of radius `<= a`,
by the points at distance `<= 2a`).

**Local version.** For a point `z` and `a >= 1` let `N_a(z)` be the event that (i) every disc of radius `a/100` with centre in `B(z, C_1 a)` holds a vertex, (ii) for any two points of `B(z, 2Ba)` at distance `<= a/100` the set `V` of Part 1 has at most `c_0 a` tiles, and at most `C a` vertices lie within 6 tiles of it. By Part 1 the two points are then joined at cost `<= K a/100`, with `K` large. It is decided by the points in `B(z, C_2 a)`, `P(N_a(z)^c) <= C a^C e^(-ca)`, and on it, for all `x, y in B(z, Ba)`: the shortest routes stay in `B(z, C_1 a/2)`, because
leaving costs at least `m` times the distance; so `T(x,y)` is decided by the points in `B(z, C_2 a)`, and steps of length `a/100` give `T(x,y) <= K(|x-y| + a/100)`.

This replaces the unit range and the inequality [ell] at scale `a`. The probability of failure is exponential in `a`; this is needed in Section 1.

## 1. Free costs ([growth], Section 3)

Take `s` integer. `q(s) = ‖T_s - s‖` in the psi_1 norm; it is finite by (0.1). `T_s/s -> 1` in probability by Kingman's theorem and ergodicity, and with (0.1) this gives `q(s) = o(s)`. So the Efron-Stein step there is not needed. `R, Q_s, W_s`, records: as there, over integers; the maximum is attained. **Always
`R(t) >= t^rho`, `rho = 1/100`.** So errors `(log s)^C` are `o(R(s))`. For non-integer lengths and for the passage from a net to all points add an error with exponential tail, whose maximum over `s^C` points has norm `<= C log s`.

*[cells].* The dyadic chain is unchanged; stop it at length `2^(-j) t < t^(rho/2)` and use (0.1) for the last step: the maximum over `t^C` points has norm `<= C t^(rho/2) log t = o(Q_t)`. For the improved exponential moment two places use the unit range.

* *Lower bound for steps.* Let `Y_i(j,k)` be the infimum of the costs of pieces of curves in the network that start on a road in cell `j` of one cut and end on a road in cell `k` of the next. (Costs between points of the plane would not do: if both points have the same nearest vertex, `T = 0`.) A route cut at its first hits of the cuts consists of such pieces. The cost of a piece is always at least `m` times the distance of its ends. On `N_a` around the initial cell `Y_i(j,k)` is local, and it differs from the infimum of `T` over the two cells by an error whose norm is `O(log a) = o(Q_a)`. If `N_a` fails, put `Y_i(j,k) = m max(a, (|d|-1) W_a)`, a lower bound. This changes `E exp(b theta (a - Y_i)/Q_a)` by at most
  `exp(b theta a/Q_a) C a^C e^(-ca)`, which is small for small `theta`, since `Q_a >= 1`. For steps with large slope as there.
* *Upper bound for `k` steps of length `a` on the axis, uniformly in `k`.* Call step `i` bad if `N_a` fails there, and let `I` be the set of bad steps. For `i in I` let `V(i)` be the set `V` of Part 1 for the segment of step `i`. Link two bad steps if their sets meet, and let `G` be a class of linked steps. The union `V_G` of its sets is connected with steps `<= 5`, and all tiles at distance 1 to 5 from it are good. The proof of Theorem 1 uses only this, so any two points of the segments of `G` are joined
  at cost `<= C(v_G + n_G)`, where `v_G` is the number of tiles of `V_G` and `n_G` the number of vertices within 6 tiles of it. Walk along the axis; at the first bad step of a class go at once to the end of its last step. Each class is used at most once. The sets `V_G` are disjoint, so a tile is within 6 tiles of at most 169 of them. Hence

      T_(ka) - ka <= sum_{i not in I} (T_i - a)_+ + C (v + n'),

  with `v` the number of tiles of the union of all `V(i)`, `i in I`, and `n'` the number of vertices within 6 tiles of it. For a *fixed* set `I` every component of this union meets the segments of `I`, and all its other tiles are bad. The number of such sets with `v` tiles is at most `C^(v + a #I)`, so `E exp(2 eps (v + n')) <= exp(C eps a #I)` for small `eps`. Also `P(all steps of I are bad) <= (C a^C e^(-ca))^(#I/b)`. By Cauchy-Schwarz and summation over `I`,
  `E exp(eps (v + n')) <= (1 + e^(-c'a))^k <= 2^k`, and `C theta/Q_a <= eps` for small `theta`. The steps outside `I` are local; Hölder as there. (Counting every step for itself would be wrong: one long bad cluster would be counted in each step it touches.)

*[tube], [arr], [negative].* As there; (0.1) and the local version replace [ell]. The bound `C exp(-c H^2)` in [tube] is used, and claimed, only for `H W_s <= C s`. The limits are continuous, since the oscillation of `T` on unit scale is `O(log L) = o(Q)` in norm. Disjoint time intervals: the local version at step length `tau L` holds with probability `-> 1`. In [negative] only `E T_L >= L` and [pressure] are used.

*[ratio].* The proof takes place in the limit; unchanged. *[exp].* As in [cells], with `k` steps of length `s`. In [tail], if `d_0 <= c nu k R(s)`, use (0.1): the probability is `<= C exp(-c u k R(s))`.

*[shape].* Allow a local error `r^(0.1)`; by (0.1) and a union bound it fails with probability `<= C exp(-c r^(0.1))`.

## 2. The network in a strip

Fix a large `n` and put `lam = (log n)^2`. In `S_n = [0,n] x R` take the vertices `w ∩ S_n` and the edges of the graph `G` of this point set of length `<= lam` (Delaunay: with a witness disc of radius `<= lam/2`; and among the edges with an end at distance `<= lam` from a face only those which are Gabriel edges of the points in the strip). The cost of an edge is its
length over `mu`, unless one end has distance `<= lam` from a face; then it is `K|xy| + lam`. Call the metric `d`. It depends only on the points in the strip and is invariant in law under vertical shifts. `V(x)` is the cost from `x` to the set of vertices
at distance `<= lam` from the right face, `F(a) = V((0,a))`. The graph is planar, with straight edges, so **two routes which cross have a common vertex.**

**Lemma 2.1.** There is an event `Good` with `P(Good^c) <= exp(-c (log n)^2)`, on which for all points in `[0,n] x [-n^3, n^3]`:
(a) every disc of radius `lam/20` with centre in the strip holds a vertex of the strip; edges have length `<= lam`; (b) `T(x,y) <= K|x-y| + lam`; (c) `d(x,y) <= K|x-y| + lam^6`; (d) every edge of the strip graph costs at least the free cost between its ends, hence `d >= T`; (e) `m|x-y| <= d(x,y)` for vertices.

*Proof.* (a) and (b): union bound. An edge with both ends farther than `lam` from the faces is an edge of the free graph, by the locality of edges. For the others (d) follows from (b). (e) is clear. For (c): from a point near a face go inwards by `3 lam` with Lemma 2 of Part 1, applied to the points of the strip in squares of
side `lam^(3/2)`; there `s = a lam^(1/2) < lam/10`, the squares are good outside probability `n^C exp(-c lam)`, the chains of Lemma 1 can only be fewer in a subset, and segments stay in the strip. This costs at most `C lam^3` edges of cost `C lam`. Then use a free route between points at distance `>= 3 lam` from the faces. Outside probability `n^C exp(-c lam)` every cluster of bad tiles that meets it has diameter `<= lam/10`, so it
stays within `lam` of the segment, and by convexity at distance `> lam` from the faces. RNG edges are Gabriel edges, so the restriction for Delaunay does no harm. QED

**Lemma 2.2 (the sources are accessible from outside).** Let `o = (0,a)` and let `x` be the nearest vertex. On `Good` no edge of the strip graph crosses the segment `ox`.

*Proof* (found by one of the readers). An edge `uv` that crosses `ox` has a point within `lam/20` of the face, so one of its ends too; thus it is a Gabriel edge. Let `B` be the open disc around `o` through `x`. It holds no vertex, so the line `uv` cuts it in a chord which is part of `uv`. The disc with diameter `uv` contains the disc over this chord, and this contains the cap of `B` on the side away from `o` with its open arc. The point `x` lies on this arc, since `ox`
crosses the chord. So the disc over `uv` is not empty; contradiction. (Almost surely `o` is not on a line through two vertices.) QED

For Delaunay without the restriction this is false: a witness disc with centre far outside the strip can separate `x` from the face.

All variables below are replaced by their minimum with `n^4`. What happens off `Good` changes expectations by at most `n^C exp(-c (log n)^2) <= 1/n`. We do not mention it again.

*[shape] for strips, [direction].* As there, with (c) for the connections near the faces and `d >= T` for lower bounds. [direction] is used with `R_0 >= lam^10/2`.

*[slab].* The event now reads: *using only points in the rectangle and only edges of length `<= (log s)^2` with both ends at distance `>= (log s)^2` from its boundary, there is a route from a vertex within `(log s)^C` of the left face centre to one within `(log s)^C` of the right face centre, of cost at most `s - c_1 R(s)`.* For Delaunay also a witness disc of radius `<= (log s)^2/2` is required. These edges are decided inside the rectangle.
Proof as there: cut off the two end pieces, at a cost `(log s)^C = o(R(s))`.

*[flat].* `E F(0) >= n - C lam^6`, by joining independent strips and (d). The upper tail of `F(0)` comes from that of `T_n`: by [direction] a shortest free route from `0` to `n e_1` stays in the strip except within `(log n)^C` of its ends, so `F(0) <= T_n + (log n)^C` outside an event of probability smaller than every power of `n`. The rest as there.

**A power lower bound without condition (S).** *[polylower] holds: `q(n) >= c n^(1/20)`.* Condition (S) is replaced by `mu > 1`.

*`mu > 1`.* In this paragraph lengths are not divided by `mu`. Let `l` be large and tile the plane by squares of side `l`. A square `Q` is bad if a disc of radius `sqrt(l)/4` with centre in `4Q` is empty, or if `3Q` contains a path of the graph whose ends have distance between `l/4` and `l`
and whose length exceeds this distance by at most `l^(-8)`. In the second case, if there is no long edge, the path has at least `sqrt(l)/4 - 1` further vertices, and all lie within `2 l^(-7/2)` of the segment between its ends, a region of area `<= 8 l^(-5/2)`. By the Mecke formula for the two ends the probability is `<= 81 l^4 P(Poisson(8 l^(-5/2)) >= 10) <= C l^(-21)`. An edge of length `>= sqrt(l)`
with an end in `3Q` gives such an empty disc. So `P(Q bad) -> 0` as `l -> infinity`, and far squares are independent.

Take a shortest route from `0` to `r e_1`. Outside a small event its length is `<= 2K r`, so with a fixed enlargement it meets at most `C r/l` squares, a connected set, with `C` independent of `l`. For each line `x_1 = 2lj`, `1 <= j <= r/(2l) - 1`, consider the edge with which the route first crosses it. If this edge has length `>= sqrt(l)`, assign to `j` the square in which it crosses the line; this square is bad, since every square met by such an edge is near an empty disc as above. Otherwise assign to `j` the square of the first vertex beyond the line, which is within `sqrt(l)` of it, and follow the route from this vertex until it is at distance `>= l/4` from it. Different `j` have different squares, and the pieces are
disjoint. If the square of the first vertex is not bad, the piece exceeds the distance of its ends by `l^(-8)`. If more than half of these squares are bad, a connected set of at most `C r/l` squares has at least `r/(8l)` bad ones; the probability is `<= C'^(r/l) P(bad)^(c r/l) -> 0` for large `l`. Otherwise replace all pieces by their chords: the result is still a curve from `0` to `r e_1`, so the
length of the route is at least `r + (r/(8l)) l^(-8)`. Hence `mu > 1`. QED

*The special configuration.* Fix `tau = min(1/100, (mu-1)/10)`; then `kappa := 1 - (1 + 5 tau)/mu > 0`. In the unit disc take a finite `eta`-net without three points on a line and all segments between its points; dilate by `r`. Remove from each segment what lies within a constant `R_eta` of its ends and of the crossings with other segments, so that the remaining
pieces have distance `>= 10` from each other; this is possible for large `r`. Let `F_r` consist of points with spacing `1/2` on these pieces and of the points of `Z^2` at distance `>= 3` from them, all inside `B(0,r-1)`. Let `S_z` be the event that `w` in `B(z,r)` has exactly one point within `tau` of each point of `z + F_r`, and no others. `p_r = P(S_z) > 0`, and under this condition the points are independent and uniform in their discs.
Neighbours on a piece are joined, since their lune is empty, and a route along a piece costs at most `1 - kappa` times its length plus a constant.

*Connections.* Let `w^z` be `w` outside `B(z,r)` and an independent sample of `S_z` inside. **Part 1 holds for `w^z`, with constants depending on `tau` only.** Its proof uses three properties. (1) The density of finding points at `k` given different places is at most `C^k`: inside, the discs are disjoint and each point has density `<= 1/(pi tau^2)`. (2) Far regions are independent. (3) A square of side `s` is empty with probability `<= C exp(-c s^2)`. So connections at
the ends of the pieces, at the crossings, and from points of `B(z, (1+8 delta) r)` to the net cost at most `K(distance) + delta' r` each, outside an event of probability `<= C r^C exp(-c delta' r)`. Here `delta'` depends on `delta` and `eta`, since the number of crossings depends on `eta`. Taking `eta` small, then `delta'` small, then `r` large,

    T^z(x,y) <= (1-kappa)|x-y| + C delta r   for all x, y in B(z, (1+8 delta) r)            (2.1)

outside such an event, also when only routes in `B(z, 3r)` are allowed.

*The ring.* Costs in the changed field have no fixed upper bound, and new points can destroy edges outside the ball. Both are handled by an event `O_z` that **depends only on `w` in `B(z,4r)` outside `B(z,r)`**:

* (i) every disc of radius `delta r/100` inside the ring `r < |x-z| < 3r` holds a vertex;
* (ii) there is a closed route around `z` in the ring `(1+4 delta) r < |x-z| < (1+6 delta) r` with cost `<= C r`;
* (iii) given `w` outside the ball, the independent sample of `S_z` inside satisfies (2.1) with conditional probability `>= 1 - delta`.

`P(O_z) -> 1` as `r -> infinity`: (i) is clear, (ii) follows from the local version at scale `a = c delta r`, with `c` so small that its routes stay in the ring, and (iii) from (2.1) by Markov's inequality. On `O_z`:

* *An edge with both ends outside `B(z,(1+2 delta) r)` is not affected by the points inside `B(z,r)`.* Otherwise its template (or witness disc) meets `B(z,r)`. It is convex and contains the disc with diameter `xy` (a witness disc is a disc anyway), so it crosses the ring between `r` and `(1+2 delta) r`, and by the argument of Remark (F) in Part 1, with the template in place of the lune, it contains a disc of radius `delta r/100` in this ring, and it is not empty. (For a template that is not convex this can fail: a long edge may depend on points in `B(z,r)` through a small part of its template far from the rest.) In particular the closed route in (ii) is there for every content of `B(z,r)`.
* *Every change inside costs at most `C r`.* Let `0` and `n e_1` have distance `>= 4r` from `z`. If a shortest route does not enter the region inside the closed route, it is still there after the change. If it does, let `x, y` be its first and last common vertex with the closed route; they exist since the graph is planar. Replace the part between them by an arc of the closed route. So `T_n^z - T_n <= C r`, and `<= 0` in the first case.

*The covariance.* Let `f_z = 1_{O_z} (1_{S_z} - p_r)`. As `O_z` and `S_z` are independent, `E f_z = 0` and

    E (T_n f_z) = p_r E[ 1_{O_z} (T_n^z - T_n) ].                                            (2.2)

Let `Reg_z` be the event that the local version holds at scale `r` around `z` and that `| T(x,y) - |x-y| | <= delta r` for all `x, y in B(z,3r)`; `P(Reg_z) -> 1` by [shape]. Let a shortest route enter the closed route around `z`, with `x, y` as above. On `O_z` with `Reg_z`, averaging over the sample inside, the change is at most `C delta r - kappa |x-y|`. If moreover the route comes within `r/4` of `z`, its part between `x` and `y` costs at least `m r`,
so `|x-y| >= m r - delta r >= m r/2`. On `O_z` without `Reg_z` the change is at most `C r`. Outside `O_z` nothing is counted.

*The sum.* Take centres `z` in a grid of spacing `r/10`, at distance `>= 4r` from the ends, within `2 n^(9/10)` of the axis. As in the source, outside events of small probability:

* the route stays within `n^(9/10)` of the axis ([tube] and [ratio]); its length is `<= C n`, so it visits at most `C n/r` centres, and it comes within `r/4` of at least `c n/r` of them;
* at most `eps n/r` of the visited centres fail `O_z` or `Reg_z`. These are local events of small probability, and the visited cells form a connected set; count connected sets.

So the sum of the changes is `<= -c kappa m n + C delta n + C eps n <= -c' n`, choosing `delta`, then `eps` small, then `r` large. On the exceptional events the sum is at most `C r` times the number of visited centres, so `<= C(n + T_n)`; since `E T_n^2 <= C n^2`, this contributes `o(n) + eps' n`. By (2.2) `E(T_n sum_z f_z) <= -c'' p_r n`. The `f_z` are local with mean zero, so `sum_z f_z` has variance `<= C_r n^(19/10)`, and Cauchy-Schwarz gives
`sd T_n >= c_r n^(1/20)`. This is [polylower], and [many] follows as there: *for large `h` at least `c log h` dyadic intervals in `[h^100, h^4000]` contain a record.*

## 3. Contacts ([growth], Section 2)

Fix `a < b` in `[-n^2, n^2]`. `A(x) = d((0,a),x)`, `B(x) = d((0,b),x)`, `D = min(A, B+c)`, `U = min(F(a), F(b)+c)`. For almost every `c` almost surely every vertex has a strict type. Types are given to vertices. On a shortest prefix all vertices have the type of its end.

**`h_0 := lam^8`, and always `h >= h_0`.** For `p in Z^2 ∩ S_n` let `E_p(h,c)`: `Good` holds, `D(p*) + V(p*) <= U + h`, and there are vertices of both types at distance `<= h` from `p`. `J(h) = ∫ E sum_p 1_{E_p(h,c)} dc`. By Lemma 2.1(c) and `h >= lam^8`, distances `<= Ch` cost `<= C'h`. So [band] and the crude bound `J(h) <= C h (n+h)^C` hold as there, with absolute constants.

**Lemma 3.1 (increments).** If `b - a >= lam^10`, then `E[(F(a)-F(b))^2 - (F(a+1)-F(b))^2] <= C lam^7 J(h_0) + 1/n`.

*Proof.* Let `U~` be the analogue of `U` for the sources `a+1, b`, and `c_0 = K(b-a) + 2 lam^6`. If `c > c_0`, then on `Good` going from `a` or `a+1` to `b` and on is cheaper than starting at `b`, so `U = F(a)` and `U~ = F(a+1)`; if `c < -c_0`, both are `F(b) + c`. In these cases `E U~ = E U` by stationarity. So let `|c| <= c_0`. We also exclude the event that a shortest route from `(0,a)` to the right side comes within `10 lam` of `(0,b)`, or
one from `(0,b)` within `10 lam` of `(0,a)`. There the route would be at distance `>= lam^10 - 10 lam` from its source, almost straight above or below it, against [direction] with `R_0 = lam^10/2`. The probability is smaller than every power of `n`. Partition the points of `w` by unit squares. For a square `q` let `K(q)` be the set of points of the strip at distance `<= lam` from `q`.

*Exploration.* First reveal all squares within `2 lam` of the two sources; label them `A` near `(0,a)` and `B` near `(0,b)`. At a later stage let `K` be the union of the `K(q)` of the squares not yet revealed. A vertex outside `K` has all squares within `lam` revealed, so all its edges are known, and so are their other ends. Hence the smallest value of `D` on vertices in `K`
that are reached by a path with all earlier vertices outside `K`, is known; it is the minimum of `D` over `K`. Let `y` be the vertex where it is attained. Reveal a square `q` with `y in K(q)` and give it the type of `y` as label. Go on up to arrival time `n^4`. Then reveal the rest with label `B`. There are finitely many steps, because `D(y)` does not decrease and each bounded set has finitely many squares.

*Copy.* Before a square is revealed, its label is known. Send its points to the square shifted by `e_2` if the label is `A`, and to itself if `B`, if this place is free; otherwise throw them away. Fill free places with new independent points. As there, the new field is a Poisson process.

*Compare.* Take a shortest route for `U` in the old field with vertices `x_1, x_2, ...`, say of type `A`. Call `x_i` *copied* if all squares within `3 lam` have label `A`. Then the points within `2 lam` of `x_i` are copied with shift `e_2`: a place could be taken only by a square with label `B` one step above. So all edges at `x_i` are copied, with their costs, because the strip is
invariant under the shift. If `x_i` is not copied, there is a square of label `B` within `3 lam`. It is not one of the first squares near `(0,b)`, because these are far from the route by the exclusion above. So it got its label from a vertex of type `B`, which is within `5 lam` of `x_i`. Then the label `p` of the unit square of `x_i` satisfies `E_p(h_0, c)`.

Go along the route. At the first vertex that is not copied, with label `p`, jump to the last vertex of the route within `10 lam` of `p`, and go on. The ends of a jump need not be vertices of the new field: costs between points of the plane are defined through the nearest vertices, and the end next to a copied vertex is a vertex of the new field, since edges at copied vertices are copied. In the new field, which is `Good` with the same probability, a jump costs at most `C lam^6`. Each label is used once. If the last vertex of the route is not copied, the last jump ends at a vertex at distance `<= lam` from the right face, at the same cost. A route of type `B` is treated in the same way
without shift. So `E U~ - E U <= C lam^7 E sum_p 1_{E_p(h_0,c)}` up to the error from `Good`. Integrate over `|c| <= n^5` as there. QED

**Lemma 3.2 ([top]).** On `Good`, for contacts `p, q` at `h, c`: `|p-q| <= C(h + |D(p*) - D(q*)|)`.

*Proof.* As there. Prefixes and tails are polygonal paths in a planar graph; two of them meet only if they have a common vertex, and at common vertices the inequalities for `D` give the distance to the contact. Edges have length `<= lam <= h`. Each source `(0,a)*` is joined to the outside of the strip by the segment to `(0,a)`, which no edge crosses (Lemma 2.2). A tail ends at a vertex `t` at distance `<= lam` from the right face; join it to the face by a horizontal segment. If a prefix crosses this segment, it has a vertex `v` within `2 lam` of `t`, and `D(v) >= D(t) - C lam^6`; so up to an error `<= h` the estimate for a common vertex
holds. The connection of three disjoint connected sets with two discs and an outer point is the same `K_{3,3}`. QED

## 4. The change near a contact ([growth], Sections 5 to 7)

All inequalities there are used with errors `O(h)`; `h >= lam^8` covers every error of Lemma 2.1. `s` is a record in `[h^100, h^4000]`, `k = ceil(A_* log h)`, `l = ks`, `H = kR(s)`, `w = k w(s)`, and `h = o(H)` by [many]. If `h^6000 >= n`, all contacts are boundary contacts, and only that part of the count is needed.

*[gate].* The points are changed only in the rectangle. Both fields are assumed `Good`. The set called `B` there is now the closed `2 lam`-neighbourhood of the rectangle; all edges with an end outside it are the same in both fields. Straight connections are replaced by routes of the graph with cost `<= C(distance) + lam^6`, which stay within `C(distance + lam^6)` of their ends.
Statements about all points of the segments [offset] are now about all vertices within `lam` of them. In the parity argument the arrival path from the second source and the prefix with its connector and tail have no common vertex, so they do not cross. The ends of the prefix and of the tail are joined to the faces as in Lemma 3.2. The crossings of the tail with the transverse segment are counted as there. The estimates [aff], [save], [upperfirst], [deviation], [across], [last] keep their form, with constants depending on `K, m`.

*[fresh].* In the rectangle place `k` rectangles from [slab] in a row. Neighbouring crossings end within `(log s)^C` of each other and are joined at a cost `(log s)^C`, if the field near the joint is regular on this scale. This fails with probability `<= exp(-c (log s)^2)` per joint for the fresh field together with the old one on average. As `(log s)^2 >= 10^4 (log h)^2` and `k = O(log h)`,
this is much smaller than `p_1^k`. By Markov's inequality the conditional probability of a failure given the old field is `<= p_1^k/8` outside an old event of probability `<= exp(-c (log h)^2)`; it is decided near the rectangle. The bound for [goodlower]: as there, with (0.1) for the passage to the net and with the local version at scale `l`, which fails with probability `<= l^C e^(-cl)`.
Further let `Good_2` be the event that for each of the at most `n^C` choices of `p`, record, direction and sign the conditional probability that the changed field is not `Good` is `<= p_1^k/8`. By Markov `P(Good_2^c) <= n^C p_1^(-k) exp(-c (log n)^2)`, with `k <= C log n`, so this is smaller than every power of `n`. The definition of `E_p(h,c)` contains `Good` only. The contacts that occur while `Good_2` fails are paid separately: their number and the range of `c` are at most `n^C`, so they add at most 1 to `J(h)`.

*[usable].* `Z_j` is defined with the local version at scale `c r_j` around the points of the annulus, `c` small, so that the discs that decide it stay in a slightly larger annulus and do not contain `p`, and `Z_j = infinity` if this fails somewhere. The failure has probability `<= r_j^C e^(-c r_j) <= e^(-ch)`. In `E exp(theta k N_j)` it adds at most `exp(C (log h)^2 - ch)`. The rest as there: the exceptional event is decided in `B(p, h^5000)` and has probability `<= exp(-c (log h)^2)`.

*[boundJ].* The recursion `J(h) <= h^C + exp(-c (log h)^2) J(h^6000)` for `h >= h_0`, as there.

* *Boundary contacts, good contacts:* as there, with Lemma 3.2. On `Good_2` the changed field is `Good` with sufficient conditional probability.
* *Erasing a ball:* replace the points in `B(p, R_0)`, `R_0 = h^5000`. Old and new field are `Good`. Point and line costs change by `<= C R_0`: go around between the first and last visit, on routes at distance `>= 2 lam` from the ball. The witnesses: stop the two old prefixes at the last vertex with arrival time `<= D(p*) - C R_0`. Steps cost `<= C lam`. No route that has met the ball arrives so early, in either field, so arrival times and types at these two vertices do not
  change. They are within `C R_0` of `p`.
* The event that the new field is not `Good` adds `n^C exp(-c (log n)^2) <= 1`.

Iterating, `J(h) <= C h^C` for all `h >= h_0`, with constants that do not depend on `n, a, b`.

## 5. End of the proof

By Lemma 3.1 with `J(h_0) <= (log n)^C`: `E(F(a)-F(b))^2 <= (1 + |a-b|)(log n)^(C_9)` for all `a, b`. Indeed move `a` towards `b` by unit steps until the distance is below `lam^10`; there Lemma 2.1(c) bounds the square by `C lam^20`.

Suppose `q(n)/(n^(1/3) (log n)^(C_9))` is unbounded. It attains new maxima at a diverging sequence of `n`, and these `n` are records. Put `Q = q(n)`, `W = (nQ)^(1/2)`. As in [growth], Section 8, with [flat] and costs restricted to two tubes (the edges in a tube are decided in its `lam`-neighbourhood),

    2 Var F(0)/Q^2 <= C (1 + 4HW)(log n)^(C_9)/Q^2 + o_H(1) + o_n(1),
    W (log n)^(C_9)/Q^2 = (q(n)/n^(1/3))^(-3/2) (log n)^(C_9) <= (log n)^(-C_9/2) * o(1).

So `Var F(0) = o(Q^2)`. But `E F(0) >= n - C lam^6`, `lam^6 = o(Q)`, and by [slab] `F(0) <= n - c_1 Q/2` with probability `>= p_1/2`. Contradiction. Hence `q(n) <= C n^(1/3) (log n)^(C_9)`, which is the first part of Theorem 2.

**Wandering.** With `‖T(u,v) - |u-v|‖ <= C |u-v|^(1/3) (log r)^C` for `1 <= |u-v| <= Cr`, repeat the confinement argument of `slow-walking-road-nets-fluctuate-by-cube-root` (Item 2 of its proof), in the psi_1 norm. The last step of its chain uses (0.1), with an error `C log r` in norm. With `h = r^(2/3) (log r)^(C')` all exponents are `>= c (log r)^2`, so the probability of failure is `<= C/r`. QED

## What is not covered

* The logarithm. To remove it, contacts would have to be counted with the local scale at the contact instead of the largest one.
* Templates that are not convex: the ring in Section 2 needs convexity.
* Networks whose roads cross without a junction, such as the random geometric graph: the count of contacts is planar.
