---
rg: 2
id: proximity-network-routes-are-at-most-linear-proof
kind: route
title: "Long chains of shorter and shorter steps are unlikely, and a forest made of roads leads out of every bad region at a cost proportional to its area"
target: proximity-network-routes-are-at-most-linear
requires: []
---

`w` is a Poisson process of rate 1 in the plane; almost surely all distances between its points are different.
`lune(x,y)` is the open set of `z` with `|z-x|, |z-y| < |x-y|`. RNG joins `x, y in w` if the lune holds no point of `w`.
Every proximity graph with a template between disc and lune, and the Delaunay triangulation, contains RNG. So upper
bounds for route lengths in RNG hold in all of them. For `y` in the plane, `y*` is the nearest point of `w`, and
`D(y,z)` is the route length between `y*` and `z*`.

**Theorem 1.** There are `K, C, c` with `P(D(y,z) > K(|y-z| + t)) <= C exp(-ct)` for all `y, z` in the plane and `t >= 1`.

## Lemma 1 (chains with decreasing steps)

A sequence of pairs `e_0, e_1, ...` of points of `w` is *descending* if each pair shares a point with the one before and is
shorter. If `u, v in w` are not joined in RNG, a point `p` of `w` in the lune gives the shorter pairs `up` and `pv`.

**Claim.** Let `Q` be a square of side `L >= L_0`, `kQ` the square with the same centre and side `kL`, and `s = a L^(1/3)` with `a` small and
absolute. The probability that `w` in `9Q` has a descending sequence that starts with a pair in `4Q` of length `<= 3s` and reaches
distance `L/4` from it is at most `C exp(-c L^(2/3))`.

*Proof.* Stop at the first pair that reaches this distance. Let `i_0 = 0`, and let `i_{j+1}` be the largest `i` for which `e_i` shares a point with `e_{i_j}`. The chosen pairs still
descend, and two consecutive ones share exactly one point. The other point of `e_{i_{j+1}}` lies in no earlier chosen
pair `e_{i_l}`, because `i_{l+1}` was the largest index for it. So the points of the chosen chain are all different. Steps are
`<= 3s`, so the chain has at least `k = floor(L/(12s)) - 2` further points; keep the first `k`. By the Mecke formula the
expected number of such chains is at most

    16 L^2 * 9 pi s^2 * 2^k * (integral over 3s > r_1 > ... > r_k > 0 of prod 2 pi r_i dr_i) = 144 pi L^2 s^2 (18 pi s^2)^k / k!

where `2^k` counts which end is kept. If `k >= 18 pi e^2 s^2` this is `<= C L^2 s^2 e^(-k)`. For small `a` the condition holds, and `k >= c L^(2/3)`. QED

## Lemma 2 (good squares)

`Q` is *good* if (a) every square of the grid of side `s` whose interior meets `9Q` holds a point of `w`, (b) there is no
sequence as in Lemma 1. (Take `L` a multiple of `s`, so that the grid fits.) Then `P(Q not good) <= C exp(-c L^(2/3))`, goodness is decided by `w` in `9Q`, and if `Q` is good, any two
points of `w` in `3Q` are joined by a route of RNG in `4Q`, of length at most `C s #w(4Q)`.

*Proof.* Grid squares that share a side hold points at distance `<= sqrt(5) s < 3s`. So the two points are linked by steps
`<= 3s` near the segment between them. Replace a step that is not an edge by two shorter ones, and repeat. Each branch is a descending
sequence, so it stays within `L/4` of its first step; all lunes lie in `9Q`; the process ends since there are finitely many pairs.
A route without repeated points has at most `#w(4Q)` edges, each `<= 3s`. QED

**Remark (F).** Let `|xy| = d > 3s`, and let `p` be in the closure of `lune(x,y)`. The lune contains the open disc of radius `d/2` around the midpoint `n` of
`xy`, it is convex, and `|p-n| < d`. So the disc of radius `1.45 s` around the point at distance at most `2.9 s` from `p` on the way to `n` lies in the
lune, and it contains a whole square of the `s`-grid. If the disc of radius `6s` around `p` lies in the union of good squares, the lune therefore holds
a point of `w` at distance `< 6s` from `p`.

## The region

Tile the plane by squares of side `L`. Fix `y, z`. Let `S` be the squares that meet the segment `yz`; `#S <= C(1+|y-z|)`. Distance between
squares is counted in steps to one of the 8 neighbours. Let `V` be the smallest set that contains `S` and every bad square at distance
`<= 5` from `V`. So all squares at distance 1 to 5 from `V` are good. Let `W` be the squares at distance `<= 3` from `V`; it is connected (with corners). Let `W^` be `W` with its holes
filled, and `R` the union of `W^` with its two outer layers, those squares of the unbounded component of the complement of `W` that have distance 4 or 5 from `V`.
Let `X = w ∩ R`, and `O` the points of `X` in the outer layers.

*Size.* Let `v = #V`. `V` is connected with steps `<= 5`, contains `S`, and all its other squares are bad. There are at most `C^v` such sets. Bad squares at
distance `>= 10` are independent, and `P(bad)` is as small as we like for large `L`. So `P(v > C #S + t) <= C e^(-ct)`. We fix this `L`. In the same way the number of points of `w` at distance `<= 6` squares from
`V` is at most `C(#S + t)` outside an event of probability `C e^(-ct)`.

The nearest point `y*` lies in `W`: the open disc around `y` through `y*` is empty, so all squares inside it are bad and belong to `V`. The same holds for `z*`.

## Lemma 3 (a forest made of roads)

Let `P` be the set of pairs in `X` whose lune lies in `R`. For `x in X` and `d > 0` let `A_d(x)` be the component of `x` in the graph of all pairs of `P` shorter than `d`. Call `ab in P`
with `d = |ab|` *useful* if, after exchanging `a, b` if necessary, `A_d(b)` contains neither `a` nor a point of `O`.

1. If `A` is a non-empty subset of `X` without points of `O`, the shortest pair `ab` with `b in A`, `a in X \ A` belongs to `P`.
2. If `ab` is useful as above, all points of `X \ A_d(b)` have distance `>= d` from all points of `A_d(b)`. Useful pairs are edges of RNG.
3. If `e, f` are useful and `|f| < |e|`, their midpoints have distance `>= ((sqrt 3 - 1)/2)|e|`.
4. Every point of `X` is joined to `O` by a path of useful pairs.

*Proof.* (1) A point of `X` in the lune would give a shorter pair of the same kind, whether it is in `A` or not. So the lune holds no point of `X`. The point `b` lies in `W^`. If `|ab| <= 3s`, the lune
lies in `R`, because the outer layers are wide. If `|ab| > 3s` and the lune is not inside `R`, then this convex set with `b` in its closure crosses the outer layers. It has a point `p` whose `6s`-disc lies in these
layers. They are good, so by (F) the lune holds a point of `X`; contradiction.

(2) `A_d(b)` has no point of `O` and does not contain `a`. By (1) the shortest pair that leaves it is in `P`, and by the definition of the component it is not shorter than `d`. A point
of `X` in the lune of `ab` would be at distance `< d` from `a` and from `b`; it can be neither in `A_d(b)` nor outside. Since the lune lies in `R`, it holds no point of `w`.

(3) `f = cd'` is a pair of `P` shorter than `|e|`, so both ends are in `A_d(b)` or both outside. If outside, let `q = b`; if inside, let `q = a`. By (2) `|q-c|, |q-d'| >= |e|`. The midpoint
`m_f` satisfies `|q-m_f|^2 >= |e|^2 - |f|^2/4 >= (3/4)|e|^2`, and the midpoint of `e` has distance `|e|/2` from `q`.

(4) Let `A` be the set of points reached from `x` by useful pairs, and suppose it has no point of `O`. Let `ab`, `b in A`, be the shortest pair that leaves `A`, `d = |ab|`. It is in `P` by (1).
All pairs of `P` that leave `A` have length `>= d`, so `A_d(b)` is contained in `A`. Hence `ab` is useful and `a in A`; contradiction. (`O` is not empty.) QED

**Why not RNG itself.** For RNG, (3) is false: the points `(0, ih)` and `(1, ih)` give many parallel edges of length 1.

## Proof of Theorem 1

*Leaving the region.* Take a simple path of useful pairs from `y*` to its first point in `O`. Let `U` be a hole of `W`, a bounded component of the complement. The squares of `U` that
touch `W` have distance 4 from `V`; they are good, and they form a connected set (boundaries of a connected set of squares towards one
component of the complement are connected; Kesten, Timar). If the path visits `U`, its first and last points in `U` lie in these boundary squares. Otherwise
an edge would lead from `W` to a point beyond them, its lune would cross a good layer of width `L`, and by (F) it would not be empty. Replace the part of the path between
these two points by a route through the boundary squares, with Lemma 2. Do this for each hole. All remaining useful pairs have both ends in `W`, in such boundary squares, or in the outer layers, that is, at most 5 squares from `V`.

*Their total length.* Let `e = ab` be one of the remaining pairs. If `|e| <= 20L`, the disc of radius `|e|/6` around its midpoint lies within a bounded number of squares of `V`. Now let
`|e| > 20L`. We show that all squares which meet this disc belong to `V`.

* *Both ends are at most 4 squares from `V`.* The path stops at its first point in `O`, and a pair from `W` to a square at distance 5 would cross the good squares at distance 4, against (F).
* *An end `b` lies in `V` or next to a square of `V`.* If its square is not in `V`, it is good. By (F) with `p = b`, the disc of radius `6s` around `b` is not covered by good squares; so a neighbour of the
  square of `b` is bad. It has distance `<= 5` from `V`, hence it belongs to `V`.
* *Squares inside the lune are empty, hence bad.* The lune has an opening of 60 degrees on each side of `e` at `b`. So the point of `e` at distance `2L` from `b` and all further points up to distance `2L` from `a` have their
  squares inside the lune. These squares form a chain with steps `<= 1`. It begins at most 3 squares from the square of `b`, so at most 4 from `V`; therefore the whole chain is in `V`. The squares that meet the disc of radius `|e|/6` lie in the lune too, since
  the disc has distance `>= |e|/3 > 2L` from its complement, and they are linked to the chain by such squares. So they are in `V`.

By Lemma 3(3) the discs are disjoint, so the sum of `|e|^2` is at most `C(L) v`. The pairs of a simple path are at most as many as the points of `w` at distance `<= 5` squares from `V`. By Cauchy-Schwarz the sum of the `|e|` is at most
`C(L) (v + number of these points)`. The routes put in for the holes cost at most `C s` times the number of points at distance `<= 6` from `V`.

*Joining.* The outer layer at distance 4 is connected and good, with at most `C v` squares. By Lemma 2 any two points of `O` are joined at a cost of at most `C s` times the number of points at distance `<= 6` from `V`. Together
`D(y,z) <= C(L)(v + number of points near V)`, and the bounds on the size give the theorem. QED

## Remark (other point processes)

The proof uses only three properties of `w`: the density of finding points at `k` given different places is at most `C^k` (Lemma 1); regions at a fixed distance are independent; a square of side `s` is empty with probability at most `C exp(-c s^2)`. So Theorem 1 holds, with other constants, for processes with these properties. The proof of `planar-road-nets-fluctuate-at-most-by-cube-root` uses this for a Poisson process changed inside a disc.
