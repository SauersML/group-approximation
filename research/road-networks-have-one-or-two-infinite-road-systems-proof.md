---
rg: 2
id: road-networks-have-one-or-two-infinite-road-systems-proof
kind: route
title: "Without circuits the roads are a forest; no point meets a tree twice, every disc meets every tree, and a Jordan curve leaves no room for a third tree"
target: road-networks-have-one-or-two-infinite-road-systems
requires: []
---

## 0. Conventions

Notation as on the claim page. `Ξ` is the union of the Poisson samples `Ξ(λ)`; each of its points has an arrival time. `B(x,r)` is the closed disc. `R(z,z')` is the route, the *open route* is the route without its two ends. `E_r` (Aldous: `E(∞,r)`) is the union over `ξ,ξ' ∈ Ξ` of `R(ξ,ξ')` minus the discs `B(ξ,r)`, `B(ξ',r)`. `F = ∪_(r>0) E_r` is the union of all open routes.

A *typical point* is a point `z` that is uniform in a fixed disc, independent of the network and of `Ξ`, and is *added* to `Ξ`, with a uniform arrival time in `[0,1]`. By translation invariance the law of what is seen from it does not depend on the disc. A scaling changes only the rate of the Poisson process in space and time, and the union over all times does not notice this; so the law is invariant under scaling. The law of the sample with `z`, together with the network, is absolutely continuous with respect to the law without `z`. By Aldous's Proposition 21 `E_r` is almost surely a function of the network alone, so adding `z` almost surely does not change `E_r`. By the Mecke formula, what holds almost surely for typical points holds almost surely for all points of `Ξ` at once.

We use from Aldous's paper:

* (a) `E len(E_r ∩ B) = |B| p(1)/r` for bounded `B`. So `E_r` has finite length in bounded sets.
* (b) `E D_1 < ∞`.
* (c) Compatibility: two routes that meet in two points agree between them. So two routes meet in a connected set, or not at all.
* (d) No point of `Ξ` lies on the open route of two others (his Proposition 13(b); a typical point is independent of the other routes, which have area zero).

**0.1.** *Almost surely no point lies in all `E_r`.* If `q ∈ E_r ∩ B(0,R)` with `r > 1`, then the pieces of its route within distance 1 of `q` have total length at least 2 and lie in `E_(r-1) ∩ B(0,R+1)`. So `P(E_r ∩ B(0,R) ≠ ∅) ≤ |B(0,R+1)| p(1) / (2(r-1)) -> 0`.

**0.2 (local finiteness).** *Almost surely `E_1` lies in a union `G ⊂ E_(1/2)` of arcs of routes of which only finitely many meet a given bounded set.* Cover the bounded set by finitely many discs `B(c,1/16)`. For each `c` there is `ρ ∈ (1/16,3/16)` such that the circle of radius `ρ` about `c` meets `E_(1/2)` in a finite set `P_c`, since `E_(1/2)` has finite length in bounded sets. Let `q ∈ E_1 ∩ B(c,1/16)` lie on `R(ξ,ξ')` at distance at least 1 from both ends. Follow the route from `q` in both directions until it first hits the circle, in `u` and `v`. The arc from `u` to `v` stays within `1/4` of `q`, so it lies in `E_(1/2)` and `u,v ∈ P_c`. By (c) the arc is determined by `u` and `v`. So finitely many arcs are enough.

**0.3 (rays).** *Let `ξ_n ∈ Ξ`, `|ξ_n| -> ∞`, and `z ∈ Ξ`. A subsequence of the routes `R(z,ξ_n)` converges to an infinite simple path from `z`: each finite initial part of it is an initial part of `R(z,ξ_n)` for infinitely many `n`. It leaves every bounded set, and after its last visit to `B(z,1)` it lies in `E_1`.* For almost every `s > 1` the circle of radius `s` about `z` meets `E_(1/2)` in a finite set. So for infinitely many `n` the routes have the same first exit point from `B(z,s)`, and by (c) the same part up to it. Take `s = s_1 < s_2 < ... -> ∞` and a diagonal sequence. Each return from distance 2 to distance 1 costs length 1 in `E_1 ∩ B(z,2)`, so there are finitely many returns; the same holds for all other radii. Such a path is called a *ray* from `z`. In particular `E_1` always has an unbounded component.

## 1. Circuits, and what they give

A *circuit about `B(0,R)`* is a compact connected set that is disjoint from `B(0,R)` and separates it from infinity.

Let `K_R` be the event that some `E_r`, `r > 0`, contains a circuit about `B(0,R)`, and `K'_R` the event that `E_1` contains one. Both decrease in `R`. By scaling `P(K_R)` does not depend on `R`, so all `K_R` agree with `K = ∩ K_R` up to null sets. Also by scaling `P(K'_R) = P(E_(1/R) contains a circuit about B(0,1))`. This increases to `P(K_1)` as `R -> ∞`, and it decreases in `R`; so it is constant and equal to `P(K)`. Since `K'_R ⊂ K_R`, almost surely on `K` all events `K'_R` happen. The event `K` is invariant under translations, rotations and scalings.

**1.1.** *On `K` the set `E_1` has exactly one unbounded component.* One exists by 0.3. Let `A`, `A'` be unbounded connected subsets of `E_1`, and let `R` be so large that both meet `B(0,R)`. A circuit about `B(0,R)` in `E_1` meets `A` and `A'`, since these are connected and lie neither inside nor outside of it. So all three lie in one component.

**1.2.** *Let `Q` be the event that at every point `z ∈ Ξ` any two routes from `z` to other points of `Ξ` share an initial piece. Almost surely `Q ⊂ K`.*

Let `n ≥ 20`, let `v_1,...,v_n` be the corners of a regular `n`-gon on the unit circle, and let `V_i` be the first point of `Ξ` to arrive in `B(v_i,1/n)`. Then `|V_i - V_(i+1)| ≤ 9/n` (indices modulo `n`). By scaling

`P(len R(V_i,V_(i+1)) ≥ 1/4 for some i) ≤ n P(D_1 ≥ n/36) ≤ 36 E[D_1; D_1 ≥ n/36] -> 0`

by (b). Suppose that all these routes are shorter than `1/4` and that `Q` happens. Then `R(V_i,V_(i-1))` and `R(V_i,V_(i+1))` share a piece starting at `V_i`. Choose `b_i ≠ V_i` on it, so near to `V_i` that `b_i` comes before `b_(i+1)` on `R(V_i,V_(i+1))`. Let `R'_i` be the part of this route from `b_i` to `b_(i+1)`. The loop `L = R'_1 R'_2 ... R'_n` is a compact union of parts of open routes, so `L ⊂ E_r` for some `r > 0`. The piece `R'_i` stays in `B(V_i,1/4)`, a convex set that misses `B(0,1/2)`. So `L` can be deformed to the `n`-gon outside `B(0,1/2)`, it has winding number `±1` about each point of `B(0,1/2)`, and it is a circuit about `B(0,1/2)`. Hence `P(Q \ K_(1/2)) -> 0` as `n -> ∞`, so it is 0, and `K_(1/2) = K` up to a null set. QED

Aldous shows (Proposition 24, property (42)) that his "unique singly infinite geodesics property" is equivalent to `P(Q) = 1`. With 1.1 this proves part 2 of the theorem.

## 2. No circuits: the statement

Let `K^c` be the complement of `K`. All statements of sections 2 to 5 are meant almost surely on `K^c`. We show that there `F` consists of exactly two trees and `E_1` has exactly two unbounded components. Together with 1.1 this proves the theorem.

`K^c` is invariant, so the measure `P( · ∩ K^c)` is again invariant under translations and scalings; and expectations of nonnegative quantities only get smaller when they are restricted to `K^c`. These two facts are all we need. "The law" of a quantity means its law under this measure. We use again and again: *if a random variable with values in `[0,∞]` has a law invariant under scaling, then it takes values in `(0,∞)` with probability 0.*

By a *path in `F`* we mean a finite concatenation of arcs of open routes, or an infinite one of which each finite part is of this form. The *trees* `X_1, X_2, ...` are the classes of points of `F` that are joined by a path in `F`. An open route lies in one tree.

**2.1.** *`F` contains no simple closed curve that is a finite union of arcs of open routes. So any two points of a tree are joined by exactly one simple path in `F`.* Such a curve is compact, so it lies in some `E_r`, and it surrounds a rational disc. If this happened with positive probability on `K^c`, then by translation invariance some `K_R` would meet `K^c` in positive probability, but `K_R = K` up to a null set.

## 3. A point meets a tree at most once

Two routes from `z ∈ Ξ` are *equivalent* if they share an initial piece; otherwise they meet only in `z`, by (c). The classes are the *germs* at `z`. We say `z` *touches* the tree that contains the open routes of a germ.

**3.1.** *The number of germs at a typical point has mean at most `9π p(1)`.* Let `z` be a typical point, uniform in `B(0,ρ)`, and let `M` be the number of germs at `z` that contain a route to a point at distance more than `3ρ` from `z`. These routes give `M` disjoint pieces that cross from distance `ρ` to distance `2ρ` from `z`; they lie in `E_ρ ∩ B(0,3ρ)`. So `ρ E M ≤ 9πρ^2 p(1)/ρ`. As `ρ -> 0`, `M` increases in law to the number of germs. QED

**3.2.** *Different germs at a point of `Ξ` lie in different trees.* Let two germs at `z` lie in the same tree. By 2.1 there is exactly one simple closed curve `J` through `z` with `J \ {z} ⊂ F` that starts and ends along these germs. Let `m(z) ∈ (0,∞]` be the smallest diameter of such a curve over all pairs of germs at `z`, and `∞` if there is none. It is positive since there are finitely many germs. For a typical point the law of `m(z)` is invariant under scaling. So `m(z) = ∞`. QED

**3.3.** *Every germ at a point `z ∈ Ξ` contains routes to arbitrarily far points of `Ξ`, hence contains a ray.* Let `S` be the minimum over the germs at `z` of `sup |ξ - z|` over the routes `R(z,ξ)` in the germ. It is positive and its law is invariant under scaling. So `S = ∞`. Now apply 0.3. QED

## 4. There are exactly two trees

**4.1.** *The number `k` of trees is finite, and in every disc there are points of `Ξ` that touch each of them.* Let `N_R` be the number of trees touched by points of `Ξ ∩ B(0,R)`. For each tree counted by `N_1` there is by 3.3 a route in it from a point of `B(0,1)` to a point outside `B(0,4)`. It crosses from distance 2 to distance 3 of the origin inside `E_1`. The crossings of different trees are disjoint, so `N_1 ≤ len(E_1 ∩ B(0,3))` is finite. By scaling all `N_R` have the same law. They increase in `R` and are finite, so they are almost surely equal. Every tree is touched by some point of `Ξ`, so `N_R = k` for all `R`. By translation the same holds for all rational discs. QED

**4.2.** *In every disc there are points of `Ξ` with at least two germs. So `k ≥ 2`.* Let `Q_R` be the event that no point of `Ξ ∩ B(0,R)` has two germs. It decreases in `R` and has the same probability for all `R`, so all `Q_R` agree almost surely with `Q` from 1.2. But `Q ⊂ K`. So `P(Q_R ∩ K^c) = 0` for all `R`, and the same for all rational discs. Now use 3.2. QED

**4.3.** *`k ≤ 2`.* By 4.2 infinitely many points of `Ξ` have two germs, and by 3.2 each of them touches two different trees. There are finitely many trees, so two points `z ≠ z'` touch the same two trees `X_1` and `X_2`. Join `z` to `z'` by a simple path in `X_1` and by one in `X_2`. By (d) their interiors avoid `z` and `z'`, and they are disjoint, so together they form a simple closed curve `J`. Suppose there is a third tree `X_3`. It is connected and does not meet `J`, so it lies in one component of the complement of `J`. The other component `O` is open and contains a disc. By 4.1 a point of `Ξ` in `O` touches `X_3`. Then `X_3` has points in `O`, a contradiction. QED

So `F` is the disjoint union of two trees `X_1` and `X_2`, and each point of `Ξ` has at most two germs, at most one in each tree.

## 5. Each tree contains exactly one unbounded component of `E_1`

**5.1.** *Components of `E_1` do not mix the trees.* By 0.2, `E_1` lies in the closed sets `G ∩ X_1` and `G ∩ X_2`. These are disjoint, and each is a union of arcs that is locally finite; two of the arcs meet in a connected set or not at all, so `G ∩ X_i` is locally a finite graph without cycles. A connected subset `A` of `E_1` lies in one of them, and with two points it contains the simple path in `F` between them. If `A` is unbounded, then by local finiteness it contains an infinite simple path that leaves every bounded set.

Each tree is touched by some point, so by 3.3 and 0.3 it contains a ray, and the tail of the ray lies in `E_1`. So `X_i ∩ E_1` has at least one unbounded component.

**5.2.** *Any two rays in the same tree share a tail.* Call two rays equivalent if they share a tail. If `M` rays from points of `B(0,1)` are pairwise inequivalent, then for large `s` their parts beyond distance `s` are disjoint, so they give `M` disjoint crossings from distance `s` to `2s` inside `E_(s-1)`. So `M s ≤ len(E_(s-1) ∩ B(0,2s))`, whose mean is `4πs^2 p(1)/(s-1)`. By Fatou's lemma the number of classes of rays from `B(0,1)` has mean at most `4π p(1)`. In particular it is finite, and as in 4.1 the total number of classes is finite.

Suppose some tree contains inequivalent rays. For each pair of classes in the same tree there is exactly one two-sided infinite simple path in the tree whose two tails belong to these classes. There are finitely many such paths. Each leaves bounded sets at both ends, so it is a closed set of area zero. Let `d` be the smallest distance from the origin to one of them. Almost surely `d > 0`, because by stationarity the origin does not lie on a random set of area zero. So `d` takes values in `(0,∞)` with positive probability, but its law is invariant under scaling, a contradiction. QED

**5.3.** *`X_i ∩ E_1` has at most one unbounded component.* Let `A`, `A'` be two of them in the tree `X = X_i`. They contain infinite simple paths `α`, `α'` by 5.1. Let `β` be a ray in `X`. If both `α` and `α'` shared a tail with `β`, then `A` and `A'` would meet. So let `α` share no tail with `β`. Since `X` is a tree, there is a point `b` on `α` such that for each `q` on `α` beyond `b` the infinite simple path that starts in `q` and shares a tail with `β` first runs back along `α` to `b`.

Take `q_1, q_2, ...` on `α` beyond `b`, tending to infinity. Each `q_n` is in `E_1`, so it lies on an open route in `X`. This route leaves `q_n` in two different directions, and at least one of them is not the direction back to `b`. Let `z_n ∈ Ξ` be the end of the route on that side. By 3.3 there is a ray from `z_n` in `X`, and by 5.2 it shares a tail with `β`. The path from `z_n` to `q_n`, followed by the path from `q_n` to `b` and on to the tail of `β`, is simple. Since `X` is a tree it is this ray. So **the ray from `z_n` passes through `b`**, for all `n`.

Let `j_n` be the point where the path from `z_n` first meets `α`; it is `q_n` or a point beyond it. Pass to a subsequence such that `q_(n+1)` lies beyond `j_n`. Then the paths `π_n` from `z_n` to `j_n`, without the point `j_n`, are pairwise disjoint, and `|j_n| -> ∞`.

*Claim: `|z_n - b| -> ∞`.* Otherwise `|z_n - b| ≤ s` for some `s > 0` and infinitely many `n`. For large `n` among these, `π_n` crosses from distance `2s` to distance `3s` of `b`. The crossing lies on the ray from `z_n`, so on routes `R(z_n,ξ)` with `ξ` arbitrarily far away, and it has distance at least `s` from `z_n`. So it lies in `E_s`. This gives infinitely many disjoint pieces of length at least `s` in `E_s ∩ B(b,3s)`, against (a).

Now `b` lies on routes `R(z_n,ξ)` with `|z_n - b|` as large as we like and `ξ` as far as we like. So `b ∈ E_r` for all `r`, against 0.1. QED

By 5.1 and 5.3 the set `E_1` has exactly two unbounded components, one in each tree. This proves parts 1 and 3 of the theorem.

## 6. The network of two trees

**Credit.** The pair of trees used here is known. H. Le, L. Milenković, S. Solomon and T. Zhang, *Covering the Euclidean plane by a pair of trees* (https://arxiv.org/abs/2508.11507, 2025), join the centre of each square to the centres of its four quarters, which gives the tree of the diagonals; their second tree is the first one, rotated by 45 degrees and enlarged by `√2`. For finite sets of points they prove that one of the two trees always has stretch at most `√26`. That two trees can have bounded stretch was proved independently by A. Bikeev, A. Kupavskii and M. Turevskii (https://arxiv.org/abs/2508.16875). So 6.6 is theirs, with a better constant. We give a short proof for the infinite random version, because we also need where the paths run. What we add is that the two trees are disjoint, so that every rule of choice gives compatible routes (6.4), the bound on major roads for every rule (6.5), and the use for Aldous's questions.

**6.1 The random dyadic grid.** Let `V_n = X_n + 2^n Z`, `n ∈ Z`, be random with `X_n` uniform on `[0,2^n)` and `V_(n+1) ⊂ V_n` for all `n`, and let `(W_n)` be an independent copy. `V = ∪ V_n` is the set of the `x`-coordinates of vertical grid lines, `W` the same for horizontal lines. The *height* of `a ∈ V` is `h(a) = max{n : a ∈ V_n}`. Almost surely it is finite for all `a ∈ V`, since `P(V_n ∩ [-R,R] ≠ ∅) ≤ (2R+1)2^(1-n) -> 0`. The law is invariant under translations and under scaling by 2. A *square of level `n`* has side `2^n` and its corners in `V_n × W_n`.

A *vertex* `(a,b) ∈ V × W` is called **blue** if `h(a) = h(b)` and **red** if not. The blue vertices are the centres of the squares, the red ones are the midpoints of their sides.

* `T_1` is the union of all horizontal and vertical grid lines without the blue vertices.
* `T_2` is the union of all diagonals of all squares without the red vertices.

A diagonal through a vertex meets grid lines only in vertices, because the differences of coordinates in `V`, and in `W`, are exactly the dyadic rationals. So `T_1 ∩ T_2 = ∅`.

**6.2 The triangles.** Let `D'_n` be the triangulation in which every square of level `n` is cut by both diagonals. The triangles have a side of the square as hypotenuse and two half-diagonals as legs. Halve each of them by the height from its right angle, which is the centre `c` of the square, to the midpoint of the side. This gives a triangulation `D_(n-1)`. In it each square of level `n-1` is cut by one diagonal, and the triangles have legs of length `2^(n-1)` on grid lines and a half-diagonal as hypotenuse. Halving these again gives `D'_(n-1)`. So `... D'_n, D_(n-1), D'_(n-1), ...` is a sequence of triangulations, each a refinement of the one before, by isosceles right triangles.

*Colours.* Call edges on grid lines red and edges on diagonals blue. In each triangle the legs have one colour and the hypotenuse has the other.

(i) *The interior of an edge lies in the network of its colour.* A leg in `D_(n-1)` lies on a line whose coordinate has height at least `n-1`, and in its interior the other coordinate has heights below `n-1`; so it contains only red vertices. A hypotenuse in `D'_n` is a side of a square of level `n`: its line has height at least `n`, the other coordinate has heights at most `n-1` in the interior. On a half-diagonal of a square of level `n`, the interior vertices differ from the centre by `(±j2^i, ±j2^i)` with `i < n-1` and `j` odd, and the centre has both heights `n-1`; so both heights are `i` and the vertex is blue. The hypotenuses of `D_(n-1)` and the legs of `D'_n` are such half-diagonals.

(ii) *The right-angled corner of a triangle has the colour of its legs.* In `D'_n` it is the centre of a square, in `D_(n-1)` the midpoint of a side.

(iii) *The colours are exchanged by a rotation.* In `D'_n` the four triangles around a right-angled corner form a square with sides on grid lines, in `D_n` they form a square with sides on diagonals. So each of our triangulations is a lattice of squares cut by both diagonals. The next coarser one is given by one of the two chessboard classes of the corners of these squares: the corners of this class become the new right-angled corners. In our random grid these choices are independent and uniform. So the law of the sequence of triangulations is invariant under rotation by 45 degrees with scaling by `√2`, and this map exchanges the colours, hence `T_1` and `T_2`.

For a triangle `Δ` and `i = 1, 2` let `∂_i Δ` be the union of its edges in colour `i` (red for `i = 1`, blue for `i = 2`), without vertices of the other colour. By (i) and (ii) it is a connected subset of `T_i`. If `Δ' ⊂ Δ` is one of the halves, then `∂_i Δ'` and `∂_i Δ` have a segment in common: the hypotenuse of `Δ'` is a leg of `Δ`, and one leg of `Δ'` is half of the hypotenuse of `Δ`.

**6.3 Paths.** Let `z` be a point on no grid line and no diagonal; almost every point is of this kind. It lies in the interior of exactly one triangle `Δ_j(z)` of each triangulation, `j ∈ Z`, which we number so that `Δ_(j+1)(z)` is a half of `Δ_j(z)`. If `Δ_0` has legs of length `h`, then `∂_i Δ_j` has length at most `2h·2^(-j/2)`. So by going from `∂_i Δ_0` through `∂_i Δ_1, ∂_i Δ_2, ...` we reach `z` from any point of `∂_i Δ_0` inside `Δ_0` on a path in `T_i` of length at most

`(6.1)  2h (1 + 2^(-1/2) + 2^(-1) + ...) ≤ 7h`.

*Both networks are connected.* Two points `z,z'` as above almost surely lie in a common triangle of some triangulation, because the probability that an edge of `D_n` separates them tends to 0 as `n -> ∞`. By (6.1) they are joined in `T_i ∪ {z,z'}`.

*Neither contains a simple closed curve, not even with the help of end points.* Let `J` be a simple closed curve in `T_i ∪ {z,z'}` with `z,z'` as above, and let `x` be another such point, inside `J`. The union of all `∂_(3-i) Δ_j(x)`, `j ∈ Z`, is a connected subset of `T_(3-i)`. It has points arbitrarily near to `x`, so inside `J`, and points arbitrarily far away. So it meets `J`. But `T_(3-i)` contains neither points of `T_i` nor `z` or `z'`.

Hence for almost all `z,z'` there is exactly one simple path `R^i(z,z')` from `z` to `z'` in `T_i ∪ {z,z'}`. It has finite length and consists of segments that accumulate only at `z` and `z'`.

**6.4 Compatibility, for every rule.** *Choose for each pair `{z,z'}` one of the two paths `R^1(z,z')`, `R^2(z,z')`, by any rule. The chosen routes are compatible.* Two routes in the same `T_i` lie in `T_i` together with their at most four ends. The argument in 6.3 against simple closed curves works in the same way for `T_i` with finitely many added points. So in this set any two points are joined by at most one simple path, and the two routes meet in a connected set or not at all. A route in `T_1` and a route in `T_2` can meet only in common end points, and routes of different pairs have at most one of these in common.

**6.5 The major roads, for every rule.** *`p(1) ≤ 2 + 2√2`.* Let `j_0` be such that `Δ_(j_0)(z) = Δ_(j_1)(z')` is a common triangle. The union of `z`, `z'`, the `∂_i Δ_j(z)` with `j ≥ j_0` and the `∂_i Δ_j(z')` with `j ≥ j_1` contains a path from `z` to `z'` in `T_i ∪ {z,z'}`, so it contains `R^i(z,z')`. Let `q` be a point of the route at distance at least 1 from `z` and `z'`. It lies on the boundary of a triangle that contains `z` or `z'`, so the hypotenuse of this triangle has length at least 1. Let `H` be the smallest length of a hypotenuse in our triangulations that is at least 1. All edges of coarser triangulations are contained in the edges of the finer ones, so **`E_1` lies in the edges of the triangulation with hypotenuse `H`**. The edges of `D'_n` have length `2/H + 2√2/H` per unit area with `H = 2^n`. Those of `D_n` have length `2/2^n + √2/2^n = (2√2+2)/H` with `H = √2·2^n`. Both are at most `2 + 2√2`. In the same way the mean length of `E_r` per unit area is at most `(2 + 2√2)/r` for each `r > 0`, so the bound for `p(1)` survives a scaling of the network.

**6.6 Bounded stretch.** *`min(len R^1(z,z'), len R^2(z,z')) ≤ 120 |z - z'|`.* Let `s = |z-z'|` and choose `n` with `h = 2^n ∈ (3√2 s, 6√2 s]`. In the triangle of `D_n` that contains `z`, some vertex `v` has barycentric coordinate at least `1/3` at `z`. Let `f` be the function on the plane that is linear on each triangle of `D_n`, equal to 1 in `v` and to 0 in all other vertices. The heights of the triangles are at least `h/√2`, so `f` has Lipschitz constant at most `√2/h`. So `f(z') ≥ 1/3 - √2 s/h > 0`, and `z'` lies in a triangle that also has `v` as a vertex. Let `i` be the colour of `v`. Both triangles have an edge of colour `i` at `v`: by (ii) if `v` is the right-angled corner, and because both colours occur at the other two corners. So `v` belongs to `∂_i` of both triangles, and by (6.1) `len R^i(z,z') ≤ 14h ≤ 84√2 s < 120 s`.

**6.7 The network `N`.** For `θ ∈ [1,1.4]` let `R(z,z') = R^1(z,z')` if `len R^1(z,z') < θ len R^2(z,z')`, and `R^2(z,z')` if not. Finally rotate the plane by a uniform angle and scale it by `2^U`, `U` uniform on `[0,1]`, both independent of the grid. The law stays invariant under translations, and becomes invariant under rotations and, because it was invariant under scaling by 2, under all scalings. The finite-dimensional laws are consistent and measurable in the points. By 6.6 `D_1 ≤ 1.4·120 = 168`; `D_1 > 1` since no route is a segment; and `p(1) ≤ 2 + 2√2`. So `N` is a SIRSN. The law of `len R^1(z,z') / len R^2(z,z')` does not depend on `z,z'` by invariance. It has at most countably many atoms, so we may fix `θ` such that `len R^1 = θ len R^2` has probability 0.

**6.8 It has two infinite road systems.** Here `F ⊂ T_1 ∪ T_2`. A compact connected subset of some `E_r` is covered by finitely many arcs of routes (as in 0.2, with other constants). The arcs in `T_1` and those in `T_2` form two disjoint closed sets, so the subset lies in one `T_i`, in a finite union of arcs without a simple closed curve. Such a set does not separate the plane. So there are no circuits, `P(K) = 0`, and by sections 2 to 5 the set `E_1` has exactly two unbounded components, one in `T_1` and one in `T_2`.

*Direct check, without sections 2 to 5.* We look at the network before the final rotation and scaling; the argument is the same for every radius in place of 1. By 6.1 a grid line of height `m` is cut by blue vertices into open *streets* of length `2^(m+1)`. The other coordinate has height above `m` exactly once on each street, at its midpoint. So each street is centred on a unique higher street, at a right angle, and all other streets that it crosses are lower and centred on it. Let `v,v'` be two vertices on the same street. If `z -> v` and `z' -> v'`, then by (6.1), applied to small triangles with the vertex `v` or `v'`, `len R^1(z,z') -> |v - v'|`. But `R^2(z,z')` consists of diagonal pieces, so its length is at least `√2|v-v'| - o(1)`. Since `θ ≥ 1` the network uses `T_1`, and the route contains the segment from `v` to `v'` up to an arbitrarily small part. Now drop from each street of length more than 2 the points at distance at most 1 from its ends. The rest is in `E_1`. The midpoint of such a street of height `m ≥ 1` lies on the higher street at distance at least `2^m > 1` from its ends, so it is not dropped there. So the shortened streets form a connected unbounded set in `E_1 ∩ T_1`. For `T_2` the same holds by 6.2 (iii), now with `len R^2 -> |v - v'|` and `len R^1 ≥ √2 |v - v'| - o(1)`, and the network uses `T_2` since `θ < √2`. Finally `E_1 ∩ T_1` and `E_1 ∩ T_2` are far apart in the following sense: by 6.5 they lie in the edges of one triangulation, edges of different colours meet only in vertices, and near a blue vertex `w` there are no points of `E_1 ∩ T_1`. For let `q` be at distance `δ < 1/4` from `w` on a street that ends in `w`. A vertex on the street between `q` and `w` has a crossing street of some height `i` with `2^i ≤ δ`, since its distance to `w` is a multiple of `2^i`. This street and everything attached to it stays within `2·2^i ≤ 2δ` of the vertex. So a route in `T_1` through `q` has an end within `4δ < 1` of `q`. The same holds with the colours exchanged. So the two sets lie in two disjoint closed sets: the red edges without the discs of radius `1/4` about blue vertices, and the blue edges without those about red vertices. No component of `E_1` meets both.

**6.9 In `N` exactly two geodesics to infinity start at every point of `Ξ`.** Let `Ξ'` be the set of the points of `Ξ` that have no route in `T_1`, and suppose `P(Ξ' ≠ ∅) > 0`. The event that `Ξ'` has no point in `B(0,R)` decreases in `R` and has the same probability for all `R`. So almost surely, if `Ξ' ≠ ∅`, then every rational disc contains points of `Ξ'`. Take two vertices `v,v'` on a red street and points `z,z' ∈ Ξ'` near `v` and `v'`. By 6.8 their route lies in `T_1` if they are near enough, a contradiction. So every point of `Ξ` has a germ in `T_1`, and in the same way one in `T_2`. By 3.3 each of the two germs contains a ray. It contains only one: two rays from `z` in the same germ have their first piece in common, and by 5.2 a tail, so they agree by 2.1. And there is no third germ, by 3.2 and 4.3. QED

*The same in Aldous's setting.* Aldous counts the geodesics from 0 that are limits of routes to points of one sample `Ξ(1)`. There are also exactly two. Let `a(λ)` be the probability that `Ξ(λ)` has a point outside `B(0,1)` whose route from 0 uses `T_1`. It increases in `λ`, to 1 by 3.3. By scaling it is the probability that `Ξ(1)` has such a point outside `B(0,√λ)`, and this decreases in `λ`. So `a(λ) = 1` for all `λ`: almost surely `Ξ(1)` has points arbitrarily far away whose routes from 0 use `T_1`, and 0.3 gives a ray in `T_1`. The same holds for `T_2`.

**6.10 Property (51) holds in `N`, property (50) does not.** (50) says that all routes from a small disc about 0 to far points leave the unit disc in the same point, up to small probability. It implies the unique singly infinite geodesics property (Aldous, section 7.2), so it does not hold in `N` by 6.9. (51) says: for each `δ > 0`, with probability tending to 1 as `η -> 0`, all routes from points of `B(0,η)` to points of `B(e,η)`, `e = (1,0)`, have the same part between the first exit from `B(0,δ)` and the last entrance into `B(e,δ)`. To see this, take triangles `Δ ∋ 0` and `Δ' ∋ e` from our triangulations, with diameters below `δ' < δ`, and `η` so small that the discs of radius `η` lie in their interiors. In `T_i` there is exactly one simple path that joins `∂_i Δ` to `∂_i Δ'` and meets them only in its ends. It does not enter `Δ` or `Δ'`, because it cannot cross their edges of the other colour. So all paths `R^i(z,z')` with `z ∈ B(0,η)`, `z' ∈ B(e,η)` agree outside of `Δ ∪ Δ'`, and by (6.1) their lengths differ from `len R^i(0,e)` by at most `28δ'`. By the choice of `θ`, almost surely `len R^1(0,e) ≠ θ len R^2(0,e)`. So for small `δ'` all these pairs use the same tree. QED
