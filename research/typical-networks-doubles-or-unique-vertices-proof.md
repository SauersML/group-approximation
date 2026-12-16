---
rg: 2
id: typical-networks-doubles-or-unique-vertices-proof
kind: route
title: Hang copies of a large finite graph on single edges, and mix every law with a little of a network that finite graphs cannot imitate and that has no local symmetries
target: typical-networks-doubles-or-unique-vertices
requires:
  - typical-infinite-networks-have-no-finite-models
  - symmetries-of-typical-random-networks
---

[T] is the proof of `typical-infinite-networks-have-no-finite-models`, and (R) is the remark there: if few vertices are concerned by a change, then the law changes little. MTP is the mass transport principle. The ergodic laws are a dense `G_delta` set in `S_i` and in `U_i` ([T], Theorem 3). So it is enough to find in each case a dense `G_delta` set of laws with the property. What holds almost surely at the root holds almost surely at all vertices. Graphs are simple, and all balls `B(v, m)` contain all edges between their vertices.

## Finite sides

Let `G` be an infinite connected graph with finite degrees. A *finite side* is a finite component `A` of `G` without one edge `e`. Then `e` is the only edge that leaves `A`, the rest of `G` is connected and infinite, and `e` determines `A`. A vertex is outside the core if and only if it is in a finite side.

(F1) *Two finite sides are disjoint, or one contains the other.* Let `A, B` belong to `e, f` with `e` different from `f`. Without `e` and `f` the graph has three components `P, Q, R`, where `e` joins `P` to `Q` and `f` joins `Q` to `R`. `A` is `P` or `Q ∪ R`, and `B` is `R` or `P ∪ Q`. In three of the four cases the claim is clear. In the fourth, `A = Q ∪ R` and `B = P ∪ Q`, the graph would be finite.

(F2) *If the core is empty, then the finite sides that contain a vertex `x` form an infinite increasing sequence `A_1, A_2, ...` with union `G`.* By (F1) they form a chain, and there are only finitely many below each one. Suppose that there is a largest one, `A`, with the edge `e` from `A` to `y`. As `y` is not in the core, it is in a finite side `B`. By (F1) and the choice of `A`, the sets `A` and `B` are disjoint. So `e` leaves `B` too, `e` is the edge of `B`, and `A ∪ B` is a component of `G`. So `G` is finite, a contradiction. So the sequence is infinite. If its union `V` is not `G`, then an edge `e` leaves `V`. It leaves all `A_k` from some `k` on, so it is the edge of all of them, and they are equal, a contradiction.

## Theorem 1

*Condition.* For `n < R` let `K(n, R)` be the condition on `(G, o)` that there is an edge `e` in `B(o, R)` such that the component of `o` without `e` contains `B(o, n)` and is contained in `B(o, R - 1)`. It depends only on `B(o, R)`: all edges at vertices of `B(o, R - 1)` are there. So for each `n` and `k` the laws with `P(K(n, R)) > 1 - 1/k` for some `R` form an open set. If a law is in all these sets, then almost surely for every vertex `x` and every `n` the ball `B(x, n)` is in a finite side. This is property 1.

*The open sets are dense in `S_i`.* By [T], proof of Theorem 3, (a), every law in `S_i` is a limit of `mu_H` with finite connected graphs `H` whose number `N` of vertices tends to infinity. Put a new vertex `t` on an edge `ab` of `H`. For each `j in Z` take a copy `H_j` of this graph and a vertex `s_j` that is joined to its vertex `t`, and join `s_j` to `s_(j+1)`. The degrees are at most `d`. Let the root be a uniform random vertex of the part with number 0. This law is the limit of the finite closed rings with `q` parts, so it is in `S_i`, and by (R) it is close to `mu_H`. The edge between `t` and `s_j` cuts off the copy `H_j`. If `x in H_j` and `dist(x, t) >= n`, then `B(x, n)` is in `H_j`, so `K(n, R)` holds for `R = N + 3`. This concerns all but at most `C(n) + 1` of the `N + 2` vertices, where `C(n)` is the maximal number of vertices in a ball of radius `n`.

*Property 2.* Let a path be infinite in both directions, and `x` a vertex on it. The edge of a finite side that contains `x` is on at most one of the two halves of the path that begin at `x`. So the other half is an infinite set in the finite side, a contradiction. In a graph with two or more ends there is a path that is infinite in both directions.

*Property 3.* Remove from `G` the edges of all finite sides. Each component that is left is contained in the smallest finite side of each of its vertices. So it is finite. Choose in each of them a spanning tree by random marks, and add the removed edges again. Each of these is a bridge of `G`. So the result `T` is a spanning tree of `G`. From each vertex starts an infinite path in `T`. By property 2 all infinite paths from `x` in `T` start with the same edge `e(x)`: two paths with different first edges would give a path that is infinite in both directions. Each edge `xy` of `T` is `e(x)` or `e(y)` and not both. For without it `T` has two components, one of them infinite, and not both, by property 2; if `y` is in the infinite one, then `e(x) = xy`, and an infinite path from `y` stays in its component. So by MTP (send 1/2 from `x` to both ends of `e(x)`) half the expected degree of `T` is 1. And `T` has one end.

*Property 4* is Theorem 2 of `symmetries-of-typical-random-networks`.

## Theorem 2

Let the core be almost surely empty. For a number `M` consider the finite sides with at most `M` vertices. By (F1) the maximal ones are disjoint. Remove all edges that are not inside one of them. Then all components have at most `M` vertices. By (F2) the root and all its neighbours are in one finite side. So the probability that an edge at the root is removed tends to 0 for `M -> infinity`, and so does the expected number of removed edges at the root, which is at most `d` times this probability. The rule depends only on the graph, so all this is unimodular. So the law is hyperfinite, and hyperfinite laws are in `S` ([T], proof of Theorem 5). If the root is almost surely not in the core, then almost surely the core is empty. So for a law outside `S` the root is in the core with positive probability.

*Paths.* Let almost surely no path be infinite in both directions, and let `x` be a vertex. If for every `n` there were two paths from `x` to the distance `n` that have only `x` in common, then there would be two such infinite paths, by a diagonal argument, and together they would be infinite in both directions. So by Menger's theorem there is a vertex `y`, different from `x`, such that the component of `x` in `G` without `y` is finite. Call a finite component `A` of `G` without one vertex `y` a *piece*. Then `y` is the only vertex outside `A` with a neighbour in `A`. We show (F1) and (F2) for pieces.

Let the pieces `A, B` belong to `y, z`. If `y = z`, they are equal or disjoint. Let `y` and `z` be different. If `z` is not in `A`, then the connected set `A` is in one component of `G` without `z`, so `A` is contained in `B` or disjoint from it. In the same way, if `y` is not in `B`, then `B` is contained in `A` or disjoint from it. If `z in A` and `y in B`, then every component of `G` without `y`, except `A`, is connected to `y` without `z`, so it is in `B`. Then `G = A ∪ B` is finite, a contradiction. This is (F1).

The pieces that contain `x` form a chain. Suppose that there is a largest one, `A`, with the vertex `y`. As shown, `y` is in a piece `B`, with a vertex `z`. By the last case `z` is not in `A`. So `A` and `y` are in one component of `G` without `z`, and this is `B`. So `B` is larger than `A`, a contradiction. So there is an infinite increasing sequence of pieces. If a vertex `y` outside its union has a neighbour in the union, then all pieces of the sequence from some point on are components of `G` without this same `y`. They contain `x`, so they are equal, a contradiction. This is (F2).

Now the law is hyperfinite as before, with pieces in place of finite sides. (Every finite side `A` is a piece: the edge that leaves `A` ends at a vertex `b` outside `A`, and `A` is a component of `G` without `b`. So the first part of the theorem is a special case of the second.)

## Theorem 3

Let `nu` be a law outside `S` with `Z(G)` almost surely empty. By [T], Theorem 2, it is a mixture of laws of finite graphs, which are in `S`, and of a law in `U_i`. As `S` is closed and convex, the part in `U_i` is outside `S`, and we may take it instead of `nu`. So let `nu in U_i`.

For a law `lambda` in `U` let `c(lambda)` be the law of the component of the root after all edges with an end in `Z(G)` are removed. The ball of radius `R` in the new graph depends only on `B(o, R + m)` in the old one. So `c : U -> U` is continuous. It is affine, and `c(nu) = nu`.

*Claim.* If `lambda in U_i` and the root is almost surely not in an infinite component of `G` without `Z(G)`, then `c(lambda) in S`. Indeed then almost surely all components of the new graph are finite. By [T], Theorem 2, `c(lambda)` is a mixture of laws `mu_H`, and `S` is closed and convex.

Let `mu in U_i` and `0 < t < 1`. We show that a neighbourhood of `(1-t) mu + t nu` in `U_i` contains only laws for which the root is with positive probability in an infinite component of `G` without `Z(G)`. If not, there is a sequence `lambda_j` in `U_i` without this property that converges to `(1-t) mu + t nu`. By the claim `c(lambda_j) in S`. So the limit `(1-t) c(mu) + t nu` is in `S`. As `S` is a face of `U` ([T], Theorem 1), `nu in S`, a contradiction.

The union of these neighbourhoods for all `mu` and `t` is open, and it is dense in `U_i`, as one sees for `t -> 0`. QED

## Theorem 4

*Local symmetries.* Let `m = 100 d`. For a graph `G` let `Z_1(G)` be the set of the vertices `f` such that the ball `B(f, m)` has an automorphism that fixes `f` and moves a neighbour of `f`. If an automorphism `h` of `G` fixes a vertex `f` that is not in `Z_1(G)`, then it fixes all neighbours of `f`. So:

(1) *Let `C` be a component of `G` without `Z_1(G)`. An automorphism of `G` that fixes one vertex of `C` fixes all vertices of `C`. Two automorphisms of `G` that agree at one vertex of `C` agree on `C`.*

*Long chains.* A *chain* is a connected set of vertices of degree 2. Let `Z_2(G)` be the set of the vertices with distance at most `m + 2` from a chain with `50 d` vertices. Let `Z(G)` be the union of `Z_1(G)` and `Z_2(G)`. This is a local pattern in the sense of Theorem 3, with the radius `m + 2 + 50 d` in place of `m`.

### A network outside S without the pattern Z

By [T], Theorem 4, there is a law `nu_0` in `U_i` outside `S`. (This is the only place where the group `2V` is used.) Give the edges at each vertex different numbers from `{1, ..., d}`, at random, and give each edge a direction, at random. Replace each edge with the direction from `u` to `v`, with the number `i` at `u` and the number `j` at `v`, by a path from `u` to `v` on which five vertices `q_1, ..., q_5` get a new leaf. The distance from `u` to `q_1` is `20 d`, the distances between neighbours in `q_1, ..., q_5` are

    1,  2 + i,  2 + j,  2,

and the distance from `q_5` to `v` is `20 d + 1`. The degrees are at most `d`. Call the vertices of the first graph *old*. A vertex of degree 3 with a neighbour of degree 1 is called a *leaf-bearer*. These are exactly the vertices `q_1, ..., q_5` on all paths. The distance from `q_1` to `q_5` is at most `2 d + 7`, which is less than `20 d`. Choose the root in the unimodular way (each old vertex represents itself and half of the new vertices on its edges, or belonging to them). Let `nu` be the law. It is in `U_i`.

*`Z_1` is empty.* Let `g` be an automorphism of `B(f, m)` with `g(f) = f`. It preserves the distance from `f`, and it maps leaf-bearers to leaf-bearers, as far as they have distance at most `m - 2` from `f`.
- *`f` is old.* On a path that starts at `f` with the number `i` the first three leaf-bearers have the distances `20 d, 20 d + 1, 20 d + 3 + i` from `f`. On a path that ends at `f` with the number `j` they have the distances `20 d + 1, 20 d + 3, 20 d + 5 + j`. These triples are different for different edges at `f`. So `g` fixes the neighbours of `f`.
- *`f` is a leaf.* It has only one neighbour.
- *`f` is on a path between `q_1` and `q_5`, or one of these.* If there is a leaf at `f`, then `g` fixes it. Suppose that `g` exchanges the two other neighbours. Then it reflects the path at `f`, at least up to the distance `20 d - 1` from `f`, because the ends of the path are not nearer. The five leaf-bearers of the path are within this distance, and there are no others. So the reflection maps the set of the five to itself, and the sequence of the four distances is the same from both sides. But its first member is 1 and its last member is 2.
- *`f` is on a path between `u` and `q_1`, with distance `r >= 1` from `u`.* In the direction of `q_1` the first leaf-bearer has distance `20 d - r` from `f`. In the other direction every leaf-bearer has distance at least `r + 20 d`. So `g` does not exchange the two neighbours.
- *`f` is on a path between `q_5` and `v`, with distance `r >= 1` from `v`.* In the same way, with `20 d + 1 - r < r + 20 d`.

*`Z_2` is empty.* The largest chains consist of an old vertex of degree 2 and the parts of two paths up to the first leaf-bearers. They have at most `20 d + 1 + 20 d` vertices, which is less than `50 d`.

*`nu` is not in `S`.* In a graph of this kind the leaf-bearers of one path have distances at most `d + 2` from the next one, and leaf-bearers of different paths have distance at least `40 d`. So one sees the groups of five, their direction (distance 1 at the beginning and 2 at the end), and so the old vertices and the edges between them. A vertex that is not a leaf is old if and only if it is outside the groups and, for some group, the leaf-bearer of this group nearest to it is the first one, at distance `20 d`, or the last one, at distance `20 d + 1`. So the ball of radius `2 m` decides whether a vertex is old. Suppose that finite graphs `G_n` converge to `nu`. Let `H_n` be the graph on the vertices of `G_n` whose ball of radius `2 m` occurs as the ball around an old vertex in a graph of the kind above, made from any graph with degrees at most `d`. Join two of them if a path as above leads from one to the other. Then `H_n` is a finite simple graph with degrees at most `d`. The ball of radius `R` in `H_n` is given by the ball of radius `m R + 2 m` in `G_n` if the latter also occurs for `nu`. So the laws of `H_n` converge to the law that we get from `nu` under the condition that the root is old, when we go back to the old graph. This is `nu_0`. So `nu_0 in S`, a contradiction.

So by Theorem 3 there is a dense open set `O` in `U_i` such that for all laws in `O` the root is with positive probability in an infinite component of `G` without `Z(G)`.

### Vertices in these components have no doubles

For a law in `U_i` and `n >= 1` let `D_n` be the event that the root `o` is in an infinite component of `G` without `Z(G)` and has a double with distance at most `n`. For `k >= n` let `D_(n,k)` be the event that `o` is not in `Z(G)`, that its component in `G` without `Z(G)` contains a vertex with distance `k` from `o`, and that there is a vertex `y` different from `o` with distance at most `n` such that the rooted balls `B(o, k)` and `B(y, k)` are isomorphic. It is clopen, because it depends on a ball. The events `D_(n,k)` decrease with `k`, and their intersection is `D_n`: there are finitely many `y`, so one of them works for infinitely many `k`, and then for all, and by a diagonal argument `y` is a double. So the laws with `P(D_n) = 0` form the `G_delta` set of the laws for which `P(D_(n,k)) < 1/j` for each `j` and some `k`. Let `Q` be the intersection of these sets for all `n`. It is enough to show that `Q` is dense in `U_i`. Then `O ∩ Q` contains a dense `G_delta` set, and for its laws the root has with positive probability no double.

*Marks.* Let `mu in U_i`, and let `l >= 50 d` be large. As in the proof of `symmetries-of-typical-random-networks` (*Chains*) we change `mu` a little, so that every chain has fewer than `l` vertices. Let `G` be the random graph after this change. Now choose each edge of `G` independently with probability `eps <= 1/2`, where `eps l` is small. On each chosen edge `ab` put a new vertex `c`, and join to `c` a new path of `l` vertices of degree 2 with a leaf at its end. By (R) the law of the new graph `G'` is as close to `mu` as we like. It is in `U_i`. We show that it is in `Q`.

The chains with `l` vertices in `G'` are exactly the new paths. So every automorphism of `G'` maps the marks to marks, and gives an automorphism of `G` that preserves the set of the chosen edges.

*Old regions.* Let `v` be a vertex of `G'` that is not in `Z(G')`. All new vertices, and the ends `a, b` of the chosen edges, have distance at most 2 from a new chain. So `v` is a vertex of `G`, and it has distance more than `m` from all new vertices and from the ends of the chosen edges. So `B(v, m)` is the same in `G` and in `G'`, and `v` is not in `Z_1(G)`. So every component `C'` of `G'` without `Z(G')` is contained in a component `C` of `G` without `Z_1(G)`.

*No doubles.* Fix `G`; only the choice of the edges is random now. Let `x` and `y` be different vertices of `G`, such that the component `C` of `x` in `G` without `Z_1(G)` exists and is infinite, and such that some automorphism of `G` maps `x` to `y`. By (1) all these automorphisms agree on `C`. Let `phi : C -> G` be their common restriction. It is injective, and it depends only on `G, x, y`, not on the choice of the edges. It has no fixed vertex, since an automorphism that fixes a vertex of `C` fixes `x`. For a vertex `z` let `I(z)` be the set of the edges at `z`. If `z` is in `C`, then `I(z)` and `I(phi(z))` are different: otherwise all these edges would join `z` to `phi(z)`, and `G` would have only two vertices. Suppose now that an automorphism of `G` that maps `x` to `y` preserves the set of the chosen edges. Then for every `z in C` the sets `I(z)` and `I(phi(z))` contain the same number of chosen edges. Given all choices but one, for an edge in only one of the two sets, this has probability at most `1 - eps`. As `C` is infinite, `phi` injective and `G` locally finite, there are infinitely many `z in C` for which the sets `I(z) ∪ I(phi(z))` are disjoint from each other. So these events are independent, and the probability that all of them happen is 0. There are countably many pairs `x, y`. So almost surely no automorphism of `G'` moves a vertex `x` of `G` whose component `C` is infinite. With the last paragraph: almost surely no vertex in an infinite component of `G'` without `Z(G')` has a double. So the law of `G'` is in `Q`. QED

## Corollary 5

If 1 holds, there is a law in `U_i` outside `S`, by [T], Theorem 2. The proof of Theorem 4 uses only that such a law exists. So 2 follows from Theorem 4, and 3 and 4 from Theorem 2, because `U_i` without `S` is open and dense ([T], proof of Theorem 4). If 1 is false, then `U_i = S_i`, and by Theorem 1 typically every vertex has a double, the core is empty, and there is no path that is infinite in both directions. So 2, 3 and 4 are false. QED

*What the network remembers.* This is proved as in the first part of the proof of Theorem 3 in `symmetries-of-typical-random-networks`, with the vertices without a double in place of the core: two different vertices without a double give rooted graphs that are not isomorphic.
