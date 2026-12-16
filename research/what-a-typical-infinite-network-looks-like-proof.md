---
rg: 2
id: what-a-typical-infinite-network-looks-like-proof
kind: route
title: Stack copies of a network, join neighbouring copies by few long links above the same places, and use that patterns, one end and cost one are G_delta conditions
target: what-a-typical-infinite-network-looks-like
requires:
  - typical-infinite-networks-have-no-finite-models
  - typical-planar-networks-are-not-planar-limits
---

[T] is the proof of `typical-infinite-networks-have-no-finite-models`; we use its remark (R), the mass transport principle (MTP) and graphings. The ergodic laws are a dense `G_delta` set in the compact spaces `U_i` and `S_i`. So it is enough to show that each property holds on a `G_delta` set that is dense in `U_i`, or in `S_i`.

## Property 1, patterns

Let `B` be the ball of radius `R` around a vertex `o` of an infinite connected graph `G` with degrees at most `d`. The laws in `U_i` that give `B` a positive probability form an open set. It is dense: there is a law `nu_B in S_i` of this kind, and `(1-t) mu + t nu_B` converges to `mu` for `t -> 0`. To find `nu_B`, let `H` be the ball of radius `R + 2` around `o` in `G`, and let `ab` be an edge of `H` with `a` at distance `R + 1` and `b` at distance `R + 2` from `o`. Take the necklace of `H` with the edge `ab` as in [T], proof of Theorem 3, (b). New vertices and edges are only behind `a` and `b`, so the ball of radius `R` around the copies of `o` is `B`. As `nu_B in S_i`, the set is dense in `S_i` too. There are countably many `B`.

*Property 5.* As `d >= 3`, there is a pattern in which a vertex has two neighbours of degree 1 and a third neighbour. By property 1 and ergodicity it occurs in the graph, and by MTP infinitely often. At each such place the two leaves can be exchanged, and all these exchanges can be made independently.

*Property 4.* By property 1 the graph contains, for every `n`, a path of `n` vertices of degree 2. The function `sin(pi j/(n+1))` on this path shows that the norm of the simple random walk operator is at least `cos(pi/(n+1))`. So the spectral radius is 1. The laws outside `S` are dense and open in `U_i`, and hyperfinite laws are in `S` ([T], Theorems 4 and 5).

## The stack

Let `(X, m)` be a probability space with an ergodic graphing with infinite components and degrees at most `d`. By [T], proof of Theorem 3, the laws of such graphings are dense in `U_i`.

*Long chains.* A *chain* is a maximal connected set of vertices of degree 2. Let `r` be a large number and `l = 3r`. In every chain with at least `l` vertices choose in a Borel way a maximal set of vertices with distances at least `r` along the chain, and join a new leaf to each of them. This concerns at most `3/r` of the vertices, and afterwards all chains have fewer than `l` vertices. So we may assume this from now on; the law has changed as little as we like.

*Links.* Let `D` be a Borel set in `X` that meets almost every component, with `0 < m(D) <= 1/(Ml)` for a large `M`, and with distances at least 10 between its points. For `z in D` let `n(z)` be a neighbour of `z`, chosen in a Borel way. Let `alpha` be irrational. The *stack* is the following graphing on `X x R/Z` with new points `u(z, y)`, `v(z, y)`, `c_1(z, y), ..., c_l(z, y)` for `z in D`, `y in R/Z`. Each `X x {y}` carries the old graph, but each edge `z n(z)`, `z in D`, is replaced by the path

`(z, y) - u(z, y) - v(z, y) - (n(z), y)`,

and there is a *link*, the path `u(z, y) - c_1(z, y) - ... - c_l(z, y) - v(z, y + alpha)`.

The degrees are at most `d`. The new points have measure `(l + 2) m(D)`, so by (R) the law of the stack is close to the old one. The stack is ergodic: let `Q` be an invariant set. For almost every `y` the set of the `x` with `(x, y) in Q` is null or conull, because the old graphing is ergodic. As `m(D) > 0` and the links lead from level `y` to level `y + alpha`, the set of the `y` for which it is conull is invariant under the rotation by `alpha`, so it is null or conull.

A component of the stack consists of *layers* `K_j`, `j in Z`. Each is a copy of an old component `K`, with new vertices `u_j(z), v_j(z)` on the edges `z n(z)` for `z in D ∩ K`. The links go from `u_j(z)` to `v_(j+1)(z)`.

*(1) For almost every component `K`, every finite set `A` and every infinite component `C` of `K \ A` the set `C ∩ D` is infinite.* Suppose not. Put the finite set `C ∩ D` into `A`. We get a finite set `A'` and an infinite component `C'` of `K \ A'` without points of `D`. A shortest path from `x in C'` to a nearest point `z` of `D` meets `A'` in some `a`, and `z` is also a nearest point of `D` for `a`. So the points of `D` nearest to points of `C'` are in a finite set. Let every `x in X` send the mass 1 in equal parts to the nearest points of `D`. Then some point receives infinite mass. By MTP this happens only on a null set.

*(2) The stack has one end.* Let `A` be a finite set of vertices in a component of the stack. It meets only layers with `a <= j <= b`. Let `C` be an infinite component of `K_j \ A`. Let `A*` be the finite set of old vertices that we get from the points of `A` in `K_j` when each `u_j(z)` or `v_j(z)` is replaced by `z` and `n(z)`. Then `C` contains an infinite component of `K \ A*`, and by (1) it contains `z`, `u_j(z)` and `v_j(z)` for infinitely many `z in D`, and almost all links at these points do not meet `A`. So infinitely many links go from `C` to `K_(j+1) \ A`. This has finitely many components, so one of them, an infinite one, is joined to `C` outside `A`. The same holds for `K_(j-1) \ A`. The layers with `j > b` are connected, and neighbouring ones are joined outside `A`. So they are all in one component `P` outside `A`, and so are the layers with `j < a`. If we start in an infinite component of `K_a \ A` and go up and down, we see that this is the same component `P`, and that it contains all infinite components of all `K_j \ A`. Now let `W` be any infinite component outside `A`. If it meets a layer with `j > b` or `j < a`, then `W = P`. If not, it meets finitely many layers. A link that does not meet `A` has its ends in the same component, so `W` has infinitely many vertices in some layer `K_j`. These are a union of some of the finitely many components of `K_j \ A`, so one of them is infinite, and `W = P`.

## Property 2, one end

For a rooted graph let `A_(r,R)` be the following condition, for `r < R`: there are two vertices at distance `r + 1` from the root that are not connected in `B(o, R) \ B(o, r)`, and each of them is connected in this set to a vertex at distance `R`. If it holds for `R`, it holds for all smaller `R`. If it holds for all `R`, then one pair of vertices is good for all `R`, so `B(o, r)` leaves at least two infinite components; and conversely. So an infinite graph has one end if and only if for each `r` there is an `R` without `A_(r,R)`. The conditions are clopen. So for `eps > 0` and `r` the set of the laws with `P(A_(r,R) for all R) < eps` is open, and the laws of graphs with one end form a `G_delta` set. By (2) it is dense in `U_i`.

## Property 3, cost

*A `G_delta` set.* Let `eps > 0`. Let `mu in U_i` be a law for which a rule finds a connected spanning subgraph `H` with expected degree less than `2 + eps`. We look for a neighbourhood of `mu` in which this is true too. For large `R` the probability is small that some edge `ox` of the network at the root is not replaced by a path of length at most `R` in `H`. The indicator function of "`xy` is an edge of `H`" can be approximated in `L^1` by a symmetric function with values 0 and 1 that depends only on a ball of bounded radius with its marks. So by MTP there is a rule that looks only at such a ball and gives a subgraph `H'` which is equal to `H` in the ball of radius `R + 1` around the root, up to a small probability. Let `H''` be the union of `H'` and of all edges `xy` of the network for which `x` and `y` are not joined by a path of length at most `R` in `H'`. Then `H''` is a connected spanning subgraph for every network, and for `mu` its expected degree is less than `2 + eps`. The expected degree of `H''` at the root for a given network depends only on a ball of bounded radius. So its expectation is a continuous function of the law, and the set where it is less than `2 + eps` is open.

*It is dense in `U_i`.* Let `mu'` be the law of the stack. We forget how it was made, and take the random network with law `mu'` and new independent marks. All old chains have fewer than `l` vertices, and this is still true after new vertices of degree 3 were put on some edges. So the links are exactly the chains with `l` vertices, and they can be seen in the network. The vertices next to the ends of the links are the points `u_j(z)` and `v_j(z)`. Each of them has exactly one neighbour of the same kind: `u_j(z)` and `v_j(z)` are neighbours. So the *vertical lines* `... u_j(z), link, v_(j+1)(z), u_(j+1)(z), link, ...` can be seen, and the layers too, as the components that remain without the links. Let `H` contain:
- all edges of the vertical lines;
- for each vertex `x` that is not on a vertical line, one edge to a neighbour in the same layer that is nearer to the points `u, v` of this layer; among several the one with the smallest mark;
- for each layer and each two vertical lines, at distance `q` in this layer, with probability `p(q)`, independently for different layers, one shortest path between them in this layer.

The first two kinds have one edge for each vertex, so they give the expected degree 2. The distance `q` of two vertical lines is the same in all layers, because the layers are copies of each other and the vertical lines are above the same places. If `p(q) > 0` for all `q`, then almost surely each two vertical lines are joined in some layer, because there are infinitely many layers. Every other vertex is joined to a vertical line. So `H` is connected. At a point `u_j(z)` there are at most `C(q)` vertical lines at distance `q`. So for `p(q) = eps/(2^(q+3) q C(q))` the paths add at most `eps` to the expected degree. The decision for the lines above `z` and `z'` in layer `j` is made with the sum modulo 1 of the marks at the points `u_j(z), v_j(z), u_j(z'), v_j(z')`. For fixed `z` and `z'` these decisions are independent, and this is all that was used.

So for a dense `G_delta` set of laws there is such an `H` for every `eps > 0`. The cost is then at most 1. It is at least 1 for every infinite network, because an infinite connected unimodular random graph has expected degree at least 2 (Aldous and Lyons, Theorem 6.1). This bound holds for every unimodular way to add a connected graph, not only for rules.

## Theorem 2

Properties 1 and 5 were shown above, also for `S_i`. By Theorem 5 of [T] the hyperfinite laws are a dense `G_delta` set in `S_i`. By (2) and the two paragraphs on `G_delta` sets it remains to show that the laws of stacks that are in `S_i` are dense in `S_i`. By [T] the laws of necklaces are dense in `S_i`. A necklace with `N` vertices in each copy is the component of a graphing on `{1, ..., N} x R/Z`, in which the step to the next copy is the rotation by an irrational number. It is ergodic. Make the stack for this graphing. Its equivalence relation is contained, up to a finite number of points above each point, in the orbit relation of an action of `Z^2`. So it is hyperfinite by the theorem of Ornstein and Weiss, and the law of the stack is hyperfinite: remove the edges between different classes of a large finite subrelation, and the edges at points whose class has more than `k` points. So it is in `S_i`.

## Theorem 3

By Theorems 1 and 2 of `typical-planar-networks-are-not-planar-limits` the laws of infinite random trees with expected degree more than 2 form a dense open set. Let such a law be ergodic. By Aldous and Lyons, Theorem 6.2, the tree has more than two ends with positive probability, so almost surely, and then it has infinitely many (Proposition 6.10 there). By a theorem of Gaboriau the cost of a tree is half its expected degree, so it is larger than 1. The same holds if all unimodular ways to add a connected graph are allowed: add independent marks; then the tree and the added graph generate the same equivalence relation, the tree is a treeing of it, and no graphing that generates the relation is cheaper than a treeing. QED
