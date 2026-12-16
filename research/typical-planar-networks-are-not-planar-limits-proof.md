---
rg: 2
id: typical-planar-networks-are-not-planar-limits-proof
kind: route
title: Join the pieces of a planar network by a freely independent automorphism, so that all new edges are bridges, and use that finite planar graphs are hyperfinite
target: typical-planar-networks-are-not-planar-limits
requires:
  - typical-infinite-networks-have-no-finite-models
---

We use the notation and the proofs of `typical-infinite-networks-have-no-finite-models`, called [T]. A *bridge* is an edge that is in no cycle. We use three facts about `K`.

(K1) Subgraphs of graphs in `K` are in `K`. A graph is in `K` if all its finite subgraphs are.
(K2) If a new vertex is put on an edge of a graph in `K`, the graph stays in `K`.
(K3) Let some edges of a graph be bridges. If all components that remain without them are in `K`, then the graph is in `K`. For planar graphs: a finite graph is planar if its blocks are.

**`U(K)` is a closed face of `U`.** By (K1) a graph is in `K` if and only if all balls around the root are. For each `R` the probability that the ball of radius `R` is not in `K` is a continuous affine function on `U`, and it is not negative. `U(K)` is the set where all of them are 0.

**Theorem 1.** The first sentence is quoted: Elek, and Benjamini, Lyons and Schramm for trees; Ishikura for planar graphs.

*Hyperfinite laws in `U(K)` are in `S(K)`.* Cut the graph as in Theorem 5 of [T]. By (K1) we get finite graphs in `K`, so the law after the cut is a mixture of points `mu_H` with `H` in `K`. For `eps -> 0` these laws converge to the given one.

*Limits of finite graphs in `K` are hyperfinite.* For every `eps > 0` there is a `k` such that in each finite planar graph with degrees at most `d` at most `eps` times as many edges as there are vertices can be removed, so that all components have at most `k` vertices (Lipton and Tarjan; Benjamini, Schramm and Shapira, Proposition 3.2). Trees are planar. So the law of such a graph is `(2 eps, k)`-hyperfinite. The set of the `(2 eps, k)`-hyperfinite laws is closed. So all points of `S(K)` are hyperfinite.

*Trees.* The expected degree of the root is a continuous function on `U`. For a finite tree with `n` vertices it is `2 - 2/n`. So it is at most 2 on `S(K)`. For an infinite random network it is at least 2 (Aldous and Lyons, Theorem 6.1), and if it is 2, then the graph is almost surely a tree with at most two ends (Theorem 6.2 there). The rest is in Corollary 8.10 and Theorem 8.5 there; here is a direct proof. We have to show that a unimodular random infinite tree with one or two ends is hyperfinite; the event of having two ends is invariant, so we may treat the two cases separately.
- *Two ends.* The vertices that separate the two ends form a line, and all other vertices are in finite trees that hang on it. Remove each edge of the line independently with probability `eps`. All components are finite.
- *One end.* Each vertex `x` has exactly one neighbour `p(x)` in the direction of the end. Let `D(x)` be the set of all `y` with `x` among `y, p(y), p(p(y)), ...`. It is finite. Remove all edges at the vertices `x` with `|D(x)| > k`. The number `|D|` grows along `x, p(x), p(p(x)), ...`, so each remaining component has a vertex `x` that is nearest to the end, and it is contained in `D(x)`. So it has at most `k` vertices, or only one. The expected number of removed edges at the root is at most `2d` times the probability of `|D(o)| > k`, by the mass transport principle, and this tends to 0.

In the first case the pieces are finite but not bounded. Remove also all edges at vertices whose piece has more than `k` vertices; for large `k` this adds as little as we like.

**Theorem 2.** *`S(K)` is a closed face.* It is closed, and it is convex because disjoint unions of graphs in `K` are in `K`. The proof of Theorem 1 of [T] shows that it is a face, because by (K1) the finite graphs that arise by cutting are in `K`.

*`S(K)_i` is a Poulsen simplex, and the points `mu_H` with `H` in `K` accumulate exactly at its points.* The proof of Theorem 3 for `S_i` in [T] works with one change. In (a) all new edges `w_j w_(j+1)` and `u_j w_j` are bridges. In (b) the edges `u_j v_(j+1)` of the infinite necklace are bridges. By (K2) and (K3) these graphs are in `K`. The change: in [T] the necklace is the limit of finite closed necklaces, and these contain a new cycle. Take the finite open necklaces instead, the copies `H_1, ..., H_q` with the edges `u_j v_(j+1)` for `1 <= j < q`. Here these edges are bridges, so the graphs are in `K`, and by (R) they have the same limit for `q -> infinity`.

*`U(K)_i` is a Poulsen simplex.* Let `mu in U(K)_i`, and take the graphing on `(X, m)`, its equivalence relation `E`, and the sets `D` and `D_0` as in the proof of Theorem 3 for `U_i` in [T]. There we joined the components by any ergodic automorphism `theta` of `D`. Now we need one such that the orbit relation of `theta` and the restriction of `E` to `D` are *freely independent*: for almost all `z in D` there is no closed sequence `z = z_0, z_1, ..., z_(2n) = z`, `n >= 1`, in which `z_(2j+1) = theta^k z_(2j)` with some `k` that is not 0, and `z_(2j+2)` is a point different from `z_(2j+1)` in the same class of `E`. Such a `theta` exists. By D. Gaboriau, https://arxiv.org/abs/0804.0358, Theorem 1.4 (essentially A. Tornquist), for any two measure preserving countable equivalence relations on a probability space without atoms there is a relation that is generated by two freely independent subrelations which are orbit equivalent to the given ones. Apply this to the restriction of `E` to `D` and to the orbit relation of any ergodic automorphism of `D`, and move the first subrelation back to the restriction of `E` by an isomorphism.

Now consider a cycle in the new graph that contains one of the new edges `u(z)w(z)` or `w(z)w(theta z)`. It passes in turn through pieces of `theta`-orbits and pieces of old components, and it does not repeat a vertex. As `theta` has infinite orbits, it is not contained in one `theta`-orbit. If it enters the line of the points `w` through a point `u(z)`, it cannot leave it through the same point, and between two such lines it goes from one point `u(z)` to another point `u(z')` with `z` and `z'` in the same class of `E`. So it gives a closed sequence as above, and this happens only on a null set. So all these edges are bridges. Without them the graph consists of the old components, with new vertices on some edges, and of single vertices `w(z)`. By (K2) and (K3) the new graph is in `K`. The rest of the proof is as in [T]: the law of the new graph is an ergodic point of `U(K)_i` that is close to `mu`.

*Nowhere dense.* The tree in which all vertices have degree 3 is planar, and it is a point of `U(K)_i`. It is not in `S(K)`: this is clear for trees by the expected degree. For planar graphs it would be hyperfinite by Theorem 1, so by Theorem 1 for trees its expected degree would be 2. So `S(K)_i` is a proper closed face of the Poulsen simplex `U(K)_i`. The rest is as in the proof of Theorem 4 of [T].

**Theorem 3.** The points `mu_H` with `H` in `K` are isolated extreme points of `U(K)`, and each point of `U(K)` is in exactly one way a mixture of them and a point of `U(K)_i`, by Theorem 2 of [T]. With Theorem 2 above the pair `U(K), S(K)` has all properties that are listed in the proof of Theorem 6 of [T]. So it is the same pair up to an affine homeomorphism. QED
