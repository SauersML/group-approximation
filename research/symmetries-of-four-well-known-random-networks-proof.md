---
rg: 2
id: symmetries-of-four-well-known-random-networks-proof
kind: route
title: Countably many candidates against independent coins, a bound for isomorphic branches, and a rare pattern at every scale
target: symmetries-of-four-well-known-random-networks
requires: []
---

**Status (2026-12-16).** Written proof by an AI agent, checked by one AI reader.

A vertex stabilizer in `Aut(G)` is compact, because every vertex has finitely many neighbours. So `Aut(G)` is compact if and only if the orbit of one vertex is finite. "Isomorphic" for trees with a root means by an isomorphism that respects the roots.

## Proposition 5

Write `D(g)` for the distance from `o` to `g(o)`.

*Part 1.* Let `g` be an automorphism, and suppose `D(g) <= M_s - N_s` for some `s`. Take `z` in `Z_s` and in `B(o,N_s)`. Then `g(z)` is in `Z_s`, and its distance from `o` is at most `N_s + D(g) <= M_s`. So `g(z)` is in `B(o,N_s)`. The distance from `g(z)` to `g(o)` is that from `z` to `o`, so at most `N_s`. Hence `D(g) <= 2 N_s`. (*)

Since `M_s >= N_s + 2 N_{s+1}`, we have `M_s - N_s >= 2 N_{s+1}`. If `N_s` is bounded along a subsequence, then `M_s - N_s -> infinity` along it. If not, then `M_s - N_s >= 2 N_{s+1}` is unbounded. So in both cases there is an `s` with `D(g) <= M_s - N_s`, and `D(g) <= 2 N_s` by (*). If `s > 1`, this is at most `M_{s-1} - N_{s-1}`, and (*) gives `D(g) <= 2 N_{s-1}`. Going down we reach `D(g) <= 2 N_1`.

*Part 2.* Let `A_s` be the finite nonempty set `Z_s ∩ B(o,N_s)`. If `D(g) <= M_s - N_s`, then `g` maps `A_s` into itself, as we just saw. So every `g` stabilizes `A_s` for all large `s`. Let `K_j` be the group of the automorphisms that stabilize `A_s` for all `s >= j`. It is closed and contained in the compact stabilizer of the finite set `A_j`, so it is compact. The `K_j` increase, and their union is `Aut(G)`. QED

## Proposition 6

Let `X_r` be the set of the vertices `x` such that some automorphism other than the identity moves only vertices of `B(x,r)`. If a nontrivial automorphism moves only finitely many vertices, then some `X_r` is not empty. In an infinite unimodular random network a set of vertices that is defined by the network alone is empty or infinite, with probability one (the *no-core principle*, see I. Biringer and J. Raimbault, *Ends of unimodular random manifolds*): if it were finite and not empty, each vertex could send mass 1, in equal parts, to the nearest elements of the set, and some vertices would receive infinitely much while each sends 1. So `X_r` is infinite. Choose `x_1, x_2, ...` in `X_r` with pairwise distances greater than `2r + 2`, and for each `i` the finite nontrivial group `F_i` of all automorphisms that move only vertices of `B(x_i, r)`. These balls are disjoint, and no edge joins two of them. So for every choice of `f_i` in `F_i` the map that agrees with `f_i` on `B(x_i,r)` for all `i` and fixes all other vertices is an automorphism. QED

## A bound for isomorphic trees

**Lemma 7.** Let `p` be a law on `0, 1, 2, ...`, `c = max p_k`, and `T` the branching tree with offspring law `p`. For every tree `t` with a root and height at least `h`, the probability that `T` is isomorphic to `t` is at most `c^h`. If `c < 1` and `t` is infinite, it is 0.

*Proof.* Let `z_i` be the number of vertices of `t` at distance `i` from the root, and `Z_i` the same for `T`. If `T` is isomorphic to `t`, then `Z_i = z_i` for `i = 1, ..., h`. Given `Z_1, ..., Z_{i-1}` with `Z_{i-1} = z_{i-1} >= 1`, the number `Z_i` is a sum of `z_{i-1}` independent numbers with law `p`. Given all but one of them, the last has to take one given value. So the conditional probability of `Z_i = z_i` is at most `c`. QED

(Olsson and Wagner, https://arxiv.org/abs/2211.12801, have a similar bound.)

## Theorem 2

Here `c < 1`: if `p_k = 1`, then `k = 1` because the mean is 1. Also `p_0 > 0`, and `p_k > 0` for some `k >= 2`.

*The tree.* The vertex `v_n` has `K_n` children, where the `K_n` are independent with `P(K_n = k) = k p_k`. One of them is `v_{n+1}`. The others are roots of independent copies of the ordinary branching tree. These are finite, and we call them the bushes at `v_n`. So `T` has exactly one end.

*The path is fixed far out.* Let `E_n` be the component of `v_n` in `T` without the edge `v_n v_{n+1}`, with root `v_n`. It is finite and its height is at least `n`, because it contains `v_0`. It is independent of `K_{n+1}` and the bushes at `v_{n+1}`. By Lemma 7 the probability that one of these bushes is isomorphic to `E_n` is at most

    E min(1, K_{n+1} c^n)  <=  P(K_{n+1} > c^(-n/2)) + c^(n/2).

The sum over `n` is finite, because `E log K_n = sum p_k k log k` is finite. So there is a random `m` such that for all `n >= m` no bush at `v_{n+1}` is isomorphic to `E_n`.

*Every automorphism fixes `v_n` for large `n`.* Let `g` be an automorphism. Since `T` has one end, there is an integer `j` with `g(v_n) = v_{n+j}` for all large `n`. Then `g` maps the edge `v_n v_{n+1}` to `v_{n+j} v_{n+j+1}` and the finite component `E_n` onto `E_{n+j}`. But `E_n` is a proper subset of `E_{n+j}` if `j > 0`, and the reverse if `j < 0`. So `j = 0`.

*Going down.* Let `n >= m` and suppose that `g` fixes `v_{n+1}` and `v_{n+2}`. Then `g(v_n)` is a neighbour of `v_{n+1}` other than `v_{n+2}`, so it is `v_n` or the root of a bush at `v_{n+1}`. In the second case this bush is isomorphic to `E_n`, which is excluded. So `g(v_n) = v_n`. Hence every automorphism fixes `v_n` for all `n >= m`.

*The group.* An automorphism therefore maps `E_m` and each `B_n`, `n > m`, to itself. These finite trees are disjoint, they cover `T`, and the only edges between them are those of the path. So `Aut(T) = Aut(E_m, v_m) x product over n > m of Aut(B_n, v_n)`. Fix `k >= 2` with `p_k > 0`. The events that `K_n = k` and that the root of the first bush at `v_n` has exactly `k` children, all without children, are independent for different `n` and have the same positive probability. So infinitely many of them occur, and then `Aut(B_n, v_n)` contains an exchange of two leaves. QED

## Theorem 3

Let `c = max p_k < 1`. For a vertex `v` of `T` let `T_v` be the tree of `v` and its descendants, with root `v`. We describe vertices by the usual words, so there are countably many possible names. Given that `v` belongs to `T`, and given everything outside `T_v`, the tree `T_v` has the law of the branching tree without condition. We work with the unconditioned tree and show that certain events, contained in "T is infinite", have probability 0.

(a) *Let `v` be a name and `S` a random tree with a root that is determined by the part of `T` outside `T_v`. The probability that `T_v` is infinite and isomorphic to `S` is 0.* This is Lemma 7, given `S`.

(b) *Let `w` be a proper descendant of `v`. The probability that `T_v` is infinite and isomorphic to `T_w` is 0.* Let `R` be the tree `T_v` without `T_w`, with the place of `w` marked. So `T_v` arises from `R` by putting `T_w` at the marked place, at depth `m >= 1`. For given `R` there is, up to isomorphism, at most one tree `t` such that `t` is isomorphic to `R` with `t` at the marked place. Indeed, let `t` and `t'` be two such trees that agree up to isomorphism down to depth `r`. Then `R` with `t` and `R` with `t'` agree down to depth `r + m`, so `t` and `t'` do. By induction they agree to every depth, and since every vertex has finitely many children, they are isomorphic. Now `T_w` is independent of `R` and would have to be this one tree. If the tree is infinite, the probability is 0 by Lemma 7.

*The core.* Let `K` be the set of the vertices on two-way infinite paths. It is not empty if `T` is infinite: the number of children with infinite `T_v`, for a vertex with infinite `T_v`, has a law that is not concentrated in 1, because the mean is greater than 1 and some `p_k` with `k >= 2` is positive. So a vertex with two such children exists with probability one. `K` is a subtree and every automorphism maps it to itself. If `u v` is an edge between two vertices of `K`, both components of `T` without this edge are infinite: `v` starts two infinite paths with no other common vertex, and one of them avoids `u`; the same for `u`.

*Every automorphism fixes `K` pointwise.* Let `g` be an automorphism of `T` that moves a vertex of `K`. Then `g` acts on the tree `K` in one of three ways.

- *It fixes a vertex of `K`.* On the path in `K` from this vertex to a moved vertex let `v` be the last vertex before the first moved one, `u`. So `u` and `g(u)` are different neighbours of `v` in `K`. The component of `u` in `T` without the edge `v u`, with root `u`, is infinite and isomorphic to the component of `g(u)` without the edge `v g(u)`, with root `g(u)`. At least one of `u` and `g(u)` is a child of `v`. Call it `x`. Its component is `T_x`, and the other component is determined by the part of `T` outside `T_x`. By (a) this has probability 0.
- *It exchanges the ends of an edge `u v` of `K`*, where `v` is a child of `u`. Then `T_v` is infinite and isomorphic to the rest of `T` with root `u`, which is determined outside `T_v`. By (a) this has probability 0.
- *It is a translation along a two-way infinite path in `K`.* Let `q` be the vertex of this path nearest to the root of `T`. Beyond `q`, in the direction in which `g` moves the path, each vertex is the child of the one before. Let `v` be such a vertex. Then `w = g(v)` is a proper descendant of `v`, and `g` maps the edge from the parent of `v` to `v` to the edge from the parent of `w` to `w`. So `T_v` is isomorphic to `T_w`, and it is infinite. By (b) this has probability 0.

There are countably many names for the vertices, so with probability one no such `g` exists.

*The group.* A component of `T` without `K` is attached to `K` by one edge. It is finite. Otherwise it contains an infinite path, and this path, continued to `K` and there along an infinite path, would be a two-way infinite path. So `B_v`, the vertex `v` in `K` with the components attached to it, is a finite tree, and `Aut(T)` is the product of the groups `Aut(B_v, v)`. If `p_0 = 0`, every vertex has a child, so every `T_v` is infinite. Let `x` be the first vertex, from the root on, with at least two children. Then `x` and all its descendants are in `K`, and the vertices before `x` form a finite path that ends at `x`. A finite path has no automorphism other than the identity that fixes one of its ends. So `Aut(T)` is trivial. If `p_0 > 0`, let `k >= 2` with `p_k > 0`. Given that `T_v` is infinite, with positive probability `v` has exactly `k` children, exactly one of them, `u`, has an infinite `T_u`, and another one has exactly `k` children, all without children. Start in `K` and go each time to the first child with an infinite tree. Given the past, the tree there is again a branching tree conditioned to be infinite, so these trials are independent. With probability one this happens for infinitely many `v` in `K`. Each of them gives an exchange of two leaves. QED

*Sparse random graphs.* It is well known that `G(n,c/n)`, seen from a uniform vertex, converges locally to the branching tree with the Poisson law of mean `c`, and that for `c > 1` the vertices of the giant component are, up to a proportion that tends to 0, those whose tree is infinite. See for example R. van der Hofstad, *Random Graphs and Complex Networks*, vol. 2.

## Theorem 1

*What we use.* (1) Angel and Schramm, https://arxiv.org/abs/math/0207153: the uniform law on rooted simple triangulations of the sphere with `n` vertices converges locally to a law on infinite triangulations of the plane (Theorems 1.8 and 1.10), and this law does not change if the root moves by a step of the random walk (Theorem 3.2). (2) Richmond and Wormald (*Random triangulations of the plane*, 1988): for each simple triangulation `P` of a triangle there is an `e > 0` such that a uniform simple triangulation with `n` vertices contains at least `e n` copies of `P`, with probability tending to 1. (3) Whitney, and Imrich for infinite graphs: an automorphism of a 3-connected planar graph, here a simple triangulation of the plane, maps faces to faces. So an automorphism that fixes a vertex, an edge at it and a face at this edge is the identity. In particular the group is countable.

*Taking away the vertices of degree 3.* Let `M` be a simple triangulation of the plane, or of the sphere with many vertices. No two vertices of degree 3 are adjacent. Let `M'` be `M` without its vertices of degree 3. This is again a simple triangulation, and `M` arises from it by putting one new vertex into each face of a set `S` of faces. Conversely, a triangulation `M'` and a set `S` of faces arise in this way if and only if each vertex of degree 3 of `M'` lies on at least one face in `S`. A face of `M'` contains at most one vertex of degree 3 of `M'`. So the faces of `M'` fall into *blocks*: a *triple* consists of the three faces at a vertex of degree 3, and every other face is a block by itself, a *single*. The condition on `S` is that each triple contains a face of `S`. It concerns each block separately.

*The coins.* Let `M_n` be uniform with `n` vertices, and suppose that its root edge has no end of degree 3. This is an event of positive probability in the limit. Then `M_n` corresponds to the rooted triangulation `M_n'` and a set `S_n`. Given `M_n'`, all admissible sets with the right number of faces are equally likely. Let `a` be the number of singles in `S_n`, and `b_i` the number of triples with `i` faces in `S_n`, for `i = 1, 2, 3`. Given `M_n'` and these numbers, the singles in `S_n` are a uniform set of `a` singles, and independently the triples are divided uniformly into classes with `b_1, b_2, b_3` elements. By (2), with probability tending to 1, there are at least `e n` singles in `S_n`, at least `e n` singles outside, and `b_1, b_2 >= e n`, for some fixed `e > 0`, because each of the four situations can be placed in the interior of a suitable triangulation `P` of a triangle, and is then recognised from `P` alone. There are at most `2n` faces. So for a fixed finite number of blocks the states are, up to an error that tends to 0, independent with probabilities between `e/2` and `1 - e/2` for the two states of a single, and at least `e/2` for each of the numbers 1 and 2 in a triple.

`M'` and `S` near the root are determined by `M` near the root. So we can pass to the limit, along a subsequence for which the proportions converge too. For the infinite triangulation `M`, given that no end of the root edge has degree 3, we get: *given `M'` and some random parameters, the states of the blocks are independent, and there is a `q < 1` such that two given blocks of the same kind have the same number of faces in `S` with probability at most `q`.*

*A candidate moves infinitely many blocks.* Let `h` be an automorphism of `M'` other than the identity. It maps singles to singles and triples to triples. Take away from `M'` its vertices of degree 3. We get an infinite simple triangulation `M''` of the plane, whose faces are the blocks. Suppose that `h` moves only finitely many blocks. Then there is a vertex `v` of `M''` such that `h` maps each face at `v` to itself. These faces have only `v` in common, so `h` fixes `v`. The edges opposite to `v` in these faces form a cycle with at least three edges, and `h` maps each of them to itself. A reflection of a cycle maps at most two edges to themselves, and a rotation none. So `h` fixes the cycle pointwise and is the identity on `M''`, hence on `M'`. This is a contradiction.

*The end.* Let `h` be as before. We choose infinitely many blocks `b` with `h(b) != b` such that the pairs `{b, h(b)}` are disjoint. This is possible, because each pair meets only finitely many others. If `h` maps `S` to itself, then in each pair the two blocks have the same number of faces in `S`. By independence the probability is 0. The group `Aut(M')` is countable. So, with probability one, no automorphism of `M'` except the identity maps `S` to itself. An automorphism `g` of `M` preserves degrees, so it gives an automorphism of `M'` that maps `S` to itself. This is the identity, and then `g` fixes the vertices of degree 3 as well, because each is the only vertex of `M` inside its face of `M'`. So `Aut(M)` is trivial, given that no end of the root edge has degree 3.

*The root.* Let `N` be the event that `Aut(M)` is not trivial. It does not depend on the root. Each infinite simple triangulation has an edge without ends of degree 3, for example every edge of `M'`. If `P(N) > 0`, then by the invariance in (1) the event that `N` holds and the root edge is such an edge has positive probability. We have just excluded this. QED

*Double links.* In the triangulations of type II, two vertices `x` and `y` may be joined by three edges that bound two neighbouring regions, each with exactly one vertex inside, joined to `x` and `y`. (The two edges on the boundary of such a region and the inner vertex form two triangles.) An exchange of the two inner vertices is an automorphism of the graph. This pattern has positive probability at the root. The event that it occurs infinitely often does not change under finite changes, so by Theorem 7.2 of Angel, https://arxiv.org/abs/math/0208123, it has probability 0 or 1. If it had probability 0, the pattern would occur finitely often, with positive probability at least once. But a finite nonempty set of vertices that is defined by the network alone is impossible, as in Proposition 6: the root edge is uniform in the finite triangulations, so the limit becomes unimodular if its law is weighted with 1/degree of the root vertex. So the group is infinite.

## Theorem 4

Write `Λ(n)` for the cube `[-n,n]^d` in `Z^d`. We assume that `0` is in `C` and show that `Aut(C)` is compact with probability one. Since the law is invariant under translations, this is enough.

*The patterns.* Let `s` be large and let `Q` be the cube `[0,s]^d` with all its edges. Consider the edges in the direction of the first axis such that the lower end has all coordinates divisible by 6, both ends satisfy `6 <= x_1 < x_2 < ... < x_d < s/2`, and call them *places*. There are at least `2k` of them, where `k` is the integer part of `e s^d` and `e > 0` depends only on `d`. Fix `2k` places. For a set `W` of `k` of them let `Q_W` be `Q` without the edges in `W`. This is a connected graph.

**Lemma 8.** Every injective map from the vertices of `Q_W` to `Z^d` that maps edges to edges is the restriction of an isometry of `Z^d`. An isomorphism from `Q_W` to `Q_{W'}` exists only if `W = W'`, and then only the identity.

*Proof.* Consider first a unit cube with all its edges. Two edges at a vertex `v` of it lie in a 4-cycle, and so do their images. In `Z^d` a 4-cycle is a unit square, because the points `x + a` and `x - a` have only the neighbour `x` in common for a unit vector `a`. So the `d` edges at `v` are mapped to `d` pairwise orthogonal edges, and the unit cube is mapped to a unit cube by an isometry. Two unit cubes with a common `(d-1)`-dimensional side are mapped to two different unit cubes with a common side, so by the same isometry. The places have distance at least 5 from each other and from the boundary of `Q`. So the unit cubes in `Q` without an edge in `W` contain all vertices of `Q`, and any two of them are joined by a chain in which neighbours have a common side. This proves the first statement. An isomorphism from `Q_W` to `Q_{W'}` is therefore a symmetry of the cube `Q` that maps `W` to `W'`. The places lie in the region `x_1 < ... < x_d < s/2`, and every symmetry of the cube other than the identity maps this region to a disjoint one. So the symmetry is the identity and `W = W'`. QED

A *copy* of `Q_W` is a cube with side `s` in `Z^d`, together with an isometry from `Q` to it, such that the open edges inside the cube are exactly the images of the edges of `Q_W`. By Lemma 8 the copies that lie in `C` correspond to the isomorphisms from `Q_W` to induced subgraphs of the graph `C`. So the set `Z_W` of all vertices in copies of `Q_W` in `C` is recognisable. A given cube with a given isometry is a copy of `Q_W` with probability

    π = p^(|Q| - k) (1-p)^k = exp(-t s^d + O(s^(d-1))),   t = (d - e) log(1/p) + e log(1/(1-p)) > 0,

where `|Q| = d s (s+1)^(d-1)` is the number of edges. There are at least `2^k` sets `W`. Put `κ = e log 2`, choose `0 < η < min(κ, t)/4`, and let

    M_s = integer part of exp((t - η) s^d / d),     N'_s = integer part of exp((t - 3η) s^d / d).

*Many patterns near the centre.* Choose `n >= (N'_s/(s+1))^d` disjoint cubes `Q_1, ..., Q_n` with side `s` in `Λ(N'_s)`. Let `A_i` be the event that the open edges inside `Q_i` form a translate of some `Q_W`. These events are independent, with the same probability `a >= 2^k π`, and

    n a >= exp((κ - 3η) s^d - O(s^(d-1)) - O(log s)) -> infinity.

By Chebyshev's inequality at least `na/2` of them occur, up to a probability of at most `4/(na)`.

*Most of them lie in `C`.* Let `H_i` be the event that some vertex of `Q_i` starts an infinite open path that uses no edge inside `Q_i`. If `C` meets `Q_i`, then `H_i` occurs: follow an infinite path from its last vertex in `Q_i`. So `P(not H_i) <= h_s`, where `h_s` is the probability that `C` does not meet a cube of side `s`. It is known that `h_s <= exp(-c s)` for some `c > 0`. For `d >= 3` this follows from the theorem of Grimmett and Marstrand: a slab of a certain thickness contains an infinite cluster, and a cube of side `s` meets a number of disjoint slabs proportional to `s`, each with a chance bounded from below to contain a vertex of its infinite cluster in the cube. For `d = 2` a closed circuit of the dual lattice would have to surround the cube, and the dual percolation is subcritical. The event `H_i` depends only on edges that are not inside `Q_i`, so it is independent of `A_i`. The expected number of `i` for which `A_i` occurs and `H_i` does not is at most `n a h_s`. So with probability at least `1 - 6 h_s` there are fewer than `na/6` of them. If `A_i` and `H_i` occur, then `Q_i` is contained in `C`, because `Q_W` is connected and `C` is the only infinite cluster.

*Most of them are alone.* Suppose that `A_i` occurs, with the set `W`. We bound the expected number of copies of `Q_W` that meet `Λ(M_s)`, other than `Q_i` with its isometry. If the cube of the other copy has no edge in common with `Q_i`, its state is independent of `A_i`. The number of such cubes with isometries is at most `2^d d! (2M_s + 2s + 1)^d`. So the expected number is at most `exp(-η s^d + O(s^(d-1)))`. If the cube has an edge in common with `Q_i` but is different from `Q_i`, then it has a side of dimension `d-1` outside `Q_i`, with at least `s` edges. Their states are independent of `A_i` and prescribed. There are at most `(2s+1)^d 2^d d!` such cubes with isometries, so the expected number is at most `(2s+1)^d 2^d d! max(p, 1-p)^s`. The same cube with another isometry is impossible by Lemma 8. Let `u_s` be the sum of the two bounds. As before, with probability at least `1 - 6 u_s`, there are fewer than `na/6` indices `i` for which `A_i` occurs and there is another copy that meets `Λ(M_s)`.

The numbers `4/(na)`, `h_s` and `u_s` have finite sums over `s`. By the lemma of Borel and Cantelli, with probability one, for all large `s` there is an `i` with the following property: *`Q_i` is contained in `C` and is a copy of some `Q_W`, and no other copy of `Q_W` meets `Λ(M_s)`.* Let `Z_s` be the set `Z_W` for this `W`. So `Z_s ∩ Λ(M_s)` is the vertex set of `Q_i`.

*Distances in `C`.* Proposition 5 uses the distance in the graph `C`. It is at least the distance in `Z^d`, so the ball `B(0,M_s)` in `C` is contained in `Λ(M_s)`. By the theorem of Antal and Pisztora (*On the chemical distance for supercritical Bernoulli percolation*, 1996) there are constants `ρ` and `c > 0` such that two vertices `x, y` in `Z^d` at a large distance `r` are connected and have distance greater than `ρ r` in the cluster with probability at most `exp(-c r)`. Suppose that `0` is in `C`. The sum over all `y` of these probabilities for the pair `0, y` is finite, so with probability one all but finitely many `y` in `C` have distance at most `ρ |y|` from `0` in `C`. The finitely many others have a bounded distance. So there is a constant `ρ'` such that for all large `n` every vertex of `C` in `Λ(n)` has distance at most `ρ' n` from `0` in `C`.

So `Z_s` meets `B(0,M_s)`, and only inside `B(0,N_s)`, where `N_s = ρ' N'_s`. We have `N_s < M_s` for large `s`, and

    N_{s+1} = exp((t - 3η) s^d / d + O(s^(d-1))),

so `N_s + 2 N_{s+1} <= M_s` for all `s >= s_1`. By part 1 of Proposition 5, applied to the sequence from `s_1` on, no automorphism moves `0` further than `2 N_{s_1}` in `C`. So `Aut(C)` is compact.

*Fixed cubes.* Let `s_0 >= s_1` be so large that `M_s >= N_s + 2 N_{s_1}` for `s >= s_0`. Let `g` be an automorphism and `s >= s_0`. Then `g` maps `Q_i` to a copy of the same `Q_W` inside `B(0, N_s + 2N_{s_1})`, hence inside `Λ(M_s)`. The only one is `Q_i`. So `g` maps `Q_i` to itself, and by Lemma 8 it fixes each vertex of `Q_i`.

*Exchanges.* Let `a` and `b` be the unit vectors of the first two axes. With positive probability the edges from `0` to `a`, `-a` and `b` are open, all other edges at `a` and `-a` are closed, and `b` is in `C`. By ergodicity there are infinitely many such places. Each gives an exchange of two leaves, and these exchanges move disjoint sets. So `Aut(C)` contains a product of infinitely many groups of order 2. QED

## The examples in the text

*Two copies of the triangulation.* Let `M` be the triangulation of Theorem 1, and join each vertex to its copy. The new edges are exactly the edges that lie in no triangle. So an automorphism maps new edges to new edges, and the two copies of `M` to themselves or to each other. On `M` it gives an automorphism, which is the identity. So the group has order 2. The exchange moves all vertices, so there are no twins.

*The grid and the regular tree.* No automorphism of `Z^d` other than the identity moves only finitely many vertices: it would agree with the identity on a unit cube, and by the proof of Lemma 8 it is an isometry. In the regular tree, an automorphism that fixes a vertex `v` and moves its neighbour `u` moves the whole infinite branch at `u`. So there are no twins in either of them. Every vertex can be moved to every other, so the groups are not compact.

*The stretched binary tree.* Let the vertices of height 0 be the leaves, and replace each edge between the heights `s` and `s + 1` by a path of length `L_s`, with `L_0 < L_1 < ...`. Let `o` be a leaf and `a_s = L_0 + ... + L_{s-1}`. The branch points of height `s` form a recognisable set. The one above `o` has distance `a_s` from `o`, and every other one has distance at least `a_s + 2 L_s`. So with `N_s = a_s` and `M_s = a_s + 2 L_s - 1` the conditions of Proposition 5 before part 1 hold, and `M_s - N_s -> infinity`. All leaves are equivalent, so the group is not compact. Indeed `N_s + 2 N_{s+1} = 3 a_s + 2 L_s > M_s`.
