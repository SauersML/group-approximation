---
rg: 2
id: typical-networks-have-amenable-symmetry-groups-proof
kind: route
title: An automorphism maps a finite side to a finite side of the same size, two of them that meet are equal, and a network with a vertex without a double has a compact symmetry group
target: typical-networks-have-amenable-symmetry-groups
requires:
  - typical-networks-doubles-or-unique-vertices
  - symmetries-of-typical-random-networks
  - what-a-typical-infinite-network-looks-like
---

[D] is the proof of `typical-networks-doubles-or-unique-vertices`. From there we use two facts on an infinite graph `G`. (F1) Two finite sides are disjoint, or one contains the other. (F2) If the core is empty, then the finite sides that contain a vertex `x` form an infinite increasing sequence with union `G`. The proof of (F2) shows more: (F3) *if a vertex `x` is in infinitely many finite sides, then their union is `G`.*

## Theorem 1

Let the core be empty, `x` a vertex, and `A_1, A_2, ...` as in (F2). Let `e_n` be the only edge that leaves `A_n`, from `a_n in A_n` to `b_n`.

*(a) If `g` is an automorphism and `g(A_n)` meets `A_n`, then `g(A_n) = A_n`.* The image is a finite side with the same number of vertices. By (F1) one of the two contains the other, so they are equal.

*(b) `G_n` is contained in `G_(n+1)`.* If `g(A_n) = A_n`, then `g(A_(n+1))` contains `A_n`, so it meets `A_(n+1)`. Use (a).

*(c) `Aut(G)` is the union of the `G_n`.* For an automorphism `g` choose `n` so large that `x` and `g(x)` are in `A_n`. Then `g(x)` is in `g(A_n)` and in `A_n`. Use (a).

*(d) `G_n = F_n x Q_n`.* Let `g in G_n`. It fixes `e_n`, the only edge that leaves `A_n`, so it fixes `a_n` and `b_n`. Let `g'` be `g` on `A_n` and the identity elsewhere. As `a_n` is fixed, `g'` preserves `e_n`, and it preserves all other edges. So `g' in F_n`. In the same way `g'^(-1) g` is an automorphism that fixes all vertices of `A_n`. The two groups commute and have only the identity in common.

*(e) Topology.* `G_n` contains the stabilizer of all vertices of the finite set `A_n`, so it is open, and so it is closed. It preserves the distance from `A_n`, so all its orbits are finite, and it is compact.

*(f) Local automorphisms.* A local automorphism moves only finitely many vertices, and these are in some `A_n`. So it is in `F_n`. The groups `F_n` are finite and increase. Now let `g` be an automorphism and `B` a finite set of vertices. Choose `n` with `B ⊂ A_n` and `g in G_n`. Then `g'` from (d) is local and agrees with `g` on `B`. So `Loc(G)` is dense.

*(g) Amenable.* Let `Aut(G)` act continuously on a compact space `X`. Each compact group `G_n` has an invariant probability measure on `X`: average with the Haar measure. These sets of measures are compact, not empty, and decrease with `n`. So they have a common point.

## Theorem 2

*1.* By Theorem 1 of `typical-networks-doubles-or-unique-vertices`, for a typical law in `S_i` the core is empty, and every vertex has infinitely many doubles. So `Aut(G)` has an infinite orbit, and it is not compact.

*2.* The proof of Theorem 4 in [D] uses only that some law in `U_i` is outside `S`. If there is a random network that is not a limit of finite graphs, such a law exists ([D], Corollary 5). The proof gives, for a typical law in `U_i`, a local pattern `Z` such that with positive probability the root is in an infinite component of `G` without `Z(G)`, and such that almost surely no vertex in these components has a double. Typical laws are ergodic. So almost surely there is such a component. It contains two vertices that are neighbours, and all automorphisms fix both. So `Aut(G)` is a vertex stabilizer, and it is compact. It is infinite, because by Theorem 1 of `what-a-typical-infinite-network-looks-like` there are infinitely many automorphisms that move only two vertices.

*3.* Compact groups are amenable, by (g) for a single group. If there is a random network as in 2, this proves the statement for `U_i`. If not, then `U_i = S_i`, and 1 with Theorem 1 proves it. For `S_i` it is 1 with Theorem 1. QED

## Theorem 3

Let `K` be a closed subgroup of `Aut(G)` that fixes both ends of an edge `xy`. Let `K_n` be the subgroup of the elements that fix all vertices of `B(x, n)`, for `n >= 1`, and let `K_0 = K`. The groups `K_n` are open and normal in `K`, since `K` preserves `B(x, n)`, and their intersection is trivial. So `K` is the inverse limit of the finite groups `K/K_n`. For `n >= 1` an element of `K_n` fixes each vertex `v` with distance `n` from `x`, and it permutes the neighbours of `v` with distance `n + 1`. There are at most `d - 1` of them, because `v` has a neighbour with distance `n - 1`. Every vertex with distance `n + 1` is a neighbour of such a `v`. So `K_n/K_(n+1)` is a subgroup of a product of finitely many symmetric groups on at most `d - 1` points. The same is true for `K_0/K_1`, because `K` fixes `x` and `y`, and `x` has at most `d - 1` other neighbours. Now let `P` be a subgroup of a product of finitely many symmetric groups on at most `d - 1` points. The kernel of the projection to the first factor is a subgroup of the product of the others. So by induction the composition factors of `P` are composition factors of subgroups of the symmetric group on `d - 1` points. By Jordan and Hoelder the same holds for the finite groups `K/K_n`.

In Theorem 1 this applies to `K = G_n`, which fixes `a_n` and `b_n` by (d). In Theorem 2, part 2, it applies to `K = Aut(G)`. For `d = 3` the symmetric group on two points has only the composition factor of order 2, so all `K/K_n` are 2-groups. The symmetric groups on at most four points are solvable. QED

## Theorem 4

Let `x` be a vertex outside the core. It is in finitely many finite sides only: otherwise their union would be `G`, by (F3), and the core would be empty. So by (F1) there is a largest one, `A(x)`. By (F1) two sets `A(x)`, `A(x')` are equal or disjoint, because each is a maximal finite side. Let `y` be the end outside `A(x)` of the edge that leaves `A(x)`. Then `y` is in the core. If not, it is in a finite side `B`. By (F1) and since `A(x)` is maximal and does not contain `y`, the sets `A(x)` and `B` are disjoint. So the edge leaves `B` too, `A(x) ∪ B` is a component of `G`, and `G` is finite, a contradiction.

So `G` consists of the core `C` and of disjoint finite graphs, each joined to one vertex of `C` by one edge. A path between two vertices of `C` cannot enter one of the finite graphs, as it could not leave it. So `C` is connected. Each vertex has finitely many neighbours, so only finitely many finite graphs hang on one vertex of `C`. As `G` is infinite, `C` is infinite.

For `v in C` let `G_v` be the finite graph that consists of `v` and all that hangs on it, with the root `v`. The colour of `v` is the isomorphism class of the rooted graph `G_v`. An automorphism of `G` preserves the core, and its restriction to `C` preserves the colours. Let `r` be this restriction. If `h` is an automorphism of `C` that preserves the colours, choose for each `v` an isomorphism of rooted graphs `G_v -> G_(h(v))`. Together they are an automorphism of `G` with the restriction `h`. So `r` is onto. Its kernel is the product of the finite groups of the automorphisms of the rooted graphs `G_v`.

*Density.* If the local automorphisms are dense in `Aut(G)`, then their restrictions are local and dense in the group of the coloured core, since `r` is onto and restriction to `C` preserves agreement on finite sets. Conversely let them be dense for the coloured core. Let `g in Aut(G)`, and let `B` be a finite set of vertices of `G`. Let `B'` be the finite set of the `v in C` for which `G_v` meets `B`. There is a local automorphism `h` of the coloured core that agrees with `r(g)` on `B'`. For `v in B'` let `G_v -> G_(h(v))` be the restriction of `g`. For all other `v` with `h(v) = v` take the identity, and for the finitely many others any isomorphism. Together these give a local automorphism of `G` that agrees with `g` on `B`. QED

## Theorem 5

*The graph.* Let `T` be the tree with three neighbours at each vertex, and `X = T x T`, with its edges and squares. A square is `e x f` with edges `e, f` of `T`. Each edge of `X` is in exactly three squares: `e x v` is in `e x f` for the three edges `f` at `v`. Let `Y` be this graph: for each square `s` two vertices `s_0, s_1`; for each edge `u` of `X`, in the squares `a, b, c`, four vertices `m(u, P)`, one for each subset `P` of `{a, b, c}` with an even number of elements; and `m(u, P)` is joined to `s_1` if `s in P` and to `s_0` if not, for `s = a, b, c`. The vertices `m(u, P)` have degree 3. The vertices `s_0, s_1` have degree 8: `s` has four edges, and for each of them two of the four sets `P` contain `s`, and two do not. Now choose a random set `M` of squares, each with probability 1/2, independently, and join a new leaf to `s_0` and a new leaf to `s_1` for each `s in M`. This is the graph `Y_M`, with degrees at most 9.

*It is a random network with one end.* A group `W` acts on `T` with one orbit of vertices, trivial vertex stabilizers and one orbit on the edges of each of three colours: the free product of three groups of order 2. So `W x W` acts on `X`, freely on the vertices and with finitely many orbits on the vertices, edges and squares, and all stabilizers are finite. So `Y_M` with a suitable random root is unimodular. `Y_M` is quasi-isometric to `X`, and the product of two infinite connected graphs has one end.

*Every automorphism preserves the pairs and groups of four, and gives a permutation of the squares.* The vertices `s_i` are those of degree at least 8. Call two squares *adjacent* if they have a common edge. Two different squares have at most one common edge. If `u` is an edge in `a, b, c`, then for all `i, j` there is exactly one `P` such that `m(u, P)` is joined to `a_i` and `b_j`, because `P` is even. So the vertices of this kind at distance 2 from `s_i` are exactly the `t_j` with `t` adjacent to `s` and `j = 0, 1`. This set determines `s`: the squares adjacent to `e x f` are the squares `e x f'` and `e' x f` with `f'` and `e'` adjacent to `f` and `e`; four of them have the first edge `e`, and four have the second edge `f`, and all others occur once. So an automorphism maps each pair `{s_0, s_1}` to a pair, and it gives a permutation `gamma` of the squares that preserves adjacency. It preserves `M`. The four vertices `m(u, P)` are those of degree 3 that are joined to vertices of the three squares at `u`, and `u` is determined by these.

*Almost surely `gamma` is the identity.* Let `L` be the graph on the edges of `T` in which two edges are joined if they have a common vertex. The graph `Sigma` of the squares with adjacency is the product `L x L`, and distances in it are sums. Let `s = e x f` and `t = e' x f'` be different, say `e` different from `e'`; the other case is the same. For each `n >= 0` there is an edge `g` with distance `n` from `e` and distance `n + dist(e, e')` from `e'`: start at `e` and go away from `e'`. So `g x f` has distance `n` from `s` and a larger distance from `t`. So the spheres `S(s, n)` and `S(t, n)` in `Sigma` are different for every `n`. If `gamma(s) = t`, then both contain the same number of elements of `M`, for every `n`. For one `n` this has probability at most 1/2, given all choices but one. For a sequence of `n` with gaps larger than `2 dist(s, t)` the unions of the two spheres are disjoint, so the events are independent. So the probability is 0. There are countably many pairs `s, t`.

*What is left.* An automorphism with trivial `gamma` is given by the set `E` of the squares `s` for which it exchanges `s_0` and `s_1`. It maps `m(u, P)` to `m(u, P')`, where `P'` is the sum modulo 2 of `P` and `E ∩ {a, b, c}`. So `E` contains an even number of the squares at each edge. Conversely every such set `E` gives an automorphism; the leaves do not matter, because `s_0` and `s_1` have a leaf or both have none. So `Aut(Y_M)` is a closed subgroup of a product of groups of order 2, and it is compact. For two paths `p, q` in `T` that are infinite in both directions the squares `e x f` with `e` in `p` and `f` in `q` form such a set: at each edge of `X` there are 0 or 2 of them. There are uncountably many. But no such set is finite and not empty: for an edge `e` for which some `e x f` is in the set, the edges `f` with `e x f` in the set form a finite set of edges of `T`, not empty, with an even number at each vertex, and in a tree there is none. So no automorphism except the identity is local. QED
