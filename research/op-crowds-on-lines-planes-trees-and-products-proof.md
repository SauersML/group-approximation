---
rg: 2
id: op-crowds-on-lines-planes-trees-and-products-proof
kind: route
title: Heights in the plane, and debts sent to infinity twice
target: op-crowds-on-lines-planes-trees-and-products
requires: [op-crowd-moves-are-neighbour-swaps-up-to-flow]
---

We use Theorem 1 of op-crowd-moves-are-neighbour-swaps-up-to-flow: `g ∈ W(X)` is a product of finitely many rounds if and only if its flow consists of small whirls, and `H(X)` is the group of flows modulo those that consist of small whirls; every class in `H(X)` is the class of some `g`. We say that a family of closed walks is *bounded* if for some `N` all of them have length at most `N` and at most `N` of them go through each vertex.

## Theorem 1

A closed walk in a tree crosses every edge equally often in both directions. So its flow is 0, and `H(X)` is the group of all flows. The flow of `g` is 0 if and only if every edge is crossed by equally many people in both directions. In a tree the shortest paths are unique, and a person `x` crosses an edge if and only if `x` and `g(x)` are on different sides of it. On the line all edges have the same flow, because in every vertex as much flows in as out. So `H(X) = Z`.

Uniformly finite homology does not change under quasi-isometries (J. Block and S. Weinberger; see also Proposition 2.1 in the paper of Bottinelli and Kaiser quoted in the claim). So `H(X) ≅ Z` for every connected graph `X` of bounded degree that is quasi-isometric to the line. Such a graph has two ends. Let `A` be a set of vertices that contains all vertices far out at one end and none far out at the other, with only finitely many edges between `A` and its complement. The total flow over these edges out of `A` is a homomorphism from the group of flows to `Z`. It is 0 for every closed walk, and only finitely many walks of a bounded family of closed walks meet these edges. So it defines a homomorphism `H(X) → Z`. It takes the value 1 or −1 on the flow along a simple path that runs from one end to the other. So it is surjective, and a surjective homomorphism from `Z` to `Z` is an isomorphism. For the flow of `g` its value is the number of people who leave `A` minus the number of people who enter `A`. ∎

## Theorem 2

*Existence of the height.* Let `φ` be a flow on `Z²`. We look for a function `h` on the unit squares such that `φ(e) = h(left of e) − h(right of e)` for every directed edge `e`. Go around a vertex `v` and cross its four edges one after the other. The sum of the prescribed changes of `h` is the total flow out of `v` or its negative, so it is 0. The squares and the edges between them form again a square grid, and its smallest closed walks are the ones around the vertices `v`. As every closed walk in a square grid is a sum of these, `h` exists, and it is unique up to a constant. The values on neighbouring squares differ by at most `sup |φ|`. In the other direction, every integer function `h` on the squares with bounded differences between neighbours gives a flow by this formula. The flow is 0 if and only if `h` is constant.

*Bounded heights.* If `h` is bounded, `φ` is the sum over all squares `f` of `h(f)` times the closed walk around `f` with `f` on its left side. This is a bounded family, so `φ` consists of small whirls. Now let `φ` be the sum of a bounded family of closed walks of length at most `N`. Each of them has a height that is 0 outside, namely the winding number. It has absolute value at most `N` and is 0 on all squares at distance more than `N` from the walk. So only a bounded number of these heights are not 0 on a given square, and their sum is a bounded function `h'`. It is a height for `φ`, so `h − h'` is constant, and `h` is bounded.

So the map `h ↦ φ` gives an isomorphism from the functions with bounded differences modulo the bounded functions to `H(Z²)`. The statement on `g` is the case that `φ` is the flow of `g`.

*Other tessellations.* Let `X` be the graph of vertices and edges of a regular tessellation of the Euclidean or the hyperbolic plane by polygons with finitely many sides, finitely many at each vertex. Its tiles take the place of the squares. In the proof above we used three facts.

1. Every closed walk from tile to tile across edges is a sum of the walks around the vertices. This holds because the plane is simply connected.
2. The closed walk around a tile has bounded length, and every vertex lies on a bounded number of tiles.
3. For a closed walk of length at most `N` the winding number is at most `N` in absolute value, and it is 0 on all tiles whose distance from the walk is more than a bound that depends only on `N`. Here the walk lies in a disc whose radius depends only on `N`. The winding number is 0 on all tiles that do not meet this disc, because the outside of the disc is connected and not bounded. By symmetry the number of tiles that meet such a disc is bounded by a function of `N`. The bound `N` holds, because a way from tile to tile from the outside to a given tile that meets no tile twice crosses each edge at most once, and the walk has at most `N` steps.

So the proof is the same. The distance of a tile from a fixed tile is an unbounded function, and its values on neighbouring tiles differ by at most 1. So `H(X)` is not 0. ∎

## Theorem 3

*`D` is a homomorphism.* Let `f: Z^d → R^d` be bounded and `h ∈ W(Z^d)`. The sums of `f(hx)` and of `f(x)` over `x` in the cube `[−n, n]^d` differ only by terms for points within distance `|h|` of the boundary of the cube, so by at most a constant times `n^{d−1}`. So `f ∘ h` and `f` have the same average in the limit. From `gh(x) − x = (g(hx) − hx) + (hx − x)` we get `D(gh) = D(g) + D(h)`.

*Rounds.* Let `σ` be a round. If `x` and `σ(x)` are both in the cube, the terms `σ(x) − x` and `x − σ(x)` cancel. The others belong to points at the boundary. So `D(σ) = 0`. The translation by `v` has the drift `v`.

*One line.* Let `d ≥ 2`, and let `L` be a line of places `{x_0 + n v : n ∈ Z}` with `v ∈ Z^d`, `v ≠ 0`. The shift along `L` maps `x_0 + nv` to `x_0 + (n+1)v`. Choose `w ∈ Z^d` that is not a multiple of `v` by a real number. The points `x_0 + nv + kw` with `n ∈ Z` and `k ≥ 0` are pairwise different. Call `n` the place and `k` the row. Let `P` be the permutation that moves the even rows one place forward and the odd rows one place back, and `P'` the one that moves the odd rows one place forward and the even rows `2, 4, …` one place back. All other points are fixed. `P'P` is the shift along `L`. And `P` is a product of two involutions with bounded displacement: first swap the place `n` in row `2k` with the place `n` in row `2k+1`, then the place `n+1` in row `2k` with the place `n` in row `2k+1`. In the same way for `P'`. Every involution with bounded displacement is a product of finitely many rounds. ∎

## Theorem 4

**Sending debts to infinity.** *Let `X` be an infinite connected graph of bounded degree that is not amenable. Then there are a number `N` and for every vertex `x` an infinite walk `r_x` that starts at `x`, visits every vertex at most `N` times, and such that all these walks together use every edge at most `N` times.*

*Proof.* Because `X` is not amenable, there is a map `q: X → X` with bounded displacement such that every vertex has exactly two preimages (see Theorem 32, (ii) and (vi), in T. Ceccherini-Silberstein, R. Grigorchuk and P. de la Harpe, *Amenability and paradoxical decompositions for pseudogroups and for discrete metric spaces*, Proc. Steklov Inst. Math. 224 (1999) 57–97, corrected version arXiv:1603.04212). So there are two injective maps `a, b: X → X` with bounded displacement and disjoint images. Let the walk of `x` go through the points `x, b(x), ab(x), aab(x), aaab(x), …`. The points `a^n b(x)`, for all `n ≥ 0` and all `x ∈ X`, are pairwise different: if `a^n b(x) = a^m b(y)` with `n ≤ m`, then `b(x) = a^{m−n}b(y)`, because `a` is injective; as the images of `a` and `b` are disjoint, `m = n`, and then `x = y`. Join consecutive points by shortest paths. These paths have bounded length and start at different points, up to one more for each `x`. So every edge is used a bounded number of times. ∎

Let `C_0(X)` be the group of all bounded integer functions on the vertices of `X`, and `C_1(X)` the group of all bounded integer functions on the directed edges with opposite values on opposite edges. Let `∂: C_1(X) → C_0(X)` be the boundary: at each vertex what flows in minus what flows out. The walk `r_x` has the boundary `−x`. So the map `k: C_0(X) → C_1(X)`, `k(f) = −Σ_x f(x) r_x`, is defined, it maps bounded functions to bounded functions, and `∂k = id`.

**The product.** The vertices of `X × Y` are the pairs `(x, y)`. The edges are of the form `e × y` or `x × e'`, with an edge `e` of `X` or `e'` of `Y`. A flow on `X × Y` is a pair `φ = (φ_1, φ_2)`, where `φ_1` is a bounded function on the edges `e × y` and `φ_2` one on the edges `x × e'`. Let `∂_1` and `k_1` be the maps `∂` and `k` applied to the first coordinate, for each value of the second one, and `∂_2`, `k_2` the same for the second coordinate. All these maps are given by sums that are finite at each place, with bounded results. The maps with index 1 commute with the maps with index 2. We have `∂_1k_1 = id` on functions that depend on a vertex of `X`, and `∂_2k_2 = id` on functions that depend on a vertex of `Y`. That `φ` is a flow means `∂_1φ_1 + ∂_2φ_2 = 0`.

Let `s` be a bounded function on the squares `e × e'`, with opposite signs if one of the two directions is changed. The closed walk around the square `e × e'`, first along `e` and then along `e'`, has the flow with the first part `−e × ∂e'` and the second part `∂e × e'`. So the sum of these walks, `s(e × e')` times for each square, has the parts `(−∂_2 s, ∂_1 s)`. It consists of small whirls, namely closed walks of length 4.

*First step.* Let `s = k_1φ_2`. Then `∂_1 s = φ_2`. So `φ` minus the sum of whirls for `s` is the flow `(φ_1 + ∂_2k_1φ_2, 0)`. Write it as `(ω, 0)`. It is a flow, so `∂_1ω = 0`.

*Second step.* Let `s' = −k_2ω`. Then `−∂_2s' = ω` and `∂_1s' = −k_2∂_1ω = 0`. So the sum of whirls for `s'` is `(ω, 0)`.

So every flow on `X × Y` consists of small whirls, and `H(X × Y) = 0`. The statements on `W(X × Y)` follow from Theorems 1 and 2 of op-crowd-moves-are-neighbour-swaps-up-to-flow. ∎

## The examples

*The upper half plane moves to the right, the lower one to the left.* Over the horizontal edges the flow is 1 to the right in the rows `y ≥ 0` and 1 to the left in the rows `y < 0`. The left side of an edge to the right is the upper side. So the height grows by 1 with each row upwards above the middle, and by 1 with each row downwards below it. It is not bounded. The drift is 0, because the two halves cancel in each cube up to one row.

*Two free groups.* The Cayley graph of `F_2 × F_2` with the usual generators is the product of two trees in which every vertex has four neighbours. Here `x` and `xs` are neighbours for every generator `s`. The translation `x ↦ xu` by an element `u` moves every place by the same distance, the length of `u`. So it belongs to `W(F_2 × F_2)`, and Theorem 4 applies.
