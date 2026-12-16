---
rg: 2
id: op-crowds-on-lines-planes-trees-and-products
kind: claim
title: On a tree every edge must be balanced, in the plane a height must stay bounded, and on a product of two branching trees an infinite crowd can do every bounded move by swaps
distinct_from:
  op-crowd-moves-are-neighbour-swaps-up-to-flow: that says for every network that the flow decides; this computes what the flow can be on lines, trees, the plane, higher grids and products.
---

**In plain words.** An infinite crowd makes a bounded move: everybody walks at most `r` steps, and afterwards every place is taken again. When can finitely many rounds of swaps between neighbours do the same? On a line, one number must be zero. On a tree, every edge must be crossed by as many people in one direction as in the other. In the plane, the move has a height above every square, like a map of a landscape, and the height must be bounded. On a product of two trees that branch everywhere, nothing is impossible.

![Four moves in the plane and their heights](../notes/crowd/heights.svg)

| Network | What decides | The crowd can, for example | The crowd cannot, for example |
|---|---|---|---|
| line, ladder, every network that looks like a line from far away | one number: people to the right minus people to the left, across a cut | exchange the two sides of the ladder; let one side go right and the other left | all go one step to the right |
| tree | one number for every edge | everything that is balanced at every edge | move one step along one single line of the tree |
| plane | a height, which must be bounded | let one single row go on alone | let all rows go on together |
| hyperbolic plane | a height, which must be bounded | let one single line go on alone | moves whose height grows without end |
| product of two branching trees | nothing | every bounded move | – |

The last two networks both grow exponentially. So fast growth alone does not help the crowd.

The group `W(X)` of all bounded moves, rounds, flows and the group `H(X) = H_1^{uf}(X; Z)` are defined in op-crowd-moves-are-neighbour-swaps-up-to-flow. By that page a move is a product of finitely many rounds if and only if its class in `H(X)` is 0.

## Statement

**Theorem 1 (trees).** Let `X` be a tree of bounded degree. Then `H(X)` is the group of all flows on `X`. A move `g ∈ W(X)` is a product of finitely many rounds if and only if for every edge the number of people who cross it in one direction is equal to the number of people who cross it in the other. For the line, `H(X) = Z`. More generally, if `X` is a connected graph of bounded degree that is quasi-isometric to the line, for example a Cayley graph of a group with two ends, then `H(X) = Z`: the class of `g` is the number of people who cross a fixed finite cut between the two ends in one direction, minus the number of those who cross it in the other.

**Theorem 2 (the plane).** Let `X` be the square grid `Z²`. For every `g ∈ W(X)` there is a function `h` on the unit squares, the *height* of `g`, such that for every edge the height on its left side minus the height on its right side is the flow of `g` over this edge. The height is unique up to a constant, once the shortest paths are chosen. The move `g` is a product of finitely many rounds if and only if `h` is bounded. And `H(Z²)` is isomorphic to the group of all integer functions on the squares whose values on neighbouring squares differ by a bounded amount, modulo the bounded functions. All this holds in the same way for every regular tessellation of the Euclidean or the hyperbolic plane by polygons with finitely many sides, finitely many at each vertex, with these polygons in place of the squares; also there `H(X)` is not 0.

**Theorem 3 (grids of any dimension).** Let `X = Z^d`. For `g ∈ W(X)` let the drift `D(g) ∈ R^d` be the average of `g(x) − x` over the cube `[−n, n]^d`, in the limit `n → ∞` along a fixed non-principal ultrafilter on the natural numbers. `D` is a homomorphism, and it is 0 on all products of finitely many rounds. So the translation by a vector `v ≠ 0` is never such a product. For `d ≥ 2`, a shift along one single line, with all other places fixed, is always such a product.

**Theorem 4 (products).** Let `X` and `Y` be infinite connected graphs of bounded degree that are both not amenable, for example two trees in which every vertex has at least three neighbours. Let `X × Y` be the product graph, in which `(x, y)` is a neighbour of `(x', y)` and of `(x, y')` if `x'` is a neighbour of `x` and `y'` one of `y`. Then `H(X × Y) = 0`. So every bounded move of a crowd on `X × Y` is a product of finitely many rounds, and `W(X × Y)` is equal to its commutator subgroup.

**Which transitive networks have no obstruction at all?** For infinite connected vertex-transitive graphs `X` of bounded degree, for example Cayley graphs of finitely generated groups, R. Bottinelli and T. Kaiser proved that `H_1^{uf}(X; Z) = 0` if and only if `X` has only one end, there is a number `R` such that every flow that consists of small whirls is a sum of closed walks of length at most `R`, a bounded number of them through each vertex, and `X` has a property that they call pure `H_1^{uf}`-expansion, a version of non-amenability in dimension one (Theorem 6.10 of the paper quoted below). With our general theorem these are exactly the transitive networks on which every bounded move is a product of finitely many rounds.

## Examples

- *One row of the plane moves one step to the right, all others stay.* The height is 0 below the row and 1 above it. It is bounded, so finitely many rounds are enough.
- *All rows move one step to the right.* The height grows by 1 from row to row upwards. It is not bounded, so it is impossible.
- *The rows move alternately to the right and to the left.* The height is 0 and 1 in turn: possible.
- *The upper half plane moves to the right, the lower one to the left.* The height is like a valley: it is lowest in the middle and grows by 1 with every row on both sides. So it is impossible, although the drift is 0.
- *Two free groups.* On `F_2 × F_2` with its usual generators, also every translation `x ↦ xu` is a product of finitely many rounds.

## What is new and what is known

The groups `H_1^{uf}` in these examples are known or easy to compute. That `H_1^{uf}` of a graph is the group of flows modulo the sums of circuits of bounded length, and what it is for trees, is in R. Bottinelli and T. Kaiser, *The first uniformly finite homology group with coefficients in Z and a characterisation of its vanishing in the transitive case*, arXiv:2001.04857 (Proposition 2.4 and Theorem 3.6). The vanishing in Theorem 4 is due to F. Diana and P. W. Nowak, *Eilenberg swindles and higher large scale homology of products of trees*, Groups Geom. Dyn. 11 (2017) 371–392, arXiv:1409.5219 (Theorem 1 for `n = 2`, `k = 1`, and Theorem 14); our proof uses the same idea, tails to infinity in both factors, and is written out to keep the page complete. Theorem 2 is a form of Poincaré duality. What we add is what these groups mean for permutations. For the line the result is well known; see the page on the general theorem, also for `Z^d` and for the priority search.
