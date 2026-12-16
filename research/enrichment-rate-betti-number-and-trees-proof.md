---
rg: 2
id: enrichment-rate-betti-number-and-trees-proof
kind: route
title: "Count the edges of the free uniform spanning forest that touch a finite set; if two steps are cheap, almost every new place has only one edge back"
target: enrichment-rate-betti-number-and-trees
requires: []
---

Notation as in the claim. `Y` is the graph with vertex set `G` and an edge between `g` and `gx` for `g ∈ G`, `x ∈ S`. It is connected, has no loops and no double edges, and every vertex has degree `s`. Let `q = 1 + 2b`.

## 1. The forest

Let `H_1 ⊂ H_2 ⊂ ...` be finite connected subgraphs of `Y` with union `Y`, and `T_n` a spanning tree of `H_n`, chosen uniformly. The free uniform spanning forest `𝔉` is the limit of the `T_n` in distribution. We use from the literature:

> **(1)** *`𝔉` is a random forest with vertex set `G`, its distribution is invariant under `G`, and the expected degree of each vertex in `𝔉` is `2 + 2b = q + 1`.*

(Benjamini, Lyons, Peres and Schramm, *Uniform spanning forests*, Ann. Probab. 29 (2001), Theorems 6.4 and 7.8; Lyons, *Random complexes and ℓ²-Betti numbers*, arXiv:0811.2933; we quote both after Lyons, Pichot and Vassout, arXiv:0711.0393, the corollary on the free uniform spanning forest. Here `G` must be infinite. Elements of order 2 make no difference: if `x = x⁻¹`, the edge `{1, x}` has a stabiliser of order 2; it counts `P(e)` for the degree and `P(e)/2` for the dimension, so the formula is the same.)

> **(2)** *If `e ≠ e'` are edges of `Y` with a common vertex, then `P(e, e' ∈ 𝔉) ≥ 1/s²`.*

*Proof.* Let `e = {x, y}` and `e' = {x, y'}`, so `y ≠ y'`. Let `n` be so large that `e, e' ∈ H_n`. Let `T` be a spanning tree of `H_n`. If `e ∉ T`, add `e` to `T`; this closes one cycle, which passes through `y`; delete the other edge at `y` of this cycle. This gives a spanning tree `T'` that contains `e`. If `e ∈ T`, let `T' = T`. (If `y` has degree 1 in `H_n`, then `e` is in every `T`.) For given `T'` there are at most `s` trees `T`: `T'` itself, or `T'` without `e` and with one of the at most `s - 1` other edges at `y`. Now do the same with `T'`, `e'` and `y'`. The deleted edge is an edge at `y'` different from `e'`, so it is not `e`. We get a spanning tree that contains `e` and `e'`, and each such tree comes from at most `s²` trees `T`. So `P(e, e' ∈ T_n) ≥ 1/s²`. Let `n → ∞`. ∎

## 2. An exact count

Let `K ⊂ G` be finite and not empty, `K' = K·B(1)` and `L = K' \ K`. For a forest with vertex set `G` let

- `c(K)` be the number of components of the forest with vertex set `K` and all edges of `𝔉` inside `K`;
- `c'(K)` be the number of components of the forest with vertex set `K'` and all edges of `𝔉` with at least one end in `K`.

A finite forest has as many edges as vertices minus components. Let `i` be the number of edges of `𝔉` inside `K` and `a` the number of those between `K` and `L`. Then `i = |K| - c(K)` and `i + a = |K'| - c'(K)`. The sum of the degrees in `𝔉` over `K` is `2i + a = |K| + |K'| - c(K) - c'(K)`. Taking expectations, by (1):

> **(3)** `|K·B(1)| = q|K| + ε(K)`, *where* `ε(K) = E[c(K) + c'(K)] > 0`.

In particular `m(1) ≥ q`. This is the inequality of Lyons, Pichot and Vassout. Moreover:

> **(4)** *The expected number of vertices in `L` with at least two `𝔉`-neighbours in `K` is at most `ε(K)`. The expected number of vertices in `L` with at least two `𝔉`-neighbours in `K'` is at most `2ε(K)`.*

*Proof.* From the two formulas above `a = |L| + c(K) - c'(K)`. Let `n_0` be the number of vertices in `L` without `𝔉`-neighbours in `K`, and `n_2` the number of those with at least two. Then `a ≥ |L| - n_0 + n_2`. The `n_0` vertices are components for themselves in the second forest, so `n_0 ≤ c'(K)`. Hence `n_2 ≤ c(K) - c'(K) + n_0 ≤ c(K)`. This is the first statement.

Let `j` be the number of edges of `𝔉` inside `L`. All edges of `𝔉` inside `K'` together form a forest with vertex set `K'`, so `i + a + j < |K'|`, and hence `j < c'(K)`. A vertex in `L` with at least two `𝔉`-neighbours in `K'` has two of them in `K`, or it is an end of one of the `j` edges. So there are at most `n_2 + 2j ≤ c(K) + 2c'(K)` of them. ∎

`K` does not depend on `𝔉`. So (2) and (4) give a statement on `Y` itself:

> **(5)** *At most `s²ε(K)` vertices in `L` have at least two `Y`-neighbours in `K`, and at most `2s²ε(K)` vertices in `L` have at least two `Y`-neighbours in `K'`.*

Indeed, for each such vertex choose two edges to `K`, or to `K'`. With probability at least `1/s²` both are in `𝔉`.

## 3. The theorem

*`s ≥ q + 1`, with equality if and only if `Y` is a tree.* The degree of 1 in `𝔉` is at most `s`, and its expectation is `q + 1`. If `s = q + 1`, then almost surely all edges at 1 are in `𝔉`, and by invariance `𝔉 = Y`; so `Y` is a forest, and it is connected. If `Y` is a tree, then the `H_n` are trees, `T_n = H_n` and `𝔉 = Y`, so `s = q + 1`.

*The inequality for `m(2)`.* Let `K_0 ⊂ G` be finite and not empty, `K_1 = K_0·B(1)`, `K_2 = K_1·B(1) = K_0·B(2)`, `L_1 = K_1 \ K_0`, `L_2 = K_2 \ K_1`, and `ε_0 = ε(K_0)`, `ε_1 = ε(K_1)`. By (3)

`|K_1| = q|K_0| + ε_0`, `|K_2| = q|K_1| + ε_1 = q²|K_0| + qε_0 + ε_1`.

Every vertex in `L_1` has a `Y`-neighbour in `K_0`. By (5), for all but at most `2s²ε_0` vertices in `L_1` this is the only neighbour in `K_1`, and the other `s - 1` neighbours are in `L_2`. So there are at least `(s-1)(|L_1| - 2s²ε_0)` edges of `Y` between `L_1` and `L_2`. By (5) for `K_1`, all but at most `s²ε_1` vertices in `L_2` have only one neighbour in `K_1`, so they are on only one of these edges; the others are on at most `s`. So the number of these edges is at most `|L_2| + (s-1)s²ε_1`. Together

`(s-1)|L_1| ≤ |L_2| + (s-1)s²(2ε_0 + ε_1)`.

On the other hand

`|L_2| = (q-1)|K_1| + ε_1 = q|L_1| - ε_0 + ε_1`,

because `|L_1| = (q-1)|K_0| + ε_0`. So

`(s-1-q)|L_1| ≤ (s-1)s²(2ε_0 + ε_1) + ε_1 ≤ 2s³(ε_0 + ε_1) ≤ 2s³(qε_0 + ε_1) = 2s³(|K_2| - q²|K_0|)`.

With `|L_1| ≥ (q-1)|K_0|` and `s - 1 - q ≥ 0` this gives

`|K_0·B(2)|/|K_0| ≥ q² + (q-1)(s-1-q)/(2s³) = (1+2b)² + b(s-2-2b)/s³`. ∎

## 4. The corollary

Since `m(r+t) ≥ m(r)m(t)`, we have `γ ≥ m(2)^{1/2}` and `γ ≥ m(1) ≥ q`. Also `γ ≤ v`, because `m(r) ≤ |B(r)|`.

*Part 1.* If `γ = q`, then `m(2) ≤ q²`, so `b = 0` or `s = 2 + 2b`. In the first case `γ = 1`, and `G` is amenable by Følner's theorem. In the second case `Y` is a tree. Conversely, if `G` is amenable, then `b = 0` (Cheeger and Gromov) and `γ = 1`. If `Y` is a tree, then `|B(r)| ≤ 1 + s(1 + (s-1) + ... + (s-1)^{r-1})`, so `v ≤ s - 1 = q ≤ γ ≤ v`. (`s ≥ 2`, because `G` is infinite.)

*Part 2.* If `v = q`, then `γ = q`, because `q ≤ γ ≤ v`. So `Y` is a tree, or `G` is amenable; then `b = 0` and `v = 1`. Conversely, if `v = 1`, then `1 ≤ q ≤ v = 1`; and for trees we have just seen `v = q`. ∎

*When `Y` is a tree.* `G` acts on `Y` from the left, freely and transitively on the vertices. A group with such an action on a tree is a free product of copies of `Z`, one for each pair `{x, x⁻¹} ⊂ S` with `x² ≠ 1`, and of copies of `Z/2`, one for each `x ∈ S` with `x² = 1` (Serre, *Trees*, chapter I): reduced words in these generators are paths without backtracking, so they do not close up. Conversely the Cayley graph of such a free product with these generators is a tree.

**The example.** For `G = Z² * Z` we have `b = 0 + 0 + 1 = 1`, since for infinite `A` and `B` the number of `A * B` is the sum of the two numbers plus 1. Let `t` generate the second factor and let `F ⊂ Z²` be a square with side `n`. Then `F·B(1)` consists of `F`, `Ft`, `Ft⁻¹` and `4n` further elements of `Z²`. So `m(1) ≤ 3 + 4/n` for all `n`, and `m(1) ≥ 3` by (3).
