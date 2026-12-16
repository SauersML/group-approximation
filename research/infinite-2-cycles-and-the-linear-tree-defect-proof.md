---
rg: 2
id: infinite-2-cycles-and-the-linear-tree-defect-proof
kind: route
title: By compactness a hitting set stops infinite 2-cycles within finite distance, and the certificates of finite linear algebra are the chain rerouting
target: infinite-2-cycles-and-the-linear-tree-defect
requires:
  - broken-2-cells-at-least-second-l2-betti-number
  - tree-defect-counted-by-rank
---

**Notation.** `C_1, C_2` are the finite chains of `Y` over `K`, with the edges and the 2-cells as bases, and `d : C_2 -> C_1`. For a 2-cell `u` and an edge `e` let `[u : e]` be the coefficient of `e` in `du`. For a function `x` on the 2-cells, `(dx)(e)` is the sum over `u` of `x(u) [u : e]`. For a 2-cell `v` let `E(v, L)` be the set of edges with an end at distance at most `L`, in the Cayley graph, from a corner of `v`; it contains the edges of `v`. Let `N(v, L)` consist of `v` and all 2-cells that have an edge in `E(v, L)`; both sets are finite.

`G` acts freely on the set of 2-cells, with one orbit for each `r` in `R`. A random invariant set `D` is the same as a measurable set of pairs `(r, x)` over a probability-measure-preserving action of `G`; multiply by a Bernoulli action to make it free.

A *chain rerouting* is a measurable family of `K`-linear maps `h_x : C_1 -> C_2`, for the points `x` of a free action, with `h_(gx) = g h_x g^(-1)`, and with *bounded reach*: for some `L` the chain `h_x(e)` contains only 2-cells `v` with `e` in `E(v, L)`. A 2-cell `u` is broken at `x` if `h_x(du)` is not `u`.

Say that `D` *stops `v` within `L`* if there is no function `x` on the 2-cells with `x(v) = 1`, `x = 0` on `D`, and `(dx)(e) = 0` for all `e` in `E(v, L)`. This depends only on the set `D` inside `N(v, L)`. If `v` is in `D`, then `D` stops `v` within 0.

## 1. Certificates

**Lemma 1.** `D` stops `v` within `L` if and only if `v` is in `D` or there is a function `f` on `E(v, L)` with values in `K` such that for all 2-cells `u` outside `D`

    (1)  sum over e of f(e) [u : e]  =  1 if u = v,  and 0 if not.

*Proof.* Let `v` be outside `D`. The unknowns `x(u)`, for `u` in `N(v, L)` outside `D`, have to solve finitely many linear equations, `(dx)(e) = 0` for `e` in `E(v, L)` and `x(v) = 1`. A finite linear system has no solution if and only if a linear combination of its equations reads `0 = 1`. The homogeneous equations alone always have the solution 0, so the equation `x(v) = 1` occurs in this combination, and after scaling we get `f` with `sum f(e) (dx)(e) = x(v)` for all `x` that vanish on `D`. This is (1). For `u` outside `N(v, L)` both sides of (1) are 0. QED

The system has integer coefficients. So it has a solution over `K` if and only if it has one over the prime field of `K`. So whether `D` stops `v` within `L` depends only on the characteristic of `K`.

**Lemma 2.** `D` meets every infinite 2-cycle other than 0 if and only if for every 2-cell `v` there is an `L` such that `D` stops `v` within `L`.

*Proof.* If `x` is an infinite 2-cycle that avoids `D`, and `x(v)` is not 0, then `x/x(v)` shows that `D` does not stop `v` within any `L`. Conversely suppose `D` does not stop `v` within any `L`. Let `A_L` be the set of all functions on the 2-cells of `N(v, L)` that solve the system above. It is a nonempty affine space of finite dimension, and restriction maps `A_(L+1)` to `A_L`. The images of `A_M` in `A_L`, for `M = L, L+1, ...`, are a decreasing sequence of nonempty affine subspaces, so it becomes constant; call the last one `B_L`. The maps `B_(L+1) -> B_L` are onto, so there is a function on all 2-cells whose restrictions are in the sets `B_L`. It is an infinite 2-cycle that avoids `D`, with value 1 at `v`. QED

## 2. Statement 1

*From `h` to `D`.* Let `h` be a chain rerouting with reach `L`, and `D` the set of its broken 2-cells. Let `v` be outside `D`, and let `f(e)` be the coefficient of `v` in `h_x(e)`; it is 0 outside `E(v, L)`. For `u` outside `D` the sum in (1) is the coefficient of `v` in `h_x(du) = u`. So (1) holds, and `D` stops `v` within `L`. By Lemma 2 `D` meets every infinite 2-cycle other than 0.

*From `D` to `h`.* Let `D` meet every infinite 2-cycle other than 0, and let `e > 0`. By Lemma 2 there is a number `L` such that the set of 2-cells that `D` does not stop within `L` has density less than `e`. Let `D'` be the union of `D` with this set. It is invariant, and stops every 2-cell within `L`: a larger set stops more. For `v` outside `D'` choose `f_v` as in Lemma 1 for `D'`. The set `D'` inside `N(v, L)` has only finitely many possible shapes up to translation by `G`; choose one `f` for each shape. So the choice is measurable, invariant, and takes finitely many values. For `v` in `D'` let `f_v = 0`. Put

    h(e) = sum over v of f_v(e) v.

The sum is finite, the reach is at most `L`, and for `u` outside `D'`, by (1), `h(du)` is the sum over all `v` outside `D'` of `v` times (1 if `u = v`, 0 if not), so it is `u`. So all broken 2-cells are in `D'`, and their density is less than the density of `D` plus `e`.

So the two infima are equal. By the remark after Lemma 1 they depend only on the characteristic. For `K = C` the maps `h` just constructed have finitely many coefficients, so they are chain reroutings in the sense of `tree-defect-counted-by-rank`; and those have bounded reach by definition.

## 3. Statement 2

*Lower bound.* Let `Z` be the Hilbert space of square-summable complex 2-cycles of `Y`. Let `D` be given over an action on `(X, mu)`, and suppose that almost surely `D` meets all elements of `Z` other than 0 at the same time. Restriction to `D` is a map from the measurable square-integrable fields of elements of `Z` to the square-integrable functions on `D`, seen as a subset of `R x X x G`. It commutes with the von Neumann algebra of the action (the crossed product), it is bounded, and it is injective. The dimension of the first space is `dim_G Z`, that of the second one is the density of `D`. So the density is at least `dim_G Z`.

*It is reached.* Let `p` be the projection from the square-summable functions on the 2-cells onto `Z`, and `D` the determinantal random set of `p`. Its law is invariant because `Z` is, and the probability that `u` is in `D` is `<pu, u>`. So its density is `dim_G Z`. By Lyons' Theorem 7.11 almost surely the vectors `pu`, for `u` in `D`, span a dense subspace of `Z`. If `x` in `Z` vanishes on `D`, then `<x, pu> = <x, u> = 0` for all `u` in `D`, so `x = 0`.

*The inequalities.* Let the presentation complex be aspherical. Then `Y` is contractible, so `dim_G Z = b_2^(2)(G)`. A square-summable 2-cycle is an infinite 2-cycle over `C`, so `b_2^(2)(G) <= c_C(P)`, and this is `c_K(P)` for all `K` of characteristic 0. For the upper bound take a rerouting by words. As in Section 1 of `tree-defect-counted-by-rank-proof`, put the edge itself in the place of every detour longer than some large `l`; this breaks few new 2-cells. Then for each edge `e` the chain of `e` minus its detour is one of finitely many cycles up to translation. Let `h(e)` be the 2-chain with this boundary. It exists and is unique, because `H_1(Y; K) = H_2(Y; K) = 0`. If the 2-cell `u` is saved by the words, its boundary after the rerouting is a closed path that cancels completely, so its chain is 0. This chain is `du - d h(du)`, so `u = h(du)`. So `h` saves every 2-cell that the words save, and `c_K(P) <= td(P)`.

## 4. Statement 3

Since the presentation complex is aspherical, `G` has a finite classifying space, so it is torsion-free, and

    (2)  0 -> C_2 -> C_1 -> I -> 0

is exact, where `I` is the augmentation ideal of `KG`.

*If `G` is free,* then `I` is a free `KG`-module, so (2) splits. So there is a `KG`-linear map `h : C_1 -> C_2` with `hd = 1`. It is a chain rerouting without broken 2-cells (constant in `x`), so by Section 2 the empty set meets every infinite 2-cycle other than 0: there is none.

*If there is no infinite 2-cycle other than 0,* then by Lemma 2 the empty set stops the 2-cell of `r` at 1 within some `L(r)`, for each `r` in `R`. Choose `f` for these 2-cells as in Lemma 1, and translate them by `G`. The map `h` of Section 2 is then `KG`-linear, and `hd = 1`. So (2) splits, `I` is projective, and `G` has cohomological dimension at most one over `K`. A finitely generated torsion-free group with this property is free (Stallings; Swan for all commutative coefficient rings).

## 5. Statement 4

Let `D` stop every 2-cell within `L`. Suppose that for every `r` in `R` the set `N(v, L)`, for `v` the 2-cell of `r` at 1, avoids `D` with positive probability. Then the empty set stops `v` within `L`, because this depends only on `D` inside `N(v, L)`. By translation the empty set stops every 2-cell, so by Lemma 2 there is no infinite 2-cycle other than 0, and `G` is free by statement 3. So if `G` is not free, there is an `r` such that `N(v, L)` meets `D` almost surely. The expected number of elements of `D` in `N(v, L)` is then at least 1. It is the sum over `u` in `N(v, L)` of the probability that `u` is in `D`. If `N(v, L)` has `n(s)` elements of the orbit of `s` in `R`, this sum is at most the maximum of the numbers `n(s)` times the density of `D`, so at most `N(L)` times the density.

## 6. Statement 5

Here `Y` is a plane, and every edge lies on exactly two 2-cells, each with coefficient 1 or -1. Let `L >= 2`. Let `M` be an invariant random set of elements of `G` such that every element of `G` has distance less than `L` from `M`. Let `D` contain for each `m` in `M` the 2-cell of the relator at `m`; it has the density of `M`. We use two choices of `M`.

*First choice.* Let `M` be a maximal set with distances at least `L` between different elements, that is, a maximal independent set in the graph of all pairs at distance less than `L`, chosen measurably over a Bernoulli action (Kechris, Solecki and Todorcevic). The balls of radius `(L-1)/2` around the points of `M` are disjoint, so the density of `M` is at most `1/|B((L-1)/2)|`.

*Second choice.* Let `b = |B(L-1)|` and `t = (log b)/b`. Put each element of `G` into `M_0` independently with probability `t`, and let `M` be `M_0` together with all elements that have no element of `M_0` at distance less than `L`. The density of `M` is at most `t + (1-t)^b <= t + exp(-tb) = (1 + log b)/b`.

Let `v` be a 2-cell outside `D`, `g` one of its corners, and `m` in `M` at distance less than `L` from `g`. Walk along edges from `g` to `m`. All 2-cells at one corner are linked by edges at this corner, so there is a chain of 2-cells from `v` to the 2-cell of `D` at `m` in which neighbours have a common edge at distance less than `L` from `v`. If `dx = 0` at these edges, the values of `x` at neighbours differ only by a sign. So `x(v)` is 0 if `x` avoids `D`. So `D` stops every 2-cell within `L`.

As `b` tends to infinity with `L`, `c_K(P) = 0`. *Comparison with statement 4.* Let the genus be `g`. A 2-cell with an edge at distance at most `L` from `v` has a corner at distance at most `L` from one of the `4g` corners of `v`, and every corner lies on `4g` 2-cells. So `N(L) <= 16 g^2 |B(L)| <= 16 g^2 (4g+1) b`. So `(1 + log b)/b` is at most a constant times `L/N(L)`. For genus 1, `|B(n)| = 2n^2 + 2n + 1` for whole numbers `n`, so `1/|B((L-1)/2)|` is at most a constant times `1/N(L)`. For genus at least 2 the balls grow exponentially, and the first choice is not good enough for this comparison.

## 7. Statement 6

Let `Y` be contractible. As `G` acts freely with finite quotient, `H^2(G; KG)` is the cohomology of `Y` with finite supports: the space of finite 2-cochains modulo the coboundaries of finite 1-cochains. A linear form on the space of finite 2-cochains is a function `x` on the 2-cells, and it vanishes on all coboundaries of single edges if and only if `dx = 0`. So the space of infinite 2-cycles is the dual space of `H^2(G; KG)`. A set of vectors spans a vector space if and only if no linear form other than 0 vanishes on all of them. This is the first claim.

Let `P'` be another finite aspherical presentation of `G`. The class of a 2-cell of `P` in `H^2(G; KG)` is a finite linear combination of classes of 2-cells of `P'`. Choose such a combination for each `r` in `R` at 1, and translate it by `G`. If `D` spans, then the set `D'` of all 2-cells of `P'` that occur in the combinations for the elements of `D` spans too. It is invariant, and its density is at most a constant times the density of `D`, where the constant is the largest number of terms. So `c_K(P) = 0` implies `c_K(P') = 0`.

## 8. The remark on matrices

Let `a` be an `m x n` matrix over `CG`. An infinite solution is a function `x` from `{1, ..., m} x G` to `C` with `x a = 0`; each entry of `x a` is a finite sum. The lower bound in Section 3 works without change, with the space of square-summable solutions, whose dimension is `dim ker a`. If `s` is an automorphism of `C`, then `x` is an infinite solution for `a` if and only if `s(x)` is one for `s(a)`, and both vanish at the same places. So the same sets `D` work for `a` and `s(a)`.
