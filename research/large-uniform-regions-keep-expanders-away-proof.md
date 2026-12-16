---
rg: 2
id: large-uniform-regions-keep-expanders-away-proof
kind: route
title: "Shrinking a uniform region by one step loses a fixed share in an expander; a tree over a random sequence with thick layers has regions that are too large; random lifts give the trees with finitely many kinds of places"
target: large-uniform-regions-keep-expanders-away
requires: []
---

## 1. The test

Let `G_n` be an expander family with expansion `c` that converges to a random rooted graph, and let `P`, `D` and `a_L` be as in item 1. Let `A_L` be the set of the vertices `v` of `G_n` such that all vertices within distance `L` of `v` have `P`. Whether `v` is in `A_L` can be read off from a ball of fixed radius around `v`. So `|A_L|/|G_n| -> a_L` for each `L`.

Let `L ≥ 0`. First suppose `|A_(L+1)| ≤ |G_n|/2`. Then at least `c|A_(L+1)|` edges join `A_(L+1)` with its complement. Let `vw` be such an edge, with `w` in `A_(L+1)`. Each vertex within distance `L` of `v` is within distance `L+1` of `w`, so `v` is in `A_L`. So `v` is in `A_L` without `A_(L+1)`, and in particular it has `P` and at most `D` edges. So

`c |A_(L+1)| ≤ D (|A_L| - |A_(L+1)|)`.

If `a_(L+1) < 1/2`, then the supposition holds for all large `n`, and in the limit we get `(c + D) a_(L+1) ≤ D a_L`. If `a_(L+1) = 1/2`, then `a_L = 1/2` as well. In this case use for each `n` the smaller one of `A_(L+1)` and its complement. Its share goes to 1/2, so at least `(c/2 - o(1)) |G_n|` edges join the two sets, but at most `D(|A_L| - |A_(L+1)|) = o(|G_n|)` edges do. This is a contradiction. So `a_(L+1) ≤ (D/(D+c)) a_L` for all `L ≥ 0`, and `a_0 ≤ 1/2`. This proves item 1. QED

## 2. The tree

*The sequence.* Let `p(t) = t^-4/ζ(4)` for `t = 1, 2, ...`. Consider bi-infinite sequences `ω = (d_i)`, `i` in `Z`, with values 2 and 3, that consist of blocks: a block of twos, a block of threes, a block of twos, and so on, with independent lengths of distribution `p`. The mean length is finite. So there is a stationary version, in which the position 0 is uniformly distributed relative to the blocks: each block has a weight proportional to its length. The stationary version is ergodic under the shift. For the pairs (length of a block of twos, length of the next block of threes) form an independent sequence, whose shift is ergodic, and the shift of `ω` is the tower over it with height the sum of the two lengths. By symmetry `P(d_0 = 2) = 1/2`.

*The tree of a sequence.* For a sequence `ω` let `T_ω` be the infinite tree with a *level* in `Z` for each vertex, such that a vertex of level `i` has exactly `d_i` neighbours of level `i+1` and exactly `d_(i-1)` neighbours of level `i-1`, and no others. It is unique up to isomorphism, and the automorphisms that keep the levels act transitively on each level, and also on the edges between any two neighbouring levels. The root is a vertex `o` of level 0. The degree of a vertex of level `i` is `d_(i-1) + d_i`, so it is 4, 5 or 6. The random tree of item 2 is `T_ω`, as a rooted tree without the levels, with `ω` as above.

*It is unimodular.* It is enough to check `E Σ_(x~o) F(T,o,x) = E Σ_(x~o) F(T,x,o)` for all nonnegative measurable functions `F` of a tree with two neighbouring vertices in it that depend only on the isomorphism class (Aldous and Lyons, arXiv:math/0603062, Proposition 2.2). The ball of radius `r` around the root of `T_ω` depends only on finitely many of the `d_i`, so everything here is measurable. Let `f(ω)` be the value of `F(T_ω,x,y)` for an edge from a vertex `x` of level 0 to a vertex `y` of level 1, and `g(ω)` the value of `F(T_ω,y,x)`. These do not depend on the edge. Let `S` be the shift, `(Sω)_i = d_(i+1)`. Then `T_(Sω)` is `T_ω` with the levels lowered by 1. The root has `d_0(ω)` neighbours above and `d_(-1)(ω)` below. So the left side is

`E[d_0(ω) f(ω)] + E[d_(-1)(ω) g(S^-1 ω)]`,

and the right side is `E[d_0(ω) g(ω)] + E[d_(-1)(ω) f(S^-1 ω)]`. Since `d_(-1)(ω) = d_0(S^-1 ω)` and `ω` is stationary, both sides are `E[d_0 f] + E[d_0 g]`.

*It is ergodic.* Let `E` be a measurable set of rooted trees that does not change if one moves the root to a neighbour. Then `{ω : T_ω in E}` is invariant under the shift, since moving the root of `T_ω` to a neighbour above gives `T_(Sω)`. So its probability is 0 or 1.

*Its uniform regions.* Let `P` be the property "the degree is 4", so `D = 4`. The root has it if and only if `d_(-1) = d_0 = 2`. So `a_0 ≤ P(d_0 = 2) = 1/2`. All vertices within distance `L` have it if and only if `d_i = 2` for `-L-1 ≤ i ≤ L`, that is, if these `2L + 2` positions are in one block of twos. (Two neighbouring blocks have different values.) In the stationary version this has the probability

`a_L = (1/(2m)) Σ_(t ≥ 2L+2) (t - 2L - 1) p(t)`, where `m = Σ t p(t)`.

The terms with `4L + 4 ≤ t < 8L + 8` alone give at least `(1/(2m)) · (4L+4) · (2L+2) · (8L+8)^-4/ζ(4)`, which is a constant times `(L+1)^-2`. So `a_L ≥ C/(L+1)²`.

By item 1 a limit of an expander family would have `a_L ≤ (1/2)(4/(4+c))^L`. For large `L` this is a contradiction. This proves item 2. QED

## 3. The boundary of finite sets

Let `A` be a finite set of `k ≥ 1` vertices of an infinite tree in which all degrees are at least 4. At most `k - 1` edges join vertices of `A`. So at least `4k - 2(k-1) = 2k + 2` edges join `A` with the rest. So the tree of item 2 has no thin parts.

## 4. A stronger necessary condition

This is used only in the open problem. The idea to put independent labels on the finite graphs is also the one sketched by Jardón-Sánchez and Tóth, arXiv:2510.13323, Section 2.1.7. Let `G_n` be an expander family with expansion `c` and degrees at most `D` that converges to a random rooted graph `(G,o)`. Give all vertices of `G_n` and of `G` independent labels, uniformly distributed in `[0,1]`. **Then for each event `A` of rooted labelled graphs with `P(A) ≤ 1/2`**

`E[ 1_((G,o) in A) · |{x ~ o : (G,x) not in A}| ] ≥ c P(A)`.

*Proof.* Both sides change by at most `const · P(A Δ A')` if we replace `A` by `A'`: for the left side this follows from unimodularity of the labelled limit, `E Σ_(x~o) 1_((G,x) in A Δ A') = E[deg(o) 1_((G,o) in A Δ A')] ≤ D P(A Δ A')`. So we may assume that `A` can be read off from the labelled ball of some radius `r`, up to an error `ε` in `P(A)`, which we let go to 0 at the end. Let `A_n` be the set of the vertices of `G_n` whose labelled ball is in `A`. The events "`v` in `A_n`" and "`v'` in `A_n`" are independent if the distance of `v` and `v'` is greater than `2r`. So the variance of `|A_n|/|G_n|` is `O(1/|G_n|)`. The mean of `|A_n|/|G_n|` converges to `P(A)`: the balls of radius `r` without labels have finitely many types, the shares of these types converge, and given the type the labels are independent and uniform in `G_n` as in `G`. So `|A_n|/|G_n|` converges to `P(A)` in probability. In the same way the number of the edges between `A_n` and its complement, divided by `|G_n|`, converges in probability to the left side. This number is at least `c min(|A_n|, |G_n| - |A_n|)`. So the left side is at least `c min(P(A), 1 - P(A))`. Now let `ε` go to 0. The same bound holds for the original event, and there the minimum is `P(A)`, since `P(A) ≤ 1/2`. QED

## 5. Trees with finitely many kinds of places

Let `T` be as in item 3, with the orbits `1, ..., s`. Each vertex of orbit `i` has the same number `m_ij` of neighbours in orbit `j`. Let `w_i` be the probability that the root is in orbit `i`. We count pairs of neighbours, the first in orbit `i` and the second in orbit `j`. Unimodularity gives `w_i m_ij = w_j m_ji`. If `m_ij > 0`, then `m_ji > 0`. Since `T` is connected, all `w_i` are positive, and their ratios are determined by these equations and rational.

*A finite graph with cover `T`.* Choose integers `N_i` proportional to the `w_i`, all even and larger than all `m_ij`. Take `N_i` vertices of type `i`. For `i ≠ j` with `m_ij > 0` join the types `i` and `j` by a simple bipartite graph with degrees `m_ij` and `m_ji`; it exists, since `N_i m_ij = N_j m_ji`. On the vertices of type `i` put a simple `m_ii`-regular graph. Let `H` be a connected component of the result. It is finite, simple and connected, and each vertex of type `i` has `m_ij` neighbours of type `j`. All types occur in `H`, and by the same equations their numbers are proportional to the `w_i`. The universal cover of `H` is a tree with types in which each vertex of type `i` has `m_ij` neighbours of type `j`. Such a tree is unique if the type of one vertex is given, since one can build it outward from this vertex. So the cover is `T`.

*`H` has more edges than vertices.* If it has fewer, then it is a tree and equal to its cover `T`, but `T` is infinite. If the numbers are equal, then `H` has exactly one cycle, and `T` is an infinite path with finite trees attached. Then `T` has two ends, which was excluded.

*Random lifts.* Let `H_n` be a random `n`-lift of `H`: each vertex is replaced by `n` copies, and each edge by a uniformly random perfect matching between the copies of its ends, independently. By the theorem of Amit and Linial there is a `c > 0` such that `H_n` has expansion at least `c` with probability tending to 1.

*The limit.* Let `v` be a vertex of `H_n` and `r ≥ 1`. If the ball of radius `r` around `v` is not a tree, then some walk of at most `2r + 1` steps from `v`, which never goes back at once along the edge that it came from, meets a vertex twice. Such walks lie over the walks of the same kind in `H`, whose number is bounded. Follow one of them step by step up to the first repetition. The edge of the next step has not been used before. So its end is uniformly distributed among at least `n - 2r - 1` copies, and it is one of the vertices already met with probability at most `(2r+1)/(n-2r-1)`. So the ball around `v` is not a tree with probability `O(1/n)`. If it is a tree, then it is the ball in `T` around a vertex of the type of `v`. So the expected share of the vertices with a wrong ball tends to 0 for each `r`, and also if `r = r(n)` grows slowly enough with `n`. The types have the shares `w_i`. So for all large `n` we can choose a lift such that the chosen graphs have expansion at least `c` and converge to `T` with its random root. QED
