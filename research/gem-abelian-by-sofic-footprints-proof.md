---
rg: 2
id: gem-abelian-by-sofic-footprints-proof
kind: route
title: Record the edges crossed on a sofic model with multiplicity modulo m, and compare the clusters of footprints near one good point
target: gem-abelian-by-sofic-is-weakly-sofic
requires: [glebsky-rivera-w-sofic-criterion]
---

**Set-up.** Weak soficity and soficity only concern finitely generated subgroups, so let `E = F/R` with `F` free on a finite set `Y`. Let `S` be the preimage of `A` in `F`. So `Q = F/S` is sofic and `[S, S] <= R <= S`.
Let `r_1, ..., r_k in R` and `c in F \ R`. By `glebsky-rivera-w-sofic-criterion` it is enough to find a finite quotient of `F` in which `c` is not a product of conjugates of `r_1, ..., r_k`, one of each in this order. If `c`
is not in `S`, such a quotient exists, because `Q` is sofic, so weakly sofic, and `r_i in S`. So let `c in S`. Let `L = |c| + |r_1| + ... + |r_k|` be the sum of the word lengths, and `m = 2L + 1`.

**The finite group.** Since `Q` is sofic, there is a finite set `X` on which `F` acts from the right, such that all points of `X` except at most `|X|/(2k + 2)` are *good*: the ball of radius `2L` around a good point `p` in the labelled graph of
the action is isomorphic to the ball of radius `2L` around `1` in the Cayley graph of `Q`, with `p` going to `1`. The edges of the graph are the pairs `(p, y)`, from `p` to `py`, with `p in X`, `y in Y`. For `w in F` and `p in X` let
`f_w(p) in (Z/m)^(X x Y)` count the edges that the walk from `p` along `w` crosses, with sign `+1` forwards and `-1` backwards. Then `f_(vw)(p) = f_v(p) + f_w(pv)`. So `w -> (f_w, action of w)` is a homomorphism from `F` to the finite wreath product
of `(Z/m)^(X x Y)` by `Sym(X)`. We show that its image is the finite quotient we need.

**One good point.** Suppose that `c` and `g_1^-1 r_1 g_1 ... g_k^-1 r_k g_k` have the same image. Follow the walk of the second word from `p`. Let `p_i` be the point where the part `r_i` begins. For each `i` the map `p -> p_i` is a permutation of `X`. So for at
least half of all `p` the points `p, p_1, ..., p_k` are all good. Fix such a `p`. As `r_i in S` has length at most `2L` and `p_i` is good, the walk along `r_i` from `p_i` is closed. So the walks along `g_i^-1` and `g_i` before and after it are inverse to each other and cancel in the count. Hence

```text
(1)   f_c(p) = f_(r_1)(p_1) + ... + f_(r_k)(p_k)    in (Z/m)^(X x Y).
```

**Only the neighbours count.** Let `V_0` be the set of points visited by the closed walk `c` from `p`, and `V_i` the same for `r_i` from `p_i`. Let `I` be the set of all `i >= 1` that are connected to `0` by a chain in which consecutive sets `V_i` meet. An edge
crossed by one of the walks in `I` or by the walk `c` is not crossed by any other walk. So (1) stays true if the sum is taken over `i in I` only. All these walks lie in the ball of radius `L` around `p`. So they can be read in the Cayley graph of `Q`: with
`q_i in Q` the point that corresponds to `p_i`, the signed edge count of the walk `c` from `1` is the sum over `i in I` of the edge counts of `r_i` from `q_i`, modulo `m`. All numbers on both sides are at most `L` in absolute value in total, and `m > 2L`, so the
equation holds in the integers.

**Back to the group.** Choose `u_i in F` with image `q_i` and let `n` be the product of the `u_i r_i u_i^-1`, `i in I`. Then `n in R`. Closed walks at `1` in the Cayley graph of `Q` are the elements of `S`, and `S` is the fundamental group of this graph. The signed edge count is
the map from `S` to the first homology group of the graph, and its kernel is `[S, S]`. The elements `c` and `n` have the same count. So `c n^-1 in [S, S] <= R`, and `c in R`, a contradiction. []

**Where soficity is used.** Only in the choice of `X`: a relator that is short for the ruler must fix most points, so that its walk closes up. For a finite group with another ruler, short elements move every point, and this proof stops there. The general theorem needs another argument.
