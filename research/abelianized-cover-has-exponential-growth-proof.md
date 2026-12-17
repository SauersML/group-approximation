---
rg: 2
id: abelianized-cover-has-exponential-growth-proof
kind: route
title: "Proof: go around a small closed path at many places, or not"
target: abelianized-cover-has-exponential-growth
requires: []
---

Let `x_1, ..., x_n` be free generators of `F`, and `Γ` the Cayley graph of `F/A`: for each vertex `g` and each `i` there is an edge from `g` to `g x_i`. A word `w` gives a path in `Γ` that starts at 1. Its *flow* `f_w` is the function that says for each edge how often the path runs through it, forwards minus backwards.

**The flow depends only on the element of `F/[A,A]`.** Let `w' = w a` in `F` with `a` in `[A,A]`. Cancelling `x x^-1` does not change a flow. The path of `w a` is the path of `w`, followed by the translate of the closed path of `a`. The map from `A` to the functions on edges, `b -> f_b`, is a homomorphism, because the paths of elements of `A` begin and end at 1. So it is 0 on `[A,A]`, and `f_(w') = f_w`.

**A small closed path.** Let `r` be a shortest reduced word other than 1 in `A`, of length `c`. Its path is closed, and it visits no vertex twice except at the end: otherwise a proper part of `r` would be a shorter reduced word in `A`, not 1. So it runs through no edge twice. (This could only happen for `c = 2` and `r = x x^-1`, which is not reduced.) So `f_r` is `1` or `-1` on the `c` edges of the path. All its vertices have distance at most `c/2` from 1.

**A long path.** `F/A` is infinite and finitely generated, so for every `q` there is a shortest path of length `(c+1)q` from 1 to some vertex. Let `s_1 ... s_((c+1)q)` be its word, and let `g_j` be its vertex number `(c+1)j`, for `j = 1, ..., q`. The distance of `g_i` and `g_j` is at least `c + 1` for `i != j`. So the translates of the path of `r` that start at the `g_j` have no vertex in common, and so no edge.

**The choices.** For every set `I` of numbers from `1, ..., q` let `w_I` be the word that one gets by putting in `r` after the letter number `(c+1)j`, for all `j` in `I`. Its length is at most `(c+1)q + cq = (2c+1)q`. Its flow is the flow of the long path, plus the sum of the translates of `f_r` to `g_j`, for `j` in `I`. These translates are not 0, and no two of them are different from 0 on the same edge. So different sets `I` give different flows, and the `2^q` words `w_I` give different elements of `F/[A,A]`.

**The case that `F/A` is finite.** Then `A` has finite index in `F`, so it is finitely generated, and `A/[A,A]` is an abelian subgroup of finite index in `F/[A,A]`. QED
