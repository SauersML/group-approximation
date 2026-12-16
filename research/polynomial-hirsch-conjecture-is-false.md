---
rg: 2
id: polynomial-hirsch-conjecture-is-false
kind: claim
title: Some simple polytopes with n facets have edge graphs of diameter larger than every power of n (OpenAI)
distinct_from:
  linear-programming-is-strongly-polynomial: that is about algorithms that need not walk along edges; this says that walks along edges can be long.
---

**ESTABLISHED (literature import)** by `polynomial-hirsch-conjecture-is-false-citation`. The result is OpenAI's, not ours.

For every large `n` there is a bounded simple polytope with rational vertices, exactly `n` facets and dimension `n^(o(1))`, whose vertex-edge graph has diameter `n^(w(n))` with
`w(n) -> infinity`. This stays true if one step may join any two vertices of a common face of dimension at most `s(n)`, for a prescribed `s(n) = n^(o(1))`.

**What it gives us.**

- The polynomial Hirsch conjecture is false. For a given start vertex no pivot rule of the simplex method has a number of steps bounded by a polynomial in the numbers of constraints and variables,
  because the shortest path along edges can already be too long.
- Together with `linear-programming-is-strongly-polynomial`: a problem can be easy although every path in its natural graph is long. The graph metric is not the right measure of the difficulty,
  a point worth remembering for Dehn functions and word problems.

**What it does not say.** It gives no exponential lower bound, and nothing for a fixed dimension. By Kalai and Kleitman the diameter is at most quasipolynomial.

Source: OpenAI, *Superpolynomial graph diameter of simple polytopes*, 24 November 2026, https://github.com/openai/math/tree/main/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026
