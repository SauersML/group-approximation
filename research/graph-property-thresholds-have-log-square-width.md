---
rg: 2
id: graph-property-thresholds-have-log-square-width
kind: claim
title: "Every increasing graph property of n vertices goes from rare to likely in a window of width O(1/(log n)^2) (OpenAI)"
---

**ESTABLISHED (literature import)** by `graph-property-thresholds-have-log-square-width-citation`. The result is OpenAI's, not ours.

Put each edge on `n >= 2` vertices independently with probability `p`. Let `P` be a set of graphs on these vertices, neither empty nor everything, that is invariant under all permutations of the vertices and stays valid when edges are added. For `0 < a < 1`
let `p_a` be the least `p` at which `P` has probability at least `a`. Then for `0 < eps < 1/2`

    p_(1-eps) - p_eps  <=  2^19 log(1/(2 eps)) / (log n)^2     (natural logarithms).

This follows from a bound for all functions `f` of graphs with values 0 and 1 that are invariant under permutations of the vertices, increasing or not: `Var_p(f) <= 2^17 I_p(f) / (log n)^2`, where `I_p(f)` is the sum over
the edges of the probability that changing this edge changes `f`.

**For hypergraphs.** In a second paper, [*A uniform influence bound for hypergraph properties*](https://github.com/openai/math/tree/main/preprints/A-uniform-influence-bound-for-hypergraph-properties-October-5-2026) (5 October 2026), the same is
proved for `r`-uniform hypergraphs, `r >= 3`, with `C_r / (log n)^(r/(r-1))` in place of `2^17 / (log n)^2`.

**What it gives us.**

- A bound with no conditions, for any property that does not depend on the names of the vertices. For `r = 3` it holds for random 2-complexes with full 1-skeleton and the properties "the fundamental group is trivial", or finite, or amenable. (A new triangle replaces the group by a quotient, so these properties are kept when triangles are added.)
- A caution for that use: the width is absolute. For a threshold near `p = n^(-1/2)` a window of width `(log n)^(-3/2)` says nothing, since it is larger than `p`. The bound is of use when `p` and `1 - p` at the threshold are much larger than the window,
  for example near `p = 1/log n` for graphs.

**What it does not say.** It does not find the threshold, and it does not compare the window with `p` itself.

Source: OpenAI, *A Sharp Threshold Bound for Monotone Graph Properties*, 25 September 2026, https://github.com/openai/math/tree/main/preprints/A-Sharp-Threshold-Bound-for-Monotone-Graph-Properties-September-25-2026
