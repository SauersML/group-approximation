---
rg: 2
id: graphs-split-into-pieces-of-low-threshold
kind: claim
title: "The edges of every graph split into boundedly many pieces, each with threshold at most a constant times the integral expectation threshold of the graph (OpenAI)"
---

**ESTABLISHED (literature import)** by `graphs-split-into-pieces-of-low-threshold-citation`. The result is OpenAI's, not ours.

For a graph `J` on at most `n` vertices let `p_c(J;n)` be the least `p` for which the random graph `G(n,p)` contains a copy of `J` with probability at least 1/2, and 0 if `J` has no edge. For a graph `H` with an edge on at most `n` vertices let `q(H;n)` be the largest `p` in `[0,1]` for which there is a family `C` of sets of edges of the
complete graph on `n` vertices such that every edge set whose graph contains a copy of `H` includes a member of `C`, and the sum of `p^|S|` over all `S` in `C` is at most 1/2. For `H` without edges let `q(H;n) = 0`.

**Theorem.** There are absolute constants `k` and `L` such that for every `n >= 2` and every graph `H` on at most `n` vertices the edges of `H` can be divided into `k` sets, some possibly empty, that form graphs `H_1, ..., H_k` with

    p_c(H_i; n)  <=  L q(H; n)      for all i.

The division depends only on `H` and `n`.

**What it does not say.** The pieces are placed separately: that each `H_i` is found in `G(n,p)` does not mean that the copies fit together to a copy of `H`.

Source: OpenAI, *Graph Decompositions at the Integral Expectation Threshold*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Graph-Decompositions-at-the-Integral-Expectation-Threshold-October-5-2026
