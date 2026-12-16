---
rg: 2
id: sidorenko-conjecture-fails
kind: claim
title: "For some bipartite graph with 35 vertices and 66 edges, some graph contains fewer copies than a random graph of the same density (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*A counterexample to Sidorenko's conjecture*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-counterexample-to-Sidorenkos-conjecture-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `t(H, G)` be the probability that a random map from the vertices of `H` to the vertices of `G` maps edges to edges, and `p(G)` this probability for a single edge. There is an explicit bipartite graph `H` with 35 vertices and 66 edges and there is a finite
simple graph `G` with at least one edge such that `t(H, G) < p(G)^66`.

**The question it answers.** Sidorenko's conjecture that `t(H, G) >= p(G)^{e(H)}` for every bipartite graph `H` and every graph `G`, where `e(H)` is the number of edges. By Corollary 1.3 the same graph `H` refutes the forcing conjecture, which says that a bipartite graph with a cycle is *forcing*: a graph that contains it as often as a random graph of the same density must be quasirandom.

**What it gives us.** The inequality may not be quoted for general bipartite `H`. For the graphs that occur most often in counting arguments, namely trees, even cycles and complete bipartite graphs, it is a classical theorem and stays available.
