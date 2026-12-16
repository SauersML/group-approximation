---
rg: 2
id: vertex-cover-is-np-hard-below-factor-two
kind: claim
title: "For every fixed factor below 2 it is NP-hard to approximate the minimum vertex cover, also on simple unweighted graphs (OpenAI)"
distinct_from:
  k-uniform-hypergraph-vertex-cover-hardness-without-ugc: "that is about k-uniform hypergraphs with k >= 3; this is the case of graphs."
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*The Factor-Two Hardness Threshold for Vertex Cover*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Factor-Two-Hardness-Threshold-for-Vertex-Cover-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 1.2.

**Statement.** A vertex cover of a graph is a set of vertices that meets every edge; `τ(G)` is the smallest size of one. For every fixed integer `m >= 4` there is a deterministic polynomial-time reduction from 3-SAT to finite simple undirected unweighted graphs `G` with vertex set `V` such that a satisfiable formula gives `τ(G) < (1/2 + 1/m) |V|` and an unsatisfiable formula gives `τ(G) > (1 - 1/m) |V|`.
So for every fixed real `α` with `1 <= α < 2` it is NP-hard to approximate the minimum vertex cover within the factor `α`.

**The question it answers.** Whether the factor 2, which the endpoints of a maximal matching give, can be improved by a fixed amount. NP-hardness was known below `7/6` (Håstad), below `10 √5 - 21` (Dinur and Safra) and below `√2` (Khot, Minzer and Safra, with earlier parts by them and by Dinur, Khot, Kindler, Minzer and Safra and by Barak, Kothari and Steurer). For every factor below 2 it was
known under the Unique Games Conjecture (Khot and Regev). The proof here does not use the Unique Games Theorem (`unique-games-conjecture`): its only outside input on hardness is the known NP-hardness of Label Cover (from the PCP theorem and parallel repetition). With the Unique Games Theorem the reduction of Khot and Regev gives the same factors.

**What it gives us.** For `minimum-grouped-mf-relations-is-np-complete`: the least number of designated relations that force the output to vanish is NP-hard to approximate within every fixed factor below 2. Proof: the reduction in Section 4 of the source of that page turns a graph with an edge and without isolated vertices into an instance in which this least number is exactly the vertex cover number, and isolated
vertices can be left out without changing the vertex cover number.

**What it leaves open.** How fast a saving below the factor 2 has to tend to zero as the graph grows. The paper notes that its theorem is compatible with the algorithm of Karakostas, whose factor is `2 - Θ(1/√(log n))`.
