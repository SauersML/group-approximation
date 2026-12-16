---
rg: 2
id: min-uncut-is-np-hard-within-every-constant
kind: claim
title: "For every fixed C > 1 it is NP-hard to approximate within the factor C the least number of edges whose deletion makes a simple graph bipartite (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Constant-factor hardness of Min-UnCut*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Constant-factor-hardness-of-Min-UnCut-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** For a finite simple undirected graph `G` let `u(G)` be the least number of edges whose deletion makes `G` bipartite; this is the least number of edges that a division of the vertices into two parts leaves uncut. For every fixed integer `K >= 2` there is a deterministic polynomial-time reduction that turns a 3-SAT formula into such a graph `G` and an integer `k >= 1` with
`u(G) <= k` if the formula is satisfiable and `u(G) > K k` if it is not. So for every fixed `C > 1` it is NP-hard to approximate `u(G)` within the factor `C`.

**The question it answers.** Which constant factors are possible for Min-UnCut. Agarwal, Charikar, Makarychev and Makarychev have a randomized algorithm with the factor `O(√(log |V|))`. For weighted graphs NP-hardness was known for single constants, up to about `1.48969` (Martinsson, after Håstad, Huang, Manokaran, O'Donnell and Wright and after Wiman), and for every constant under the Unique Games Conjecture
(from the work of Khot, Kindler, Mossel and O'Donnell). The proof here does not use the Unique Games Theorem (`unique-games-conjecture`): it starts from Håstad's gap for parity equations and from parallel repetition (Raz; Holenstein).

**What it gives us.** In the language of cochains: for every fixed `C > 1` it is NP-hard to approximate, within the factor `C`, the distance from a 1-cochain of a finite graph with values in `Z/2` to the coboundaries, counted in edges. Proof: take the cochain that is 1 on every edge; the coboundary of the indicator function of a set `S` of vertices is 1 exactly on the edges between `S` and its complement, so the two
cochains differ exactly on the uncut edges.

**What it leaves open.** How the best factor grows with the number of vertices.
