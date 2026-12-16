---
rg: 2
id: planar-graph-metrics-embed-in-l1
kind: claim
title: "The metrics of planar graphs embed in L1 with one bound on the distortion, and so do those of graphs of bounded treewidth (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Planar Graph Metrics Embed into L1 with Constant Distortion*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Planar-Graph-Metrics-Embed-into-L1-with-Constant-Distortion-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `d_G` be the shortest path metric of a finite connected graph `G` with arbitrary positive edge lengths.

1. There is a constant `C` such that for every planar `G` there is a map `f` from the vertices to an `L^1`-space with `d_G(x, y) <= ||f(x) - f(y)||_1 <= C d_G(x, y)` for all `x, y`.
2. For every `k >= 2` there is a constant `C_k` with the same property for all `G` that have a tree decomposition with bags of at most `k` vertices.

**The question it answers.** Two cases of a conjecture of Gupta, Newman, Rabinovich and Sinclair, which asks for such a bound in every class of graphs that is closed under minors and does not contain all graphs. The best general bound for planar graphs with `n` vertices was of order `sqrt(log n)`
(Rao).

**What it gives us.** The bounds pass to infinite graphs. Let `G` be an infinite connected graph with all edges of length one, all of whose finite subgraphs are planar (or have tree decompositions with bags of at most `k` vertices). For a finite set `A` of vertices take a finite connected subgraph that contains a
shortest path between any two points of `A`; it induces the metric of `G` on `A`, so `A` embeds with distortion `C`. An ultraproduct of `L^1`-spaces is an `L^1`-space, so all of `G` embeds with distortion `C`. In particular every finitely generated group with a
planar Cayley graph has this Cayley graph in `L^1` with a distortion that does not depend on the group. (This remark is ours, not the paper's; for such groups embeddings with some constant can also be had from their structure.) Nothing is said here about equivariant maps.

**What it leaves open.** The conjecture for all classes of graphs closed under minors. Corollary 10.1 of the first paper combines the two parts for the almost-embeddable families with fixed parameters; the paper names closure under clique sums as the step that is missing.
