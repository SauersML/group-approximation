---
rg: 2
id: planar-graph-metrics-embed-in-l1-via-openai
kind: route
title: "OpenAI: weighted planar graphs and graphs of bounded treewidth in L1"
target: planar-graph-metrics-embed-in-l1
requires: []
---

**By citation.** OpenAI, [*Planar Graph Metrics Embed into L1 with Constant Distortion*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Planar-Graph-Metrics-Embed-into-L1-with-Constant-Distortion-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "There is a finite universal constant `C ≥ 1` with the following property. For every finite connected planar graph `G = (V, E)` with strictly positive real edge lengths, there exist a measure space `(Ω, F, µ)` and a map `f : V → L_1(Ω, F, µ; R)` such that `d_G(x, y) ≤ ‖f(x) − f(y)‖_1 ≤ C d_G(x, y)` (`x, y ∈ V`)." This is part 1.

**The second part.** Part 2 is Theorem 1.1 of a companion paper of the same day: OpenAI, [*L1 Embeddings of Graphs of Bounded Treewidth*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/L1-Embeddings-of-Graphs-of-Bounded-Treewidth-September-23-2026/paper.pdf).

**Lean.** OpenAI's list of formal proofs names a Lean proof of both theorems ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/089.md), statement file `PlanarL1.lean`). We did not run it. The second theorem has its own statement file, `BoundedTreewidthL1.lean`.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statements of both theorems, with their definitions, in the papers themselves. The proofs were not read here.
