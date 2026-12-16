---
rg: 2
id: graphs-decompose-into-linearly-many-cycles-via-openai
kind: route
title: "OpenAI: the Erdos-Gallai conjecture on decompositions into cycles and edges"
target: graphs-decompose-into-linearly-many-cycles
requires: []
---
**By citation.** OpenAI, [*A linear cycle-and-edge decomposition of every graph*](https://github.com/openai/math/tree/main/preprints/A-linear-cycle-and-edge-decomposition-of-every-graph-September-24-2026), 24 September 2026.

- Theorem 1.1: "There is an absolute constant C > 0 such that, for every finite simple undirected graph G with n vertices, E(G) has a
  partition into at most Cn parts, each of which is the edge set of a cycle or consists of a single edge."
- Corollary 1.2 has the statement for even degrees. It also has a sharper bound for graphs of this kind with many edges across every
  large cut.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/181.md)): Theorem 1.1; the corollary is not mentioned. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
