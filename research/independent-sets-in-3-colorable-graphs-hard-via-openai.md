---
rg: 2
id: independent-sets-in-3-colorable-graphs-hard-via-openai
kind: route
title: "OpenAI: hardness of independent sets under the promise of three colours"
target: independent-sets-in-three-colorable-graphs-are-hard
requires: []
---
**By citation.** OpenAI, [*Hardness of finding large independent sets in three-colorable graphs*](https://github.com/openai/math/tree/main/preprints/Hardness-of-finding-large-independent-sets-in-three-colorable-graphs-September-24-2026), 24 September 2026.

- Theorem 1.1: "For every fixed real 0 < delta < 1/3, there is a deterministic polynomial-time algorithm" that maps each 3-CNF formula `phi` to a graph `G` such that "phi is satisfiable" implies "G is three-colorable", and "phi is unsatisfiable"
  implies that every independent set has fewer than `delta |V(G)|` vertices.
- Corollary 1.2: "For every fixed pair of integers 3 <= k <= c, it is NP-hard to distinguish k-colorable graphs from graphs that are not c-colorable."

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/106.md)): Theorem 1.1. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
