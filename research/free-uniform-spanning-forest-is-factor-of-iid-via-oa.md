---
rg: 2
id: free-uniform-spanning-forest-is-factor-of-iid-via-oa
kind: route
title: "OpenAI: one measurable rule samples the free uniform spanning forest on every infinite graph"
target: free-uniform-spanning-forest-is-factor-of-iid
requires: []
---
**By citation.** OpenAI, [*The free uniform spanning forest is a factor of IID*](https://github.com/openai/math/tree/main/preprints/The-free-uniform-spanning-forest-is-a-factor-of-IID-September-25-2026), 25 September 2026.

- Theorem 1.1 and Corollary 1.2 are part 1. The class of graphs is: infinite, connected, locally finite, simple, undirected,
  unweighted.
- Theorem 1.3 is part 2: "Let Gamma be a countable group and let nu be a strongly Rayleigh probability law on {0,1}^Gamma
  invariant under every tau_g. There is a Borel map ..." from uniform labels to subsets, equivariant, with image law `nu`.
- Corollary 1.4 is part 3.

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/231.md)): the forest on all these graphs, and the statements for strongly Rayleigh and determinantal laws on countable groups. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
