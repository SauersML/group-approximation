---
rg: 2
id: clique-free-graphs-large-independent-sets-via-openai
kind: route
title: "OpenAI: a logarithmic independence bound for clique-free graphs"
target: clique-free-graphs-have-large-independent-sets
requires: []
---
**By citation.** OpenAI, [*A logarithmic independence bound for clique-free graphs*](https://github.com/openai/math/tree/main/preprints/A-Logarithmic-Independence-Bound-for-Clique-Free-Graphs-September-25-2026), 25 September 2026, Theorem 1.1.

> For every integer r >= 4, there is a constant c_r > 0 such that every finite simple K_r-free graph G with n vertices and average degree d >= 2 satisfies

the bound of the target. "The constant is uniform in both the number of vertices and the average degree."

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/184.md)): the theorem. We did not run it.

**What we checked.** The statement, in the paper itself (PDF at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
