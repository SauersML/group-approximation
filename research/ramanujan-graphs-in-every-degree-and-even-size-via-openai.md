---
rg: 2
id: ramanujan-graphs-in-every-degree-and-even-size-via-openai
kind: route
title: "OpenAI: non-bipartite Ramanujan graphs of every degree in polynomial time"
target: ramanujan-graphs-in-every-degree-and-even-size
requires: []
---

**By citation.** OpenAI, [*Deterministic nonbipartite Ramanujan graphs in every fixed degree*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Deterministic-nonbipartite-Ramanujan-graphs-in-every-fixed-degree-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "For every integer `d ≥ 3` there are constants `n_0(d)` and `k_d` and a deterministic algorithm with the following property. On input an even integer `n ≥ n_0(d)`, the algorithm outputs the adjacency list of a simple `d`-regular graph `G` on `n` vertices in `O_d(n^{k_d})` bit operations, and `−2√(d−1) < λ < 2√(d−1)` for every eigenvalue `λ` of `A_G|_{1^⊥}`. In particular, `G` is connected and nonbipartite."

**Lean.** OpenAI's list names no Lean proof of this result (looked up on 2026-12-16).

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
