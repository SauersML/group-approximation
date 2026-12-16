---
rg: 2
id: randomized-logspace-equals-logspace
kind: claim
title: "Randomness with polynomial running time does not help in logarithmic space: L = RL = BPL (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Exact Derandomization of Logarithmic Space: L = RL = BPL*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Exact-Derandomization-of-Logarithmic-Space-L-equals-RL-equals-BPL-September-23-2026/paper.pdf), 23 September 2026, Theorems 1.1 and 1.2.

**Statement.** Let `L` be the class of problems that a deterministic machine decides with `O(log n)` cells of memory on inputs of length `n`. Let `BPL` be the class of problems that a machine with the same memory, polynomial running time and fair coins decides with error at most 1/3 on each input; for `RL` the error is
allowed only on inputs with the answer yes, with probability at most 1/2. Then `L = RL = BPL`.

More precisely, for each such machine with coins there is a deterministic algorithm that computes its probability of acceptance on an input of length `n` up to an error of `2^{-q}`, with `O(log n + q)` cells of memory.

**The question it answers.** Whether `L = BPL`. Known were Reingold's theorem on connectivity of undirected graphs, and simulations with more memory: `O(log^{3/2} n)` (Saks and Zhou), and `O(log^{3/2} n / (log log n)^{1/2})` (Hoza).

**What it gives us.** To put a problem into `L` it is enough to find a test with coins, polynomial running time and bounded error that needs only `O(log n)` cells. The coins are read once: the machine sees an old coin again only if it has written it down. No page of ours uses the theorem yet.
