---
rg: 2
id: maximum-matching-in-almost-linear-time
kind: claim
title: "A maximum matching of a simple graph with n vertices and m edges can be found by a randomized algorithm in (n + m)^(1 + o(1)) time (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Almost-Linear-Time Maximum-Cardinality Matching in General Graphs*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Almost-Linear-Time-Maximum-Cardinality-Matching-in-Sparse-General-Graphs-September-24-2026/main.pdf), 24 September 2026, Theorem 1.1.

**Statement.** There is one randomized algorithm that takes a simple undirected graph with `n >= 1` vertices and `m` edges, given by its adjacency lists, always stops after `(n + m)^{1 + o(1)}` steps, and with probability at least `2/3` returns the edges of a matching of the largest possible size. The steps are those of a machine that works with words of `O(log(n + 2))` bits and takes one step for each random bit.

**Prescribed degrees.** Corollary 10.1 of the paper: with the same time and probability one can decide whether a simple graph has a spanning subgraph with a given degree at every vertex, and find one if it exists. Before, an algorithm of Gabow gave time of order `n + n^{2/3} m` for this.

**The question it answers.** How fast maximum matchings can be found in graphs that need not be bipartite. For bipartite graphs almost linear time follows from the flow algorithms of Chen and coauthors and of van den Brand and coauthors. For general graphs the paper names time of order `m√n` (Micali and Vazirani), a slightly better bound for dense graphs (Goldberg and Karzanov), and the time of matrix multiplication (Mucha and Sankowski; Harvey).

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** An algorithm without random choices, and matchings of largest weight: the theorem is about a randomized algorithm and the number of edges.
