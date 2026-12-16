---
rg: 2
id: maximum-matching-in-almost-linear-time-via-openai
kind: route
title: "OpenAI: almost-linear-time maximum-cardinality matching in general graphs"
target: maximum-matching-in-almost-linear-time
requires: []
---

**By citation.** OpenAI, [*Almost-Linear-Time Maximum-Cardinality Matching in General Graphs*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Almost-Linear-Time-Maximum-Cardinality-Matching-in-Sparse-General-Graphs-September-24-2026/main.pdf), 24 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1, in part: "For every input graph `G = ([n], E)` with `m = |E|` and `p = n + m`, the algorithm halts on every computation path in at most `C p^{1+η(p)}` instructions. With probability at least `2/3` it outputs an explicit list of edges of a matching of size `ν(G)`." Here `η` tends to 0 and `ν(G)` is the size of a largest matching.

**Lean.** OpenAI's list names no Lean proof of this result (looked up on 2026-12-16).

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here. The statement of Corollary 10.1 was read as the introduction gives it.
