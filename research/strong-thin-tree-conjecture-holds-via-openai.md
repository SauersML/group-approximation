---
rg: 2
id: strong-thin-tree-conjecture-holds-via-openai
kind: route
title: "OpenAI: a k-edge-connected multigraph has a spanning tree with at most C/k of each cut"
target: strong-thin-tree-conjecture-holds
requires: []
---

**By citation.** OpenAI, [*The strong thin tree conjecture*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-strong-thin-tree-conjecture-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "There is a universal constant `C > 0` such that, for every integer `k ≥ 1`, every finite `k`-edge-connected undirected multigraph without loops and with at least two vertices has a spanning tree `T` satisfying `|δ_T(S)| ≤ (C/k) |δ_G(S)|` for every `∅ ≠ S ⊊ V`."

**A second paper.** A companion paper of the same day finds such a tree by a deterministic algorithm in polynomial time: OpenAI, [*A polynomial-time construction of strong thin trees*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-polynomial-time-construction-of-strong-thin-trees-September-23-2026/paper.pdf).

**Lean.** OpenAI's list of formal proofs names a Lean proof of this theorem, and of the algorithm in the companion paper, ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/174.md), statement file `StrongThinTree.lean`). We did not run it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
