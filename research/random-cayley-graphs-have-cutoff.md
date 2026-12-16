---
rg: 2
id: random-cayley-graphs-have-cutoff
kind: claim
title: "Random walks on Cayley graphs of finite groups with k random generators have cutoff when k ≥ 2^14 log n and log k = o(log n) (Zhu)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Haoran Zhu, [*Cutoff for random Cayley graphs of finite groups*](https://arxiv.org/abs/2610.41347), arXiv 2610.41347v2, 2 November 2026, Theorem 1.2.

**Statement.** Let `G` run through finite groups whose order `n` tends to infinity, and let `k = k(G)` satisfy `k ≥ 2^14 log n` and `log k / log n → 0`. Choose `k` elements of `G` independently and uniformly at random. With probability tending to one the random walk on the Cayley graph of these elements exhibits cutoff, for the undirected and the directed graph and in discrete and continuous time. The cutoff time is the first time at which the expected entropy of the walk is at least `log n - 2 (log n)^(2/3)`.

**The question it answers.** A conjecture of Aldous and Diaconis from 1985, for `k / log n → ∞`. For all groups it was known when `log k / log log n → ∞`; for smaller `k` it was known for abelian groups and for some families close to them. Their further suggestion that the cutoff time depends only on `n` and `k` is false by earlier work of Hermon and Olesker-Taylor.

**What it gives us.** No page here uses it yet.
