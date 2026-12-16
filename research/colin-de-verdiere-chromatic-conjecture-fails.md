---
rg: 2
id: colin-de-verdiere-chromatic-conjecture-fails
kind: claim
title: "There are graphs of arbitrarily large order whose chromatic number is larger than their Colin de Verdière invariant plus one (OpenAI)"
distinct_from:
  hadwiger-conjecture-on-minors-fails: "that compares the chromatic number with the largest complete minor; this compares it with a spectral invariant that is at least as large as the order of that minor minus one."
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*A counterexample to the Colin de Verdière chromatic conjecture*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-counterexample-to-the-Colin-de-Verdiere-chromatic-conjecture-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** For a finite nonempty simple graph `G` consider the real symmetric matrices `M`, indexed by the vertices, with negative entries at the edges, zero at the pairs of different vertices that are not joined, and any diagonal, that have exactly one negative eigenvalue and the Strong Arnold Property. The Colin de Verdière invariant `μ(G)` is the largest dimension of the kernel of such an `M`.
There are graphs `G` with arbitrarily large number `n` of vertices, any three of which contain an edge, such that `μ(G) + 1 < n/2`. The chromatic number of such a graph is at least `n/2`.

**The question it answers.** The conjecture of Colin de Verdière that the chromatic number is at most `μ(G) + 1`. It holds if `μ(G) <= 4`, as the paper says.

**What it gives us.** These graphs refute Hadwiger's conjecture as well, since the largest complete minor has order at most `μ(G) + 1`. No page of ours uses the theorem yet.

**What it leaves open.** A small explicit graph of this kind.
