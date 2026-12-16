---
rg: 2
id: perfect-matchings-can-be-counted-approximately
kind: claim
title: "The number of perfect matchings of any finite simple graph can be approximated within a factor 1 +- eps in randomized time polynomial in the input and 1/eps (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*A Fully Polynomial Randomized Approximation Scheme for Perfect Matchings in General Graphs*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-Fully-Polynomial-Randomized-Approximation-Scheme-for-Perfect-Matchings-in-General-Graphs-September-23-2026/main.pdf), 23 September 2026, Theorem 1.1.

**Statement.** There is one randomized algorithm that takes a finite simple graph `G` and rational numbers `0 < ε < 1`, `0 < δ < 1/2` and returns a rational number that, with probability at least `1 - δ`, lies between `(1 - ε) Z(G)` and `(1 + ε) Z(G)`, where `Z(G)` is the number of perfect matchings of `G`. If `Z(G) = 0`, it always returns 0. Its running time, in the worst case, is polynomial in the length of the input, `1/ε` and `log(1/δ)`.

**The question it answers.** A question of Jerrum and Sinclair. For bipartite graphs, where the number is a permanent, such an algorithm was known from Jerrum, Sinclair and Vigoda; for the number of all matchings of a graph, of every size, from Jerrum and Sinclair. Exact counting is #P-complete already for bipartite graphs (Valiant).

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** An algorithm without random choices: the theorem is about a randomized one.
