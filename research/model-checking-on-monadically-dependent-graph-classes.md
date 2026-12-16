---
rg: 2
id: model-checking-on-monadically-dependent-graph-classes
kind: claim
title: "First-order sentences can be decided in time O(n^(3+ε)) on every monadically dependent class of graphs (Dreier, Mählmann and Toruńczyk)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Jan Dreier, Nikolas Mählmann and Szymon Toruńczyk, [*First-order model checking on monadically dependent graph classes*](https://arxiv.org/abs/2611.08143), arXiv 2611.08143v1, 5 November 2026, Theorem 1.1; Jan Dreier, Nikolas Mählmann, Michał Pilipczuk and Szymon Toruńczyk, [*Monadically dependent graph classes have almost bounded merge-width*](https://arxiv.org/abs/2611.06804), arXiv 2611.06804v1, 4 November 2026, Theorem 1.1.

**Statement.** A class of graphs is monadically dependent if no single first-order formula encodes all graphs in vertex-colored graphs from the class.
1. (First paper.) One algorithm takes a graph `G` and a first-order sentence `φ` and decides whether `φ` holds in `G`. For every monadically dependent class `C`, every `φ` and every `ε > 0` its running time on graphs from `C` with `n` vertices is at most a constant times `n^(3+ε)`.
2. (Second paper.) For every `r` the radius-`r` merge-width of the graphs with `n` vertices in such a class is bounded by a subpolynomial function of `n`.

**The question it answers.** The open half of the model checking conjecture for classes closed under induced subgraphs. By an earlier paper of Dreier, Mählmann and Toruńczyk the problem is AW[*]-hard on every such class that is not monadically dependent. So, unless FPT = AW[*], the classes closed under induced subgraphs with fixed-parameter tractable first-order model checking are exactly the monadically dependent ones. Part 2 confirms a conjecture of Dreier and Toruńczyk.

**What it gives us.** No page here uses it yet.
