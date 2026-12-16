---
rg: 2
id: deligne-drinfeld-conjecture-holds
kind: claim
title: "The rational Grothendieck--Teichmüller Lie algebra is free on one generator in each odd weight 3, 5, 7, ... (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*The Deligne–Drinfeld conjecture*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Deligne-Drinfeld-conjecture-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `W` be the space of all Lie polynomials `ψ(x, y)` over `Q` that are antisymmetric, satisfy the three-term relation `ψ(x, y) + ψ(y, -x-y) + ψ(-x-y, x) = 0`, and satisfy the pentagon equation in the infinitesimal pure braid Lie algebra on four strands. It is graded by weight, the number of letters, and carries the Ihara bracket. Then
there are elements `σ_3, σ_5, σ_7, ...` of `W`, with `σ_j` of weight `j`, such that `W` is the free Lie algebra on them. The Lie algebra `grt_1` is the completion of `W` by weight.

**The question it answers.** The Deligne--Drinfeld conjecture. That `W` contains such a free Lie algebra was known (Brown); that there is nothing else was known up to weight 29 (Naef and Willwacher).

**What it gives us.** For graphs: by Willwacher's theorem, as the paper notes, the degree zero cohomology of Kontsevich's graph complex `GC_2` is the completed free Lie algebra on generators in weights 3, 5, 7, ...

For mapping class groups: Chan, Galatius and Payne ([arXiv:1805.10186](https://arxiv.org/abs/1805.10186), Theorems 1.2 and 1.3 and the text after them) show that the top weight part of `H^{4g-6}(M_g; Q)`, which is the rational cohomology of the mapping class group of genus `g`, is dual to the part of weight `g` of this Lie algebra; the genus of a graph corresponds to the weight. So its dimension is now known
for every `g >= 2`: it is the dimension of the weight `g` part of the free Lie algebra on generators of weights 3, 5, 7, ... Before, this was a lower bound, with equality known for `g <= 29`. The remaining, lower weights of `H^{4g-6}` are not reached.

**What it leaves open.** The other degrees of the cohomology of the graph complex. The generators `σ_j` are not canonical.
