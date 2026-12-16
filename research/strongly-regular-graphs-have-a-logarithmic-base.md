---
rg: 2
id: strongly-regular-graphs-have-a-logarithmic-base
kind: claim
title: "Apart from known families, every strongly regular graph on n vertices has at most 2^(C (log n)^2) automorphisms (Dbouk, Germany, Mouawad and Najem)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Rana Dbouk, Joe Germany, Amer E. Mouawad and Sara Najem, [*Probing the symmetries of strongly regular graphs and a resolution of two conjectures of Babai*](https://arxiv.org/abs/2612.24914), arXiv 2612.24914v1, 15 December 2026, Theorem 1.1.

**Statement.** There is a constant `C` such that for every strongly regular graph `G` with `n` vertices, except disjoint unions of equal complete graphs, triangular graphs, square lattice graphs and the complements of these, some set of at most `C log_2(n)` vertices is fixed pointwise only by the trivial automorphism. So `G` has at most `2^(C (log_2 n)^2)` automorphisms. Both bounds are best possible up to the constant.

**The question it answers.** Two conjectures of Babai. Earlier bounds for the logarithm of the number of automorphisms were powers of `n` with exponents 1/2 (Babai), 1/3 (Spielman) and 9/37 (Chen, Sun and Teng), up to logarithms.

**What it gives us.** The paper also bounds the dimension of the Weisfeiler-Leman refinement that identifies such graphs by a multiple of `log n`. No page here uses it yet.
