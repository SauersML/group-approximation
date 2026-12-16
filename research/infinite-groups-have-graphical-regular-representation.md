---
rg: 2
id: infinite-groups-have-graphical-regular-representation
kind: claim
title: "Every infinite group outside two known families is the full automorphism group of one of its Cayley graphs (Sutherland)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Alex J. Sutherland, [*Watkins's conjecture holds for all infinite groups*](https://arxiv.org/abs/2610.01049), arXiv 2610.01049v4, 19 October 2026, Theorems A, B and C.

**Statement.** Let `G` be an infinite group of cardinality `κ`. Suppose that `G` is neither abelian with an element of order greater than 2 nor generalized dicyclic.
1. There is an undirected Cayley graph of `G` whose automorphisms are exactly the translations by elements of `G`. It can be taken connected.
2. There are `2^κ` pairwise nonisomorphic such graphs in which any two vertices have `κ` common neighbours.

For the excluded infinite groups the smallest possible index of the translations in the automorphism group of a connected Cayley graph is 2, or 8 if `G` is the product of the quaternion group of order 8 and a group in which every element has order at most 2.

**The question it answers.** The part of Watkins's conjecture on infinite groups. The paper does not change the list of finite exceptions. Leemann and de la Salle had settled the finitely generated infinite groups, with locally finite Cayley graphs. Leemann has announced a program on the countable case; the author calls it relevant overlapping work that has not been published as a complete proof.

**What it gives us.** For every infinite group outside the two families, countable or not, some unlabelled Cayley graph determines the group: it is the automorphism group of the graph. The graphs in part 2 have infinite degree. For locally finite graphs of finitely generated groups see `rigid-cayley-graph-is-approximable-iff-group-is-sofic` and the work of Leemann and de la Salle quoted there.
