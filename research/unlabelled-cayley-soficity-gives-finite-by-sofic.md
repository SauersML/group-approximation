---
rg: 2
id: unlabelled-cayley-soficity-gives-finite-by-sofic
kind: claim
title: If one sofic unlabelled Cayley graph always forced a sofic group then every finitely generated finite-by-sofic group would be sofic
---

An unlabelled graph is *sofic* if it is a Benjamini--Schramm limit of finite graphs. All generating sets are finite. A finitely generated group is sofic exactly when one of its Cayley graphs *with labels* is a limit of finite labelled graphs. Consider the version without labels:

(U) If some Cayley graph of a finitely generated group `G`, as an unlabelled graph, is sofic, then `G` is sofic.

**Statement.** Let `N` be a finite normal subgroup of a finitely generated group `G` and `Q = G/N`. Then `G` and `Q x N` have isomorphic unlabelled Cayley graphs for suitable finite generating sets. Hence (U) implies: if `N` is finite and normal in the finitely generated group `G` and `G/N` is
sofic, then `G` is sofic.

**Status of (U).** (U) is false if Thom, https://arxiv.org/abs/2612.24298 (15 December 2026, not refereed), is right: he gives nonsofic central extensions of `Sp(2g,Z)` by `Z/m`, `g >= 5`, `m >= 3`. See `soficity-not-visible-in-unlabelled-cayley-graphs`.

(U) is Question 2 of Timar, *Approximating Cayley diagrams versus Cayley graphs*, https://arxiv.org/abs/1103.4968. He noted, crediting Elek, that a positive answer would make some infinite simple groups sofic: lattices of Burger--Mozes type can act simply transitively on the vertices of a product of two trees, a graph that is a limit of finite graphs, and some of them have a simple subgroup of index 4
(Caprace, https://arxiv.org/abs/1709.05949, Proposition 4.24, due to Radu). The simple group itself cannot have a product of two trees as a Cayley graph, since that graph is bipartite. If (U) fails, this gives no argument for the soficity of those groups. Timar's Theorem 3 shows that labels cannot always be found along a given approximating sequence.

**Where (U) holds.** It holds for every Cayley graph with no automorphisms besides translations; the argument is at the end of the proof file. By Leemann and de la Salle, https://arxiv.org/abs/2010.06020, Theorem 1.1, every finitely generated group that is not virtually abelian has a Cayley graph of finite degree with this property. So every finitely generated
nonsofic group has some unlabelled Cayley graph that is not a limit of finite graphs.

**What does not follow.** From "`G` is nonsofic" it does not follow that every unlabelled Cayley graph of `G` is nonsofic.
