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

**Status of (U).** It is Question 2 of Timar, *Approximating Cayley diagrams versus Cayley graphs*, https://arxiv.org/abs/1103.4968, and no answer was found on 2026-12-15. A positive answer would make some infinite simple groups sofic whose soficity Timar, crediting Elek, describes as unknown (in 2011): lattices of Burger--Mozes type can act simply transitively on
the vertices of a product of two trees, a graph that is a limit of finite graphs, and some of them have a simple subgroup of index 4 (Caprace, https://arxiv.org/abs/1709.05949, Proposition 4.24, due to Radu). The simple group itself cannot have a product of two trees as a Cayley graph, since that graph is bipartite. Timar's Theorem 3 shows that labels cannot
always be found along a given approximating sequence.

The statement above adds extensions with finite kernel to what (U) would settle. Finite central extensions of Deligne type are of this kind; Gohla and Thom, https://arxiv.org/abs/2403.09582, Theorem 3.13 and Section 3.4, show for certain p-adic lattices that such an extension is nonsofic *if* the lattice is stable in finite actions.
A finitely generated nonsofic group `G` with a finite normal subgroup `N` and `G/N` sofic would refute (U). None was found in the literature.

**Where (U) holds.** It holds for every Cayley graph with no automorphisms besides translations; the argument is at the end of the proof file. By Leemann and de la Salle, https://arxiv.org/abs/2010.06020, Theorem 1.1, every finitely generated group that is not virtually abelian has a Cayley graph of finite degree with this property. So every finitely generated
nonsofic group has some unlabelled Cayley graph that is not a limit of finite graphs.

**What is not known to follow.** From "`G` is nonsofic" alone it is not known that every unlabelled Cayley graph of `G` is nonsofic.
