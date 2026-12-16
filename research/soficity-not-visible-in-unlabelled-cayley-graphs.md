---
rg: 2
id: soficity-not-visible-in-unlabelled-cayley-graphs
kind: claim
title: A nonsofic group and a residually finite group can have the same unlabelled Cayley graph, so Timar's Question 2 has a negative answer
distinct_from:
  unlabelled-cayley-soficity-gives-finite-by-sofic: that is the unconditional implication; this combines it with a nonsofic group that has a finite central subgroup and residually finite quotient.
---

**Statement.** Let `g >= 5` and `m >= 3`. Let `E_g` be Deligne's central extension of `Sp(2g,Z)` by an infinite cyclic group `C` (the inverse image of `Sp(2g,Z)` in the universal cover of `Sp(2g,R)`), and

`G = E_g / mC`,  `G' = Sp(2g,Z) x Z/m`.

1. `G` and `G'` have finite generating sets for which the unlabelled Cayley graphs are isomorphic. `G` is nonsofic and `G'` is residually finite. Both are finitely presented and have property (T).
2. The unlabelled Cayley graph of `G` in item 1 is a Benjamini--Schramm limit of finite graphs, although `G` is nonsofic. So the answer to Question 2 of Timar, https://arxiv.org/abs/1103.4968, is no.
3. Soficity of finitely generated groups is not invariant under quasi-isometry, nor under measure equivalence, and it is not shared by all uniform lattices in a given locally compact group.

**Trust.** The nonsoficity of `G` is a result of Thom, https://arxiv.org/abs/2612.24298 (15 December 2026, not refereed), Remark after Corollary C. Everything else is elementary.

**What does not follow.** Some other unlabelled Cayley graph of `G` is *not* a limit of finite graphs: by Leemann and de la Salle, https://arxiv.org/abs/2010.06020, Theorem 1.1, `G` has a Cayley graph with only translations as automorphisms, and for such graphs labels can be recovered (last section of `unlabelled-cayley-soficity-gives-finite-by-sofic-proof`). So being a limit of finite graphs is a property of the unlabelled Cayley graph, not of the group.

**How far this is from print.** About five lines from Thom's preprint of 15 December 2026 (arXiv:2612.24298, the remark after Corollary C), on which everything here rests. That a central extension and the direct product can share an unlabelled Cayley graph is old. Thom's paper does not discuss unlabelled Cayley graphs or Timar's question. T. Gelander (arXiv:2610.08581) goes the opposite way: for a group that is not sofic he builds a graph that remembers the labels. No earlier statement of items 1 to 3 was found on 2026-12-15; this is not a priority claim.

**Next to it.** In some landscapes nobody is sofic, and every finitely generated group can be forced into all groups that look like some larger group: `every-fg-group-can-be-forced-into-a-qi-class`. A torsion-free pair at bounded distortion, only one of them sofic: `torsion-free-bilipschitz-pair-only-one-sofic`. In plain words: `notes/new-branches/blurred-glasses.md`.
