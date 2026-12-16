---
rg: 2
id: simple-titz-witzel-groups-contain-f2-x-f2
kind: claim
title: Radu's lattice, the Janzen-Wise lattice and all five simple Titz Mite-Witzel groups contain a direct product of two non-abelian free groups
distinct_from:
  sl3z-contains-f2-times-f2: that is about SL_3(Z); this is about lattices in products of two trees and simple lattices on exotic buildings.
artifacts:
  - research/artifacts/tree-lattices/f2f2_check.py
---

`F_2` is the free group of rank 2.

**Statement.**

1. Let `T_1`, `T_2` be locally finite trees with infinitely many ends, and let `Gamma <= Aut(T_1) x Aut(T_2)` be a discrete subgroup that acts cocompactly on `T_1 x T_2`. If the subgroup of the elements that act trivially on one of the two trees is infinite, then `Gamma` contains `F_2 x F_2`.
2. In Radu's lattice `< a,b,c,x,y,z | a^2,b^2,c^2,x^2,y^2,z^2, axax, ayay, azbz, bxbx, bycy, cxcz >` the subgroups `< (ab)^2, (ac)^2 >` and `< (xz)^2, y(xz)^2y >` are free of rank 2, commute elementwise and meet trivially.
3. In the Janzen--Wise lattice `< a,b,x,y | axay, ax^-1by^-1, ay^-1b^-1x^-1, bxb^-1y^-1 >` the same holds for `< a^2, (ab)^2 >` and `< x^3, y^3 >`.
4. Each of the five simple groups of Titz Mite and Witzel (`titz-witzel-simple-kazhdan-cat0-lattices-exist`) contains `F_2 x F_2`.

**Trust.** Items 1 to 3 are unconditional: the simply transitive actions used in items 2 and 3 can be read off the relators, since each of the 9 (or 16) corners occurs exactly once, so the links are `K_{3,3}` (or `K_{4,4}`) and the universal cover is a product of two trees. Item 4 rests on two preprints without a journal reference on arXiv: Titz Mite and Witzel, https://arxiv.org/abs/2509.05054v2, and, for the word "simple", Lecureux and Witzel, https://arxiv.org/abs/2605.06163. For `q = 3` it also uses that the finite residual has finite index, which the first
paper finds with a computer. For `q = 2` the same paper shows by a long machine calculation that `Gamma_1^2` is its own finite residual. The referee of this claim rebuilt the five complexes and confirmed the embeddings, but did not repeat these calculations.

**What does not follow.** Nothing is said about lattices in products of two trees for which both kernels are finite, and nothing about soficity or hyperlinearity.
