---
rg: 2
id: pdn-groups-have-zero-first-l2-betti-number
kind: claim
title: Poincare duality groups of dimension at least 3 have first L2-Betti number zero, also when they are not finitely presented
---

Let `G` be a Poincare duality group over `Z` of dimension `n >= 3`. Then the first L2-Betti number of `G` is `0`.

More generally, let `G` be a torsion-free group of type `FP_2` over `Z` with one end, with `H^2(G; F_2 G) = 0`, and without a nontrivial splitting over an infinite cyclic
subgroup. Then the first L2-Betti number of `G` is `0`.

**What is new and what is not.** The theorem and its method are OpenAI's: *The Singer conjecture in dimension four*
(`singer-conjecture-in-dimension-four`). For *finitely presented* groups both statements are in the preprint hexagon:2611.01043v1 (25 November 2026, written by AI
systems, not refereed), Theorems B and C. It says that Sections 3 to 10 of OpenAI's paper use the dimension only through the
properties listed above. It leaves open "whether Theorem B holds for PD(n) groups that are not finitely presented" (Section 7, item 4). Only this last step is
done here, in `pdn-groups-have-zero-first-l2-betti-number-proof`. Such groups exist in every dimension `n >= 4` (M. W. Davis, *The cohomology of a Coxeter group with group ring coefficients*,
Duke Math. J. 91 (1998)). In dimension 3 we know of none.

**Consequences.**
- *Dimension 3.* All L2-Betti numbers of a Poincare duality group of dimension 3 are `0`, by duality. With the fibring theorem of Fisher, Italiano and Kielak this gives a second proof
  that every virtually RFRS group of this kind is a 3-manifold group. The proof in `virtually-rfrs-pd3-groups-are-3-manifold-groups` does not need the theorem here.
- *Dimension 4.* The L2-Betti numbers of a Poincare duality group of dimension 4 vanish outside degree 2. If the group has a finite
  resolution by finitely generated free modules, then its Euler characteristic is `b_2^(2) >= 0`, with no assumption of finite presentation.

**Status, 2026-12-16.** It rests on OpenAI's proof, on the reading of that proof in hexagon:2611.01043, and on `fp2-groups-acting-on-dendrites-split`. We found no earlier
version without finite presentation (one web search on 2026-12-16, read in excerpts only).
