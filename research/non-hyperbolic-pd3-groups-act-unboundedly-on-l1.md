---
rg: 2
id: non-hyperbolic-pd3-groups-act-unboundedly-on-l1
kind: claim
title: A three-dimensional Poincare duality group that is not hyperbolic acts by affine isometries on an L^1-space with unbounded orbits
---

**Idea.** If a group is not hyperbolic, some loops need disproportionately large fillings. Rescale the best fillings to size one. Their
boundaries tend to zero, so in the limit they become a closed surface with coefficients in an `L^1`-space. It cannot be filled. In a
three-dimensional Poincare duality group a closed surface is dual to a one-cocycle, that is, to an action on the `L^1`-space without a fixed point.

An *`L^1`-space* is a Banach lattice whose norm is additive on positive elements. By Kakutani it is `L^1` of a measure space.

1. **Any group of type `FP_2`.** If `G` is not hyperbolic, there is an `L^1`-space `L` with a linear isometric action of `G` such that
   `H_2(G; L)` is nonzero. One can take an ultrapower of `l^1(G)`.
2. **Poincare duality groups.** If `G` is a Poincare duality group of dimension `n >= 2` over `Z` and is not hyperbolic, then `H^(n-2)(G; L_w)` is nonzero,
   where `L_w` is `L` twisted by the orientation character.
   - For `n = 2` this gives a nonzero invariant vector, so `G` is amenable.
   - For `n = 3` this gives an action of `G` on `L` by affine isometries with unbounded orbits.
3. **Consequences for `n = 3`.** `G` acts by affine isometries on a Hilbert space with unbounded orbits, so it does not have property (T).

**Literature.** C. G. Rudd, *Property (T) and Poincare duality in dimension three*, arXiv:2512.24919, proves that residually finite Poincare
duality groups of dimension 3 do not have property (T). The proof there goes through finite quotients and the expansion theorem of Bader and Sauer. The
use of `L^1`-coefficients, their ultrapowers and the fixed point theorem of Bader, Gelander and Monod in this setting comes from Bader and Sauer, and Rudd already derives
hyperbolicity from property (T) and duality for residually finite groups. Here the ultrapower is applied to the fillings in the group itself, so no finite quotients
are needed. The dichotomy for `n = 2` is due to Kielak and Kropholler, arXiv:2008.07812. We found no earlier source for the statement on groups that
are not residually finite (searches of 2026-12-16, not exhaustive).

**Status.** Proved in `non-hyperbolic-pd3-groups-act-unboundedly-on-l1-proof`.
