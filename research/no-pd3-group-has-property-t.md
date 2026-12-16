---
rg: 2
id: no-pd3-group-has-property-t
kind: claim
title: Every three-dimensional Poincare duality group acts by isometries on a Hilbert space with unbounded orbits, so none has property (T) and none is a Kahler group
---

Let `G` be a Poincare duality group of dimension 3 over `Z`. Neither finite presentation nor residual finiteness is assumed.

1. `G` acts by affine isometries on a Hilbert space, and on an `L^1`-space, with unbounded orbits. So `G` does not have property (T).
2. `G` is not the fundamental group of a compact Kahler manifold.

**Meaning.** This is a property that every Poincare duality group of dimension 3 shares with 3-manifold groups, for a reason that differs in the
two cases. If `G` is hyperbolic, it acts on hyperbolic 3-space, by Cannon's conjecture. If `G` is not hyperbolic, its own large fillings
provide the action.

**Literature.** For residually finite `G` both statements are due to C. G. Rudd, arXiv:2512.24919. For infinite fundamental groups of compact
3-manifolds the first is due to Fujiwara, together with geometrization. The restriction to residually finite groups is removed here. Duality is needed in the strong sense:
torsion-free subgroups of finite index in `SL_3(Z)` are duality groups of dimension 3 in the sense of Bieri and Eckmann, and they have property (T).

**Status.** Proved in `no-pd3-group-has-property-t-proof` from `non-hyperbolic-pd3-groups-act-unboundedly-on-l1` and
`torsion-free-cannon-conjecture-holds`.
