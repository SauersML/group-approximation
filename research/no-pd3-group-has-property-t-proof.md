---
rg: 2
id: no-pd3-group-has-property-t-proof
kind: route
title: Hyperbolic groups act on hyperbolic 3-space by Cannon's conjecture, and the others act on an L^1-space made from their fillings
target: no-pd3-group-has-property-t
requires:
  - non-hyperbolic-pd3-groups-act-unboundedly-on-l1
  - torsion-free-cannon-conjecture-holds
---

**Part 1.** If `G` is not hyperbolic, this is `non-hyperbolic-pd3-groups-act-unboundedly-on-l1`.

Let `G` be hyperbolic. It is torsion-free, and its boundary is a 2-sphere (Bestvina--Mess, J. Amer. Math. Soc. 4 (1991); Bestvina, Michigan
Math. J. 43 (1996)). By `torsion-free-cannon-conjecture-holds` it acts properly and cocompactly on hyperbolic 3-space. The distance function of
hyperbolic space is conditionally of negative type (Faraut--Harzallah). So the distance from a base point to its image under `g` is an unbounded function
conditionally of negative type on `G`. It gives an affine isometric action on a Hilbert space with unbounded orbits, so `G` does not have
property (T). By Bader--Gelander--Monod, Invent. Math. 189 (2012), Corollary D, a countable group without property (T) has an isometric action on an
`L^1`-space without a fixed point, and by their Theorem A its orbits are unbounded.

**Part 2.** A Kahler group that is a Poincare duality group of dimension 3 has property (T). This is an unpublished result of Delzant, written up in
Biswas--Mj--Seshadri, and also follows from theorems of Kotschick and Reznikov. We quote it from arXiv:2512.24919, where Corollary 1 is
derived in the same way. So part 1 excludes Kahler groups. QED
