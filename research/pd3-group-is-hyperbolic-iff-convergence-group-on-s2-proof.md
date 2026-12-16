---
rg: 2
id: pd3-group-is-hyperbolic-iff-convergence-group-on-s2-proof
kind: route
title: The invariant class makes the action uniform, so the group is hyperbolic with boundary a 2-sphere, and Cannon's conjecture finishes
target: pd3-group-is-hyperbolic-iff-convergence-group-on-s2
requires:
  - convergence-actions-with-invariant-top-class-uniform
  - torsion-free-cannon-conjecture-holds
---

A Poincare duality group of dimension 3 over `Z` is torsion-free, has `cd = 3`, and is a Poincare duality group of dimension 3 over `F_2`.

**(i) => (ii).** The group acts on the sphere at infinity of hyperbolic 3-space as a convergence group.

**(i) => (iii).** That action is minimal, and `H^2(S^2; F_2) = F_2` is fixed.

**(ii) => (i), and part 2.** Let `Gamma` be torsion-free with `cd(Gamma)` finite, acting on `S^2` as a convergence group. By part 4 of
`convergence-actions-with-invariant-top-class-uniform` with `n = 3`, `cd(Gamma) <= 3`. If `cd(Gamma) = 3`, then `Gamma` is hyperbolic and `S^2` is
equivariantly homeomorphic to its boundary. By `torsion-free-cannon-conjecture-holds`, `Gamma` acts properly, freely and cocompactly on
hyperbolic 3-space. The sphere at infinity is also equivariantly homeomorphic to the boundary of `Gamma`. So the given action is
conjugate to the action at infinity of a cocompact discrete group of isometries.

**(iii) => (i).** A connected space with more than one point is infinite, so `B` has at least three points. By part 3 of
`convergence-actions-with-invariant-top-class-uniform` with `k = F_2`, `n = 3`, the group `Gamma` is hyperbolic: over `F_2` an
invariant line is a nonzero fixed vector, and by part 2 of that claim a finite nonzero `H^2(B; F_2)` is also enough. A torsion-free hyperbolic
Poincare duality group of dimension 3 over `Z` has boundary `S^2` (Bestvina--Mess, J. Amer. Math. Soc. 4 (1991), and Bestvina,
*Local homology properties of boundaries of groups*, Michigan Math. J. 43 (1996)). Apply `torsion-free-cannon-conjecture-holds`. QED
