---
rg: 2
id: pd3-group-is-hyperbolic-iff-convergence-group-on-s2
kind: claim
title: A three-dimensional Poincare duality group is a closed hyperbolic 3-manifold group exactly when it acts on the 2-sphere as a convergence group
---

A convergence group on a compact space is a group whose action on ordered triples of distinct points is properly discontinuous.

1. **Duality groups.** For a Poincare duality group `Gamma` of dimension 3 over `Z` the following are equivalent.
   - (i) `Gamma` is the fundamental group of a closed hyperbolic 3-manifold.
   - (ii) `Gamma` acts on `S^2` as a convergence group.
   - (iii) `Gamma` has a minimal convergence action on a connected compact metrizable space `B` with more than one point such that
     `H^i(B; F_2) = 0` for `i` different from `0, 2` and `H^2(B; F_2)` contains a nonzero `Gamma`-fixed element. The last condition holds
     if `H^2(B; F_2)` is finite and nonzero.
2. **All torsion-free groups.** Let `Gamma` be a torsion-free group of finite cohomological dimension acting on `S^2` as a
   convergence group. Then `cd(Gamma) <= 3`. If `cd(Gamma) = 3`, the action is topologically conjugate to the action of a
   cocompact discrete group of isometries of hyperbolic 3-space, orientation reversal allowed.

**Meaning.** Wall asked whether every Poincare duality group of dimension 3 is a 3-manifold group
(`every-pd3-group-is-a-3-manifold-group`). By part 1 the hyperbolic case needs only a minimal convergence action on a boundary with the right
global cohomology and a fixed class.
It does not have to be known that the group is hyperbolic, that the boundary is a sphere, or even that it is locally connected.

Part 2 is the torsion-free case of cohomological dimension 3 of a conjecture of Martin and Skora (*Group actions of the 2-sphere*, Amer. J. Math. 111
(1989), Conjecture 6.2): every convergence group on `S^2` is covered by a Kleinian group. In dimension at most 2 the
conjecture is not touched here. That case contains the actions of surface groups that come from Cannon--Thurston maps.

**Status.** Proved in `pd3-group-is-hyperbolic-iff-convergence-group-on-s2-proof` from
`convergence-actions-with-invariant-top-class-uniform` and `torsion-free-cannon-conjecture-holds`. Searches on 2026-12-16 found no earlier
source for this statement. They were not exhaustive.
