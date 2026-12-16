---
rg: 2
id: polycyclic-frobenius-stable-iff-virtually-cyclic
kind: claim
title: A virtually polycyclic group is Frobenius stable if and only if it is virtually cyclic
distinct_from:
  bs12-has-no-fd-h2-but-is-not-frobenius-stable: BS(1,2) is not virtually polycyclic; the method is related.
  frobenius-stability-forces-degree-two-gap: that is the general necessary condition used here.
---
**Statement.** Let `Gamma` be a virtually polycyclic group. Then `Gamma` is Frobenius stable (stable for
finite-dimensional unitary almost representations in the unnormalized Frobenius norm) if and only if it
is virtually cyclic. Finite groups count as virtually cyclic.

**What was known.** For finitely generated nilpotent groups this is a theorem of F. Glebe, arXiv:2209.05425, for all
unnormalized Schatten norms with `1 < p <= infinity`. Glebe, arXiv:2312.01533, excludes stability for every finitely generated group
in which a cup product of two integral classes of degree one is not torsion; this covers some other polycyclic
groups, such as the product of `Z` with a lattice in Sol. For `Z^2 x| Z` with a hyperbolic matrix of determinant 1 there is an elementary
argument, pointed out by a referee: Voiculescu's pairs of matrices of odd size extend exactly over the stable letter.
Glebe, arXiv:2204.10354, treats polycyclic groups with a nontorsion class in `H^2(Gamma; Z)` in the operator norm.
An example that these results do not cover is `Z^3 x| Z` with the companion matrix of `x^3 - x - 1`, since
its second rational cohomology is zero.

**Idea.** By `frobenius-stability-forces-degree-two-gap` a stable group has a uniform bound for the first
coboundary map on all finite-dimensional unitary representations. We test it on representations made
from a finite orbit of characters. If an orbit stays close to the trivial character for a long time and moves away
from it at both ends, then the bound fails.

**Limits.** Only the Frobenius norm is treated, since the uniform bound is proved only there. Nothing is
claimed for other amenable groups. The proof is not explicit about the bad matrices.
We found no earlier statement of the full theorem in arXiv and web searches on 2026-12-15.
