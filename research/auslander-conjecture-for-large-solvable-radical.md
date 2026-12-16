---
rg: 2
id: auslander-conjecture-for-large-solvable-radical
kind: claim
title: The Auslander conjecture holds in every dimension when the solvable part misses at most five dimensions
---
**Statement.** Let `n >= 1`, and let `Γ` be a group of affine maps of `R^n` that acts properly discontinuously and with compact quotient. Suppose that `Γ` has a virtually solvable normal subgroup of Hirsch length at least `n - 5`. Then `Γ` is virtually polycyclic.

**In terms of the group alone.** If `Γ` has a virtually polycyclic normal subgroup `N` such that `Γ/N` is virtually torsion-free of virtual cohomological dimension at most `5`, then `Γ` satisfies the Auslander conjecture in every dimension `n`: either `Γ` is virtually polycyclic, or it has no proper cocompact affine action on any `R^n`.

**A picture.** Let `B` be a closed aspherical manifold of dimension at most `5` whose fundamental group is not virtually solvable, for example a closed hyperbolic surface or a closed hyperbolic 3-manifold. Let `M → B` be a fibre bundle whose fibre is a torus or, more generally, a closed aspherical manifold with virtually polycyclic fundamental group. Then `M` has no complete affine structure, whatever the dimension of the fibre is.

Completeness is needed. If `B` is a closed hyperbolic manifold of dimension `k`, then `B × S^1`, and so `B × T^l` for all `l >= 1`, does have an affine structure: `π_1(B)`, as a group of isometries of hyperbolic space in `O(k,1)`, together with the multiplication by `2` acts on the interior of the future light cone in `R^{k+1}` with quotient `B × S^1`.

**What was known.** For `n <= 6` everything is contained in the theorem of Abels, Margulis and Soifer. For all `n` and Hirsch length at least `n - 3` the statement follows from Lemma 2.9 and Theorem 3.7 of Dekimpe and Petrosyan, https://arxiv.org/abs/1007.2749, although we did not see it stated. For `n - 4` it would follow in the same way from a result announced by Tomanov, https://arxiv.org/abs/1507.08179, and for `n - 5` from a statement that a survey, https://arxiv.org/abs/2002.09520, p. 66, attributes to Tomanov. We found no proof of either in print, and no earlier statement of this corollary (searches on 2026-12-16).
