---
rg: 2
id: auslander-conjecture-for-large-solvable-radical
kind: claim
title: The Auslander conjecture holds in every dimension when the solvable part misses at most five dimensions
---
**Statement.** Let `n >= 1`, and let `Γ` be a group of affine maps of `R^n` that acts properly discontinuously and with compact quotient. Suppose that `Γ` has a virtually solvable normal subgroup of Hirsch length at least `n - 5`. Then `Γ` is virtually polycyclic.

**In terms of the group alone.** If `Γ` has a virtually polycyclic normal subgroup `N` such that `Γ/N` is virtually torsion-free of virtual cohomological dimension at most `5`, then `Γ` satisfies the Auslander conjecture in every dimension `n`: either `Γ` is virtually polycyclic, or it has no proper cocompact affine action on any `R^n`.

**A picture.** Let `B` be a closed aspherical manifold of dimension at most `5` whose fundamental group is not virtually solvable, for example a closed hyperbolic surface or a closed hyperbolic 3-manifold. Let `M → B` be a fibre bundle whose fibre is a torus or, more generally, a closed aspherical manifold with virtually polycyclic fundamental group. Then `M` has no complete affine structure, whatever the dimension of the fibre is. For `dim B <= 3`, so for both examples, this already follows from the results of Dekimpe and Petrosyan in the table below. The range for which we found no proof in print is `dim B = 4, 5`, for example closed hyperbolic manifolds of these dimensions.

Completeness is needed. If `B` is a closed hyperbolic manifold of dimension `k`, then `B × S^1`, and so `B × T^l` for all `l >= 1`, does have an affine structure: `π_1(B)`, as a group of isometries of hyperbolic space in `O(k,1)`, together with the multiplication by `2` acts on the interior of the future light cone in `R^{k+1}` with quotient `B × S^1`.

**Known or announced before.** Let `h` be the largest Hirsch length of a virtually solvable normal subgroup of `Γ`.

| Case | Who | What is in print | Where |
|---|---|---|---|
| `n <= 6`, any `h` | Fried, Goldman (`n <= 3`); Tomanov (`n <= 5`); Abels, Margulis, Soifer (`n <= 6`) | statement and proof | references in [[auslander-conjecture-affine-crystallographic-groups]] |
| all `n`, `h >= n - 3` | follows from Dekimpe, Petrosyan | the two results that give it, with proofs; we did not find this statement itself | https://arxiv.org/abs/1007.2749, Lemma 2.9 and Theorem 3.7 |
| all `n`, `h = n - 4` | would follow from an announcement of Tomanov | the announcement without proof | https://arxiv.org/abs/1507.08179, p. 2 |
| all `n`, `h = n - 5` | would follow from a result that a survey credits to Tomanov | the credit without proof | https://arxiv.org/abs/2002.09520, p. 66 |

What this page adds is a proof for `h = n - 4` and `h = n - 5` when `n >= 7`, and the statement in terms of `h`. We found the latter nowhere (searches on 2026-12-16). For `h = n - 6` see [[auslander-conjecture-solvable-part-misses-six]].
