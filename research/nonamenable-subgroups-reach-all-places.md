---
rg: 2
id: nonamenable-subgroups-reach-all-places
kind: claim
title: "If a group is heard exactly by finite permutations, then each nonamenable subgroup acts with one orbit on all late sets; so nonamenable groups with only nilpotent finite quotients are not heard"
distinct_from:
  finitely-many-good-norms-can-hide-a-small-network: "That builds large sets over a small one that are good for finitely many norms. Here a small set lies under each finite set with one orbit and more than one point, and all norms are asked for."
---

For an action of a group `G` on a finite set `X`, `|z|_X` is the norm of `z` in `C[G]` on the functions on `X` with sum 0, and `|z|_G` is the norm on `l^2(G)`. A countable group `G` is *heard by finite permutations* if there are finite `G`-sets `X_n` with `|z|_{X_n} -> |z|_G` for all `z` in `C[G]` (in the literature: PPermF or PPF).

**Theorem.** Let `G` be heard by the finite sets `X_n`, and let `K` be a nonamenable subgroup.

1. For all large `n` the group `K` has only one orbit on `X_n`. So `|X_n|` is the index of a subgroup of `K`, for each nonamenable subgroup `K` of `G` and all large `n`.
2. Not all finite quotients of `K` are nilpotent.

**Consequence for free products.** Suppose that `G * H` is heard and that `G` and `H` are not amenable. Then `G` and `H` are heard by sets with *the same* numbers of points, and on these sets `G` and `H` have one orbit each. This holds for all large `n`. For example, if `(F x Z/2) * (F x Z/3)` is heard, with a free group `F` of rank 2, then these numbers are divisible by 6. Whether it is heard we do not know.

**Example for 2.** M. Ershov (Duke Mathematical Journal 145, 2008) constructed finitely generated, residually finite, nonamenable torsion groups in which the order of each element is a power of a prime `p`. All their finite quotients are `p`-groups, so they are nilpotent. By 2 these groups are not heard by finite permutations, though they are residually finite. No group that contains one of them is heard either. Whether they are heard by unitary matrices we do not know.

**The idea.** A finite set with more than one point on which a finite `p`-group acts with one orbit always lies over a set with `p` points. For a finitely generated group there are only finitely many such small sets, so one of them lies under infinitely many of the large sets, and it is heard forever. The proof uses the commutator subgroup instead, so it needs no finite generation.

**Known before.** Part 1 for the direct factors of `F x F x F` is the first step in M. Magee's proof that this group is not heard (arXiv:2503.21619, Proposition 2.7); the argument is the same. We found no statement of part 2 (two short searches on 16 December 2026); it is easy, and experts may well know it.

**Status.** Proof in `nonamenable-subgroups-reach-all-places-proof`. Ershov's theorem is quoted. One independent AI reader followed every step and found the theorem and the proof correct after small repairs ([review](../research-reviews/nonamenable-subgroups-reach-all-places-proof.md)); the repaired text was not read again. No human expert has checked it.
