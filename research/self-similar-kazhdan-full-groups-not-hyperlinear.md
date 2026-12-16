---
rg: 2
id: self-similar-kazhdan-full-groups-not-hyperlinear
kind: claim
title: "A Kazhdan topological full group whose unit space splits into two pieces, each equivalent to the whole, is not hyperlinear"
distinct_from:
  branching-kazhdan-pairs-are-not-hyperlinear: "That is the criterion; this is its form for groups acting on a space, with rigid stabilizers."
  cuntz-stabilized-full-groups-contain-their-own-squares: "That gives the squares in full groups of the form G x R_2, with no property (T) and no approximation statement."
---

**1. Rigid stabilizers.** Let `G` act faithfully on a set `Ω`. For `U ⊆ Ω` let `G_U` be the group of elements that fix every
point outside `U`. Let `U, W ⊆ Ω` be disjoint. Suppose that

- there are disjoint `W_1, W_2 ⊆ U` and `x_1, x_2 in G` such that `x_i` exchanges `W` and `W_i` and fixes every point outside
  `W ∪ W_i`;
- there are `U_1 ⊆ W` and `y in G` such that `y` exchanges `U` and `U_1`;
- `G_U` and `G_W` are Kazhdan, and `G_U` is not abelian.

Then `G` is neither hyperlinear, nor sofic, nor MF, and every homomorphism of `G` to the unitary group of a tracial matrix
ultraproduct or of a norm corona of matrix algebras kills `[G_U,G_U]`.

**2. Full groups.** Let `𝒢` be an effective ample groupoid with compact totally disconnected Hausdorff unit space `Z ≠ ∅`, and let `F` be its topological full group.
Suppose that `Z = U ⊔ W` with `U, W` clopen, and that there are compact open bisections from `Z` onto `U` and from `Z` onto
`W`. If `F` is Kazhdan, then `F` is neither hyperlinear, nor sofic, nor MF, and every homomorphism as in part 1 kills
`[F_U,F_U] ≅ [F,F] ≠ 1`. If `[F,F]` is simple, every such homomorphism kills `[F,F]`.

Part 2 applies to `nV` for every `n ≥ 2`, once property (T) is known for it: see `higher-brin-groups-via-branching-pairs`.
The part on hyperlinearity rests on `kazhdan-commutants-are-internal`. In part 2 the ambient group is Kazhdan, as in the published criteria.
For `n = 1` every hypothesis except property (T) holds for Thompson's group `V`.
