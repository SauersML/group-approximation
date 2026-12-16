---
rg: 2
id: ping-pong-tile-lemma
kind: claim
title: A finite set completed by ping-pong elements of a group action is a tile of the group
---
**Statement.** Let a group G act on a nonempty set Y. Let F ⊂ G be a finite set and let z_1, …, z_k, with k ≥ 2, be distinct elements of G outside F. Put T = F ∪ {z_1, …, z_k}. Suppose that there are subsets K_1, …, K_k and W_1, …, W_k of Y with the following properties. For t in T and an index i with t ≠ z_i call the set t⁻¹W_i a *piece with label* (t, i).

1. K_1 ∪ … ∪ K_k = Y, and z_iK_i ⊂ W_i for every i.
2. W_1, …, W_k are pairwise disjoint, and pieces whose labels have different first entries t are disjoint.
3. Every piece is contained in some K_j, and no K_j is contained in a piece.

Then T is a tile: G is a disjoint union of left translates cT.

**Meaning.** Fix a point y of Y and think of x⁻¹y as the direction in which the group element x sees y. If this direction lies in K_i, then x can be covered by the translate xz_i⁻¹T, and all other elements of this translate see y in one of the pieces. The piece tells which translate it was. So the possible translates form a forest, and a forest without cycles can be covered by taking every second generation.

**Used in** `extreme-boundary-actions-are-monotileable` and `euclidean-building-lattices-are-monotileable`. No topology, metric or amenability assumption enters here.
