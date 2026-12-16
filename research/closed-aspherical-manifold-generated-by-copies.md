---
rg: 2
id: closed-aspherical-manifold-generated-by-copies
kind: claim
title: "Every nontrivial group of type F has finitely many copies in the fundamental group of some closed aspherical manifold that together normally generate it"
distinct_from:
  hyperbolic-reflection-group-trick: there the group of the closed manifold retracts onto the given group, and the rest of it comes from a Coxeter group; here nothing is left when the copies of the given group are killed
---

A group is of type F if it is the fundamental group of a finite aspherical complex.

**Statement.** Let `H` be a nontrivial group of type F. There is a closed aspherical smooth manifold `P` and there are finitely many subgroups `H_1, ..., H_r` of `pi_1(P)`, each isomorphic to `H`, such that the smallest
normal subgroup of `pi_1(P)` that contains all of them is `pi_1(P)`. If `H` has a finite aspherical complex of dimension 2, then `P` can have any dimension `>= 6`.

**Status** (2026-12-16): read by two AI referees who did not write it, both "correct". The first read an earlier version, for PL manifolds. The second read the present smooth version in full, with special attention to the dimension and the group `H`, asphericity after gluing where the hypersurfaces meet, the lemma on the dying boundary circle, which actions `H` is known not to have, smoothness, and the wording of the question; the small repairs made after that were read once more by the second referee. No human expert has reviewed it, and it is not formalized.

**Dimension.** The dimension of `P` is `n + 2`, where `n >= 4` is the dimension of an orientable thickening of a finite aspherical complex for `H` with handles of index at most `n - 2`. For a complex of dimension 2 every `n >= 4` is possible. For a complex of dimension `d` every `n >= max(4, 2d + 1)` is possible.

Route: `closed-aspherical-manifold-generated-by-copies-pf`.

**Why this is useful.** If every homomorphism from `H` to groups of some kind is trivial, the same holds for `pi_1(P)`. So a property of this sort passes from complexes to closed manifolds. An application is
`closed-aspherical-manifold-no-hadamard-actions`.

**What was known.** The reflection group trick of M. Davis (Annals of Math. 117 (1983); *The geometry and topology of Coxeter groups*, Chapter 11) puts `H` in the group of a closed aspherical manifold that retracts onto `H`. In that
construction the quotient by all copies of `H` is a finite-index subgroup of an infinite right-angled Coxeter group. The proof here starts from Davis' manifold and kills this quotient by cutting out submanifolds of codimension 2 and gluing in aspherical pieces.
Surgery on tori in a product of two surfaces, which gives the basic piece, is a standard tool for small 4-manifolds (R. Fintushel, B. D. Park and R. Stern, *Reverse engineering small 4-manifolds*; S. Baldridge and P. Kirk). Aspherical homology 4-spheres, found by
J. Ratcliffe and S. Tschantz (arXiv:math/0312436), and aspherical 5-manifolds with perfect group (J. Hillman, arXiv:1305.3953) are earlier closed aspherical manifolds with perfect fundamental group.

**Searched** on 2026-12-16: this graph, the web and arXiv by web search. We found no earlier statement of this kind.
