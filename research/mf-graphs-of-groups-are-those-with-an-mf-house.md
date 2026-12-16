---
rg: 2
id: mf-graphs-of-groups-are-those-with-an-mf-house
kind: claim
title: The fundamental group of a graph of groups is MF exactly when it maps to an MF group injectively on every vertex group
distinct_from:
  mf-is-invariant-under-symmetric-doubling: that is the case of one edge with two equal vertex groups and equal edge maps; this treats every countable graph of countable groups, loops included, and uses that case as its analytic input.
  common-mf-envelope-fences-asymmetric-amalgams: that is the sufficient direction for one amalgam; this is an equivalence for all graphs of groups, where every edge identification may be a conjugation in the common group.
  free-generalized-wreath-over-residually-finite-group-is-mf: that needs a residually finite quotient and has a direct proof without C-star algebras; this allows any MF quotient and rests on Shulman's theorem.
  shulman-amalgam-mf-criterion: that is the corresponding equivalence for amalgams of C-star algebras (the same paper also treats central HNN extensions of C-star algebras); this is a statement about groups and about graphs with loops.
  graph-folds-over-surjunctive-groups-are-surjunctive: that is the same principle for surjunctive groups; this is the operator-norm statement.
---

Let `(G_v, G_e)` be a connected countable graph of countable groups with injective edge maps
`i_e^-: G_e -> G_(e-)` and `i_e^+: G_e -> G_(e+)`, and let `G` be its fundamental group. MF means that the
group embeds in the unitary group of `prod M_n / (+) M_n` (operator norm).

**Theorem.** The following are equivalent.

1. `G` is MF.
2. There are an MF group `A` and a homomorphism `G -> A` that is injective on every vertex group.
3. There are an MF group `A`, injective homomorphisms `j_v: G_v -> A`, and one element `w_e` of `A` for each
   edge, such that `j_(e-)(i_e^-(c)) = w_e j_(e+)(i_e^+(c)) w_e^-1` for all `c` in `G_e`.

We call `A` a *house*: every vertex group is a room in it, and every edge is a door that is opened by an
element of the house. Nothing is asked of the edge groups, and nothing is asked of the elements `w_e` along
closed paths of the graph.

**Corollary 1.** If a countable group acts on a tree without inversions, and a normal subgroup with MF quotient
acts freely, then the group is MF.

**Corollary 2.** For a tree of MF groups in which every edge group is a retract of both neighbouring vertex
groups, the fundamental group is MF.

**Trust.** The step from 2 to 1 rests on Theorem 10 of Shulman, arXiv:2603.13564 (a preprint of 2026): if `A` is a
separable MF C*-algebra and `C` a C*-subalgebra, then `A *_C A` is MF. Version 3 of the preprint draws the
conclusion for doubles of a group `G` only when `C*(G)` is MF; the argument for every MF group is in
`mf-symmetric-double-invariance-proof`. The theorem gives no statement about hyperlinear or sofic groups.

Proof in `mf-graphs-of-groups-one-house-proof`.
