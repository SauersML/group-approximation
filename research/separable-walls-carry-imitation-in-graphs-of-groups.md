---
rg: 2
id: separable-walls-carry-imitation-in-graphs-of-groups
kind: claim
title: A graph of groups whose vertex groups fit into one residually finite, hyperlinear or sofic group with separable edge groups is again residually finite, hyperlinear or sofic
distinct_from:
  mf-graphs-of-groups-are-those-with-an-mf-house: that is for MF and needs no condition on the edge groups; this is for the other three properties, where the condition cannot be dropped.
  free-kernel-tree-actions-embed-in-free-generalized-wreath: that gives soficity when the coset actions of the edge groups are sofic; this is the elementary case of separable edge groups, for all three properties at once and without sofic actions.
  sofic-coset-action-makes-amalgam-double-sofic: that is one edge with equal vertex groups; this treats all graphs.
---

Let `(G_v, G_e)` be a connected countable graph of countable groups with injective edge maps, `G` its
fundamental group, and `f: G -> A` a homomorphism to a countable group that is injective on every vertex group.
Suppose that for every edge the group `f(G_e)` is *separable* in `A`: it is an intersection of subgroups of
finite index. (The two copies of `G_e` have conjugate images in `A`, so it does not matter which one is taken.)

**Theorem.** If `A` is residually finite, so is `G`. If `A` is hyperlinear, so is `G`. If `A` is sofic, so is `G`.

**The condition on the edges cannot be dropped**, for any of the three properties, even for one edge with
`G_v = A` at both ends and equal edge maps:

- `BS(1,2) *_Z BS(1,2)` with `BS(1,2) = <a, c | a^-1 c a = c^2>` and `Z = <c>` is not residually finite (Higman),
  and `BS(1,2)` is.
- The doubles of Kun and Thom are not sofic (`kt-pair-group-double-is-nonsofic`), and for `q = 2` not hyperlinear
  by work of Liu and Thom, preprints of 2026 (`kt-q2-double-is-not-hyperlinear`), and the vertex groups are residually finite.

**It is not necessary.** `BS(1,2)` itself is residually finite. As a graph of groups it has one vertex group
`<c>` and one loop with the edge groups `<c>` and `<c^2>`. No homomorphism `f` to any group that is injective on
`<c>` makes `f(<c^2>)` separable.

**A test.** If `g H g^-1` is a proper subgroup of `H` for some `g` in `A`, then `H` is not separable in `A`.

**Known before.** For finite graphs the theorem follows from Corollary 6.5 of Merladet Uriguen and Minasyan,
arXiv:2505.18054, which has the same hypothesis with an arbitrary group `A`: every hyperbolic element of `G`
survives in a finite quotient, and the elliptic elements survive in `A`. Their Theorem 1.5 is the same form for
the property (VRC). For residual finiteness of doubles the theorem is folklore. For sofic groups with one group
at all vertices and one edge group embedded in the same way everywhere see Gao, Kunnawalkam Elayavalli and Mj,
arXiv:2408.11724, under a weaker condition than separability; their Remark 1.5 announces different edge groups.
The sofic and hyperlinear cases also follow from Theorem 3.7 and Corollary 3.10 of Gao, Kunnawalkam Elayavalli
and Patchell, arXiv:2401.04945, with `free-kernel-tree-actions-embed-in-free-generalized-wreath`. What this page
adds is one short proof for the three properties together, for infinite graphs too.

Proof in `separable-walls-carry-imitation-proof`.
