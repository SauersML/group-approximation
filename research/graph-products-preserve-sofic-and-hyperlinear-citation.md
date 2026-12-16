---
rg: 2
id: graph-products-preserve-sofic-and-hyperlinear-citation
kind: route
title: Ciobanu--Holt--Rees for sofic groups; Caspers for II_1 factors, applied after enlarging each vertex group to an ICC group
target: graph-products-preserve-sofic-and-hyperlinear
requires:
  - hyperlinear-groups-closed-under-free-products
---

**By citation, with a short bridge for part 2.** Checked 2026-12-15.

**Part 1.** Laura Ciobanu, Derek F. Holt and Sarah Rees, *Sofic groups: graph products and graphs of groups*, Pacific J. Math.
271 (2014), 53--64, https://arxiv.org/abs/1212.2739.

> **Theorem 1.1.** A graph product of sofic groups is sofic.

**Part 2.** Martijn Caspers, *Connes embeddability of graph products*, Infin. Dimens. Anal. Quantum Probab. Relat. Top. 19
(2016), https://arxiv.org/abs/1506.01873.

> **Theorem 3.4.** Let `Gamma` be a countable simplicial graph. For every `v` in `V Gamma` let `M_v` be a II_1 factor with normal
> faithful tracial state `tau_v`. The graph product `M_Gamma` is Connes embeddable if and only if for every `v` in `V Gamma`,
> `M_v` is Connes embeddable.

The introduction of that paper notes that if each `M_v` is the group von Neumann algebra of `G_v`, then `M_Gamma` is the group von
Neumann algebra of the graph product.

The statement for groups is Theorem 6.13 of Vadim Alekseev and Henry Bradford, *Sofic actions, halo products, and metric
approximations of groups*, https://arxiv.org/abs/2601.18742, which quotes Caspers:

> **Theorem 6.13.** The graph product of hyperlinear groups is hyperlinear.

Their proof applies Theorem 3.4 to group von Neumann algebras that need not be II_1 factors; the bridge below supplies that step.

*Bridge from Theorem 3.4 to groups.* Let the `G_v` be hyperlinear. Vertices with trivial group can be deleted
without changing `G_X`, so assume that all `G_v` are nontrivial. Put `H_v = G_v * F_2`. A free product of hyperlinear groups is
hyperlinear (`hyperlinear-groups-closed-under-free-products`), so `H_v` is hyperlinear. A free product of two nontrivial groups that are not both of order
2 has infinite conjugacy classes, so `L(H_v)` is a II_1 factor, and it is Connes embeddable. By Theorem 3.4 the algebra
`L(H_X)` of the graph product `H_X` of the `H_v` is Connes embeddable, so `H_X` is hyperlinear.

The inclusions `G_v -> H_v` induce a homomorphism `G_X -> H_X`. The retractions `H_v -> G_v` that kill `F_2` induce a homomorphism
`H_X -> G_X`, and the composite `G_X -> H_X -> G_X` is the identity on each `G_v`, hence the identity. So `G_X` embeds in `H_X`.
Subgroups of hyperlinear groups are hyperlinear. So `G_X` is hyperlinear.
