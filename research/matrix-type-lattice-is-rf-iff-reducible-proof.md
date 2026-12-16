---
rg: 2
id: matrix-type-lattice-is-rf-iff-reducible-proof
kind: route
title: Both action kernels of a matrix-type lattice are nontrivial, so irreducibility excludes residual finiteness
target: matrix-type-lattice-is-rf-iff-reducible
requires:
  - matrix-type-bmw-lattices-are-sofic
  - caprace-tree-lattice-reducibility-and-rf
---

`T_i` is regular of degree `2|V_i| >= 4`, so it has infinitely many ends and no vertex of degree 1. `Gamma` acts simply transitively on the vertices of `T_1 x T_2`, so it is discrete and
cocompact.

*Irreducible implies not residually finite.* If `Gamma` is irreducible, both projections are non-discrete. By item 3 of `matrix-type-bmw-lattices-are-sofic` the subgroup `L_1` that acts trivially on
`T_2` is infinite, so the projection to `Aut(T_2)` is not injective. By item 2 of `caprace-tree-lattice-reducibility-and-rf`, `Gamma` is not residually finite.

*Reducible implies residually finite.* If `Gamma` is reducible, item 1 of `caprace-tree-lattice-reducibility-and-rf` gives a subgroup `K_1 x K_2` of finite index. `K_1 x 1` acts freely on
`V(T_1)`, because an element that fixes `t` also fixes `(t,x)` for every `x`, and it inverts no edge because `Gamma` preserves the directions of edges. So `K_1` is free, and so is `K_2`. A product of two free
groups is residually finite, and so is every group that contains it with finite index. QED
