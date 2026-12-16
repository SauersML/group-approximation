---
rg: 2
id: amenable-mod-kernel-lattices-almost-cover-products
kind: claim
title: "If the group of a finite square complex over a product of two regular trees is amenable modulo the two kernels, then the complex has almost common finite covers with every product of two graphs of the same degrees"
distinct_from:
  amenable-modulo-kernels-tree-lattices-are-sofic: that gives soficity of the group under the same hypothesis; this gives a stronger geometric statement, from which soficity follows.
  nine-square-complexes-almost-share-a-finite-cover: that is one example with explicit formulas.
---

**Statement.** Let `d, e >= 3`, let `T_d`, `T_e` be regular trees, and let `X` be a finite connected square complex with universal cover `T_d x T_e`. Let `Gamma = pi_1(X)`, let `Gamma_0` be the subgroup of index at most 2 that preserves the two factors, and let `L_1`, `L_2` be the subgroups of `Gamma_0` that act trivially on
`T_e` and on `T_d`. Suppose that `Gamma_0/(L_1 x L_2)` is amenable. Then:

1. `X ~ P x Q` for all finite connected graphs `P`, `Q` in which every vertex has degree `d` and `e`, where `~` is the relation of `almost-common-covers-transfer-soficity`.
2. Any two such complexes `X` for the same `d` and `e` have almost common finite covers.
3. If `Gamma_0` is irreducible, that is, no subgroup of finite index is a product of a group acting on `T_d` and a group acting on `T_e`, then `X` and `P x Q` have no common finite cover.

**Examples for item 3.** The irreducible lattices of matrix type (`matrix-type-bmw-lattices-are-sofic`, item 3), among them many of the fractal anti-tori of Caprace and Vast, https://arxiv.org/abs/2606.03616, and the lattices of Theorem 6.1 of their paper https://arxiv.org/abs/2607.14856 that act on a product of two trees.

**The idea.** Divide the product of trees by the two kernels only. What one gets is an honest product of two infinite graphs, and it covers `X`. The group that is left over is amenable, so one can cut out finite pieces with little boundary. A piece of a product of graphs still maps to `P x Q`.

**Limit.** For a simple group both kernels are trivial, and the group is not amenable. So this says nothing about the lattices of Burger and Mozes.
