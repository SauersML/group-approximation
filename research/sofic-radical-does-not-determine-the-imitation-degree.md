---
rg: 2
id: sofic-radical-does-not-determine-the-imitation-degree
kind: claim
title: Two groups can have isomorphic sofic radicals although one cannot imitate the other, so the radical is not the only obstruction
distinct_from:
  imitation-order-carries-the-sofic-radical: that gives a necessary condition on the radicals for one group to imitate another; this shows that the condition is not sufficient.
  copies-of-a-hyperbolic-group-are-logarithmically-apart: that compares finite direct powers of D, where the radicals already decide; here the radicals are isomorphic and the obstruction comes from the action on the radical.
---

Notation as in `imitation-order-carries-the-sofic-radical`. Let `D` be a nontrivial torsion-free hyperbolic group without nontrivial sofic quotients (`copies-of-a-hyperbolic-group-are-logarithmically-apart`), and `Gamma < Q` the pair of Kun and Thom, arXiv:2608.06222, Theorem E (there `Q` is called `G`; see `lamp-degrees-are-ordered-by-divisibility`). Let

- `H` be the direct sum of countably many copies of `D`, and
- `E = D wr_(Q/Gamma) Q`, the lamp group with lamps `D`: finitely supported functions `Q/Gamma -> D`, extended by `Q`. It is finitely generated.

**Theorem.** Given the theorems of Kun and Thom and of Sandhu and Thom:

1. `Rad(E)` is the group of all lamp configurations. It is isomorphic to `H`, and `Rad(H) = H`. But `E` is not below `H`. So `H < E` strictly, although the two radicals are isomorphic.
2. Let `K = D x W_(Z/2)`, where `W_(Z/2)` is the lamp group with lamps `Z/2` over the same pair. Then `Rad(K)` contains a free group of rank 2, but `K * K` is not below `K`. So a radical without laws is not enough for a degree to be closed under free products.

**Meaning.** By `imitation-order-carries-the-sofic-radical` the labels must carry the radical of `G`. They must also carry the way in which `G` moves its radical around. In part 1 the labels have room for all lamps, but no model can keep track of which lamp is which.

**What is known.** The obstruction in part 1 is the one of Kun and Thom: they note after their Theorem A that the action of `Q` on `Q/Gamma` is not sofic in the sense of Gao, Kunnawalkam Elayavalli and Patchell, arXiv:2401.04945, Definition 2.1. We found neither part in print (seven web searches, 2026-12-16, listed in the review). This is not a claim of priority.
