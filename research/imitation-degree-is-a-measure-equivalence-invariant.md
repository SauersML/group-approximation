---
rg: 2
id: imitation-degree-is-a-measure-equivalence-invariant
kind: claim
title: "Measure equivalent groups have the same degree in the order of imitation"
refuted_by: [soficity-not-visible-in-unlabelled-cayley-graphs]
distinct_from:
  minimal-nonsofic-imitation-degree-exists: "That is about minimal degrees. This asks which equivalence of groups the degree respects."
---

**REFUTED** (2026-12-16), given Thom's preprint [arXiv:2612.24298v1](https://arxiv.org/abs/2612.24298). Sub-question of `minimal-nonsofic-imitation-degree-exists`, where the order `<=` and the share `c(G|H)` are defined.

**Exact statement.** If `G` and `H` are measure equivalent countable groups, then `G <= H` and `H <= G`.

**Why it is false.** `soficity-not-visible-in-unlabelled-cayley-graphs` gives two measure equivalent groups, Deligne's extension `G` of `Sp(2g,Z)` by `Z/m` and `H = Sp(2g,Z) x Z/m` (`g >= 5`, `m >= 3`). `G` is not sofic (Thom, Remark after Corollary C) and `H` is residually finite, so sofic. If `H` is sofic, then `G <= H` only if `G` is sofic (`imitation-order-carries-the-sofic-radical`, Theorem 1, item 3). So `G <= H` fails. The two groups also have a common Cayley graph without labels, are quasi-isometric and differ only by finite kernels, so the degree is not an invariant of any of these relations. (That the two are measure equivalent does not need Thom: they are uniform lattices in one locally compact group.)

**Finite kernels are not the only reason.** `G * Z` and `H * Z` have no finite normal subgroup other than 1. They have a common Cayley graph without labels (hang the common graph of `G` and `H` and lines together like a tree), so they are measure equivalent too. `G * Z` contains `G`, so it is not sofic; `H * Z` is residually finite.

**What stays true.** `G <= H` and `H <= G` if one of the two groups has finite index in the other (`imitation-order-carries-the-sofic-radical`).

**What stays open.** Is the degree an invariant of measure equivalence for torsion-free groups?
