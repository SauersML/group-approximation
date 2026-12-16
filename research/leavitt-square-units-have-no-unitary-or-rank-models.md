---
rg: 2
id: leavitt-square-units-have-no-unitary-or-rank-models
kind: claim
title: "The unit group of L (x) L, L the binary Leavitt algebra over F_2, is an infinite simple Kazhdan group without nontrivial tracial matrix models, and is not linear sofic in characteristic zero"
distinct_from:
  leavitt-square-unit-group-is-fp-simple-and-acyclic: "that has finite presentation, simplicity and acyclicity; this adds property (T) and the absence of unitary and rank models"
  binary-leavitt-is-fp-simple-kazhdan-nonhyperlinear: "that is the unit group of L and rests on the internality theorem; this is the unit group of the tensor square and does not"
  binary-leavitt-units-not-char-zero-linear-sofic: "that is the same statement on rank models for the unit group of L, from the internality theorem"
  el-over-2v-group-ring-not-char-zero-linear-sofic: "that group is not simple; this one is, and it is finitely presented"
---

**ESTABLISHED, given the inputs named below,** by `leavitt-square-units-have-no-unitary-or-rank-models-proof`.

Let `L = L_(F_2)(1,2)` and `U = (L (x) L)^x`.

1. `U` is infinite, simple and finitely presented, it is integrally acyclic, and it has property (T).
2. `U` contains Brin's group `2V`.
3. Every homomorphism from `U` to the unitary group of a tracial ultraproduct of matrix algebras is trivial. So `U` is not hyperlinear.
4. `U` is not linear sofic over any field of characteristic zero.

**Why it is here.** The unit group of `L` itself is also finitely presented, simple and Kazhdan, and items 3 and 4 hold for it too, but there they rest on the internality theorem for commutants of Kazhdan groups (`kazhdan-commutants-are-internal`). For `U` they do not: they come from `2V`.

**What it rests on.**
- Finite presentation, simplicity and acyclicity: `leavitt-square-unit-group-is-fp-simple-and-acyclic`, which imports a preprint of Khanh, arXiv:2609.08428, and a theorem of Ara and Cortinas. Of these, item 3 uses only that `U` is simple, and items 2 and 4 use nothing.
- Property (T): `GL_4(L (x) L) = EL_4(L (x) L)`, from the same claim, and the theorem of Ershov and Jaikin-Zapirain, `elementary-groups-over-fg-rings-have-property-t`.
- Item 3: `brin-2v-is-fp-simple-with-trivial-tracial-models`. That `2V` has only trivial models is proved in Lean without assumptions (`GroupApproximation/TwoTapes/Solution.lean`); the step from `2V` to `U` is not.
- Item 4: that, and Elek's step from rank models to unitary models, `char-two-elementary-rank-models-give-unitary-models`, whose source is an unrefereed manuscript. This is not in Lean.

**Earlier work.** That `2V` embeds in the units of a tensor square of Leavitt algebras is essentially due to W. Dicks and C. Martinez-Perez, *Isomorphisms of Brin--Higman--Thompson groups*, https://arxiv.org/abs/1112.1606. We found no earlier statement of items 3 and 4 (searched 2026-12-15).

**Two supports.** `L (x) L` has a full one-sided defect, so items 3 and 4 also follow from the internality theorem with Thom, arXiv:2609.27795 (item 4 again with Elek's step), through `full-defect-rings-have-full-hyperlinear-radical` and `full-defect-el-groups-not-char-zero-linear-sofic`.

Whether `U` is isomorphic to `L^x` is not known here. So nothing follows for `L^x`.
