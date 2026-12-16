---
rg: 2
id: fg-nonhyperlinear-free-abelian-by-rf-kazhdan
kind: claim
title: Split extensions of a residually finite Kazhdan group by a free abelian or free kernel can be finitely generated, torsion-free and nonhyperlinear (Zeng)
distinct_from:
  hyperlinear-rf-gluing-permanence-fails: "There the kernel is locally finite abelian, so the group has torsion; here the group is torsion-free and the kernel is free abelian or free, of infinite rank."
  fg-solvable-kernel-split-extension-can-be-nonsofic: "There the kernel is finitely generated and solvable and the group is hyperlinear; here the kernel is not finitely generated and the group is not hyperlinear."
---

There is a finitely generated, torsion-free, residually finite group `Gamma_0` with property (T), and there are finitely
generated torsion-free groups `E` and `Delta`, neither of them hyperlinear, with split exact sequences

```
1 -> A -> E -> Gamma_0 -> 1,        1 -> F_infinity -> Delta -> Gamma_0 -> 1,
```

where `A` is free abelian of countably infinite rank and `F_infinity` is free of countably infinite rank.

So neither soficity nor hyperlinearity is preserved by split extensions with free abelian or free kernel and residually finite
quotient, even among finitely generated torsion-free groups. The kernels are not finitely generated; for finitely generated
residually finite kernels both properties are preserved (`fg-rf-kernel-split-extensions-preserve-soficity`).

**Source.** Kai Zeng, *QWEP stability under twisted crossed products*, https://arxiv.org/abs/2610.03424, October 2026, an
unrefereed preprint, Theorem 1.1(iii).
