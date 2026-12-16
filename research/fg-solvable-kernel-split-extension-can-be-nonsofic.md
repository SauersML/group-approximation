---
rg: 2
id: fg-solvable-kernel-split-extension-can-be-nonsofic
kind: claim
title: A split extension with finitely generated solvable kernel and residually finite Kazhdan quotient can be nonsofic
distinct_from:
  sofic-semidirect-product-closure-fails: "There the amenable kernel is an infinite direct sum of copies of Z/2 and is not finitely generated; here the kernel is finitely generated and solvable, and the group is hyperlinear."
  fg-rf-kernel-split-extensions-preserve-soficity: "That is the positive theorem for residually finite kernels; this shows that residual finiteness of the kernel cannot be replaced by amenability or solvability."
  hyperlinear-nonsofic-group: "That asserts that some group is hyperlinear and nonsofic; this realizes such a group as a split extension with a finitely generated solvable kernel."
artifacts:
  - research/artifacts/approximation-permanence-table-2026-12-15.md
---

There are a finitely generated solvable group `N` of derived length 3, a finitely generated residually finite group `Q` with
property (T), and an action of `Q` on `N` by automorphisms, such that the semidirect product

```
G = N x| Q
```

is not sofic. Moreover `G` is finitely generated and hyperlinear. One can take `Q = SL_3(Z[1/2]) x SL_3(Z[1/2])`.

So soficity is not preserved by split extensions with finitely generated amenable kernel, even when the quotient is
residually finite.

**The derived length 3 is optimal.** If `N` is finitely generated and solvable of derived length at most 2, then `N` is
residually finite by a theorem of P. Hall, and every semidirect product of `N` with a sofic group is sofic by
`fg-rf-kernel-split-extensions-preserve-soficity`.

**What it rests on.** Nonsoficity comes from Burton--Juschenko, arXiv:2612.02968, an unrefereed preprint, through
`central-cyclic-quotient-can-destroy-soficity`. The construction of `N` is elementary.

**Hyperlinearity.** The group `G` is hyperlinear, so it says nothing about hyperlinearity. That is not preserved either, with a
finitely generated solvable kernel of derived length at most 4: `fg-solvable-kernel-split-extension-nonhyperlinear`. For derived
length 3 it is open here; what this case contains is in `dl-three-kernels-over-sp2gz-contain-deligne`, which also gives nonsofic examples with quotient `Sp(2g,Z)`, `g >= 5`, given Thom's preprint arXiv:2612.24298.

**Literature check, 2026-12-15.** No source stating this was found. Remark 7.1.9 of F. Berlai's thesis (Vienna 2016,
https://doi.org/10.25365/thesis.44537) calls it open whether every extension, split or not, with solvable kernel and sofic
quotient is sofic; it puts no finiteness condition on the kernel. Kun--Thom, arXiv:2608.06222, answer this negatively with
split extensions whose kernel is an infinite direct sum of copies of `Z/2`, which is not finitely generated.
