---
rg: 2
id: fg-solvable-kernel-split-extension-nonhyperlinear
kind: claim
title: A split extension of a residually finite Kazhdan group by a finitely generated solvable group need not be hyperlinear
distinct_from:
  fg-solvable-kernel-split-extension-can-be-nonsofic: "There the group is nonsofic but hyperlinear and the kernel has derived length 3; here the group is not hyperlinear and the kernel has derived length at most 4."
  hyperlinear-rf-gluing-permanence-fails: "There the kernel is an infinite direct sum of copies of Z/2, which is not finitely generated; here the kernel is finitely generated."
  fg-nonhyperlinear-free-abelian-by-rf-kazhdan: "There the kernel is free abelian of infinite rank; here it is finitely generated and solvable."
---
There are a finitely generated solvable group `N` of derived length at most 4, a finitely generated residually finite group `Q` with property (T), and an action of
`Q` on `N` by automorphisms, such that the finitely generated group `N x| Q` is not hyperlinear. In particular it is not sofic.

One can take `Q = EL_r(F_q[x_1^(+-1), ..., x_d^(+-1)]) x| SL_d(Z)` for any prime power `q` and any `r, d >= 3`.

So neither soficity nor hyperlinearity is preserved by split extensions with finitely generated amenable kernel, even when the quotient is residually finite.

**Comparison.** If the kernel is finitely generated and residually finite, both properties are preserved (`fg-rf-kernel-split-extensions-preserve-soficity`). By a theorem of P. Hall this covers finitely generated
solvable kernels of derived length at most 2. For derived length 3 soficity can fail (`fg-solvable-kernel-split-extension-can-be-nonsofic`). For hyperlinearity derived length 3 is open here; see `dl-three-kernels-over-sp2gz-contain-deligne`.

**What it rests on.** `kun-thom-wreath-family-is-not-hyperlinear`, which uses unrefereed work of 2026 by Alekseev, Kun, Liu and Thom (arXiv:2608.06222, arXiv:2609.27795,
arXiv:2609.37761). The rest is elementary. For soficity alone, Theorems A and E of Kun and Thom
(https://arxiv.org/abs/2608.06222) are enough.

**Literature check, 2026-12-15.** About fifteen web searches and main showed no source for this. The closest result is Theorem 1.1(iii) of K. Zeng (https://arxiv.org/abs/2610.03424), where the group is
finitely generated but the kernel is free abelian or free of infinite rank. Remark 7.1.9 of F. Berlai's thesis (Vienna 2016, https://doi.org/10.25365/thesis.44537) calls it open whether every extension with
solvable kernel and sofic quotient is sofic, with no finiteness condition on the kernel, and says that finite kernels are open too. The theorem of Kun and Thom answers the first question in the negative, with
kernels that are not finitely generated.
