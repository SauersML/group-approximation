---
rg: 2
id: residually-solvable-kernels-over-defect-zero
kind: claim
title: "If N is free, or residually solvable, or finitely generated and residually finite, and G/N has tree defect zero, for example a one-relator group, then G is sofic"
distinct_from:
  amenable-kernels-keep-tree-defect-zero: that has amenable kernels and keeps defect zero; here the kernel is not amenable, and only soficity is kept.
  fg-nonhyperlinear-free-abelian-by-rf-kazhdan: that shows that a free kernel and a residually finite quotient are not enough; this says which quotients are good enough.
  fg-rf-kernel-split-extensions-preserve-soficity: that has finitely generated residually finite kernels in split extensions, over all sofic quotients; here the kernel can be free of infinite rank and nothing has to split, but the quotient has defect zero.
  amalgams-with-retract-kernels-are-sofic: that treats amalgams of groups with amenable quotients.
---

*Defect zero* is defined in `amenable-kernels-keep-tree-defect-zero`, with a list of groups that have it.

**Theorem.** Let `N` be a normal subgroup of the countable group `G` such that `G/N` has defect zero. Suppose that there are subgroups `N_1 > N_2 > ...` of `N`, normal in `G`, with trivial intersection, such that all `N/N_k` are amenable. Then `G` is sofic.

This applies if `N` is
- residually solvable, for example free of any rank, a free product of solvable groups, a surface group, or a right-angled Artin group;
- finitely generated and residually finite.

**Proof.** The group `N/N_k` is an amenable normal subgroup of `G/N_k`, and the quotient is `G/N`. By `amenable-kernels-keep-tree-defect-zero` `G/N_k` has defect zero, so it is sofic. Every finite subset of `G` embeds in some `G/N_k`. So `G` is sofic. If `N` is residually solvable, take the derived series. If `N` is finitely generated and residually finite, take for `N_k` the intersection of all subgroups of index at most `k` in `N`.

**What it means.**
- *Free by one-relator.* Every group with a free normal subgroup and a one-relator quotient is sofic, for free groups of any rank.
- *The quotient decides.* For quotients that are residually finite but have positive defect this can fail: Zeng (arXiv:2610.03424, Theorem 1.1) has groups with free kernel of infinite rank and residually finite quotient that are not even hyperlinear.
- *Defect zero itself is not kept.* The product of two free groups of rank two has a free kernel and a free quotient, and its defect is positive.
- *Torsion is harmless.* Let `G` have a presentation with relators `r^m`, where `m >= 1` may depend on `r`, and let `Q` be the group with the relators `r` instead. If the kernel of `G -> Q` is a free product of cyclic groups and `Q` has defect zero, then `G` is sofic. For an example see `a-three-relator-group-sofic-by-leading-edges`.

**What is known and what is added.** For free kernels of finite rank at least 2 soficity is known for every sofic quotient: such a kernel has trivial center, so `G` embeds in the product of `G/N` and the automorphism group of `N`, which is residually finite. For split extensions with finitely generated residually finite kernel it is a theorem of Arzhantseva and Gal (arXiv:1312.7682). So the new cases are kernels of infinite
rank, and finitely generated kernels with a center. The step here is short; all the work is in `amenable-kernels-keep-tree-defect-zero`, and in Son's theorem for one-relator quotients. We found no earlier source (searches of 2026-12-16, not exhaustive).

**Status.** Proved above and in `residually-solvable-kernels-over-defect-zero-proof`.
