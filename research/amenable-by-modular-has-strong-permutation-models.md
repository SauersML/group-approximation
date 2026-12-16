---
rg: 2
id: amenable-by-modular-has-strong-permutation-models
kind: claim
title: "If N is a finitely generated amenable residually finite normal subgroup of G and G/N is PSL_2(Z), then G has strongly convergent permutation representations; for example SL_2(Z), the braid group on 3 strands, PSL_2(Z) x K, and Z^2 x| SL_2(Z)"
distinct_from:
  free-times-finite-has-strong-permutation-models: "There the quotient is a free group and the extension splits. Here the quotient has torsion and the extension need not split. This claim uses that one."
  affine-sl2z-purely-matricial-field: "That gives unitary matrices for Z^2 x| SL_2(Z). This gives permutations, for a larger class of groups."
---

**Theorem.** Let `M = PSL_2(Z)`, and let `G` be a group with a normal subgroup `N` such that `G/N` is isomorphic to `M`.

1. If `N` is finitely generated, amenable and residually finite, then `G` is purely permutation field (PPermF, PPF): it has homomorphisms to finite permutation groups such that, on the functions with sum 0, all norms of group ring elements converge to the norms in the regular representation.
2. The same holds for `G = A wr M` with `A` finite abelian.
3. In 1 and 2 one may replace `M` by any nonamenable free product of finitely many copies of `Z`, `Z/2` and `Z/3`. These are the finitely generated nonamenable subgroups of `M`.

**Examples.** `SL_2(Z)`; `PSL_2(Z) x K` for finite `K`; the braid group on 3 strands (`N` is the center); `Z^2 x| SL_2(Z)` (`N` is `Z^2 x| {1, -1}`).

**Known before.** `PSL_2(Z)` itself: Shen and Wu (arXiv:2511.02517, Theorem 4.8, upper bounds for permutations without fixed points) and Barbieri and Jezernik (arXiv:2602.11905, all free products of finitely many finite groups). For unitary matrices all examples were known, since that property passes to overgroups of finite index. For permutations this is not known in general (Gao, Kunnawalkam Elayavalli, Manzoor, Patchell, arXiv:2603.24502, say that it seems open), and the theorem does not decide it. We found no earlier statement of the theorem (two short searches on 16 December 2026).

**More general.** `M` can be replaced by any nonamenable free product of finitely many finite groups and copies of `Z`: see `amenable-by-free-product-heard-by-permutations`. `GL_2(Z)` is not covered.

**Status.** This rests on the preprint of Shen and Wu and, through the earlier claim, on those of Cassidy and of Gao, Kunnawalkam Elayavalli and Mj; we did not check their proofs. Proof in `amenable-by-modular-has-strong-permutation-models-proof`; in more words in `notes/who-is-heard.md`. One independent AI reader found it correct and gave the present form of part 3 ([review](../research-reviews/amenable-by-modular-has-strong-permutation-models-proof.md)). No human expert has checked it.
