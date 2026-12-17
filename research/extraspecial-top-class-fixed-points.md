---
rg: 2
id: extraspecial-top-class-fixed-points
kind: claim
title: "Let p be odd and P extraspecial of order p^{1+2k}, acting smoothly on a closed connected oriented manifold of dimension 2m with m < p^k and non-trivial centre action. Then the top class mod p does not extend to equivariant cohomology. So Haution's fixed point question in differential topology has the answer yes for extraspecial groups at odd primes"
---

**In plain words.** A large non-commutative symmetry group needs room. If a manifold is too small for such a group to fix a point, the group leaves a trace: all characteristic numbers of the manifold are divisible by `p`.

**Notation.** `p` is an odd prime, `P` an extraspecial group of order `p^{1+2k}` (of exponent `p` or `p^2`), with centre `<z>`.

**Theorem A.** Let `P` act smoothly on a closed connected oriented manifold `M` of dimension `2m`, with `z` acting non-trivially, and let `m < p^k`. Then the restriction `H_P^{2m}(M; F_p) -> H^{2m}(M; F_p) = F_p` is zero.

In particular all Pontryagin numbers of `M` are divisible by `p`, and so are all Chern numbers if `P` preserves an almost complex structure.

**Theorem B.** Let `P` act smoothly on a closed almost complex manifold `X` of complex dimension `n`, preserving the almost complex structure. If some Chern number of `X` is prime to `p` and `n < p^k`, then `P` has a fixed point on `X`.

**The question behind Theorem B.** O. Haution, *Essential p-dimension and Chern numbers*, [arXiv:2608.08877](https://arxiv.org/abs/2608.08877), version 2 of 29 October 2026, page 5: "Let G be a finite p-group acting smoothly on a closed almost complex manifold X of complex dimension n, preserving the almost complex structure, and suppose some Chern number of X is prime to p. Is X^G nonempty when n is smaller than the least dimension of a nonabelian complex G-representation?" For `G = P` this least dimension is `p^k`, so Theorem B answers the case of extraspecial groups with `p` odd. **For all other non-abelian `p`-groups the question stays open here.** For diagonalizable groups, which are abelian, O. Haution had already bounded the dimension of the fixed locus from below by Chern numbers modulo p (*Actions of diagonalizable p-groups and Chern numbers modulo p*, [arXiv:2412.02483](https://arxiv.org/abs/2412.02483), first version December 2024; Corollary 4.9 of version 3, which is Corollary 4.10 of version 1): if a finite diagonalizable p-group G with q characters acts on a smooth projective variety X, and the Chern number modulo p of X that belongs to a partition (a_1, ..., a_m) (the Conner-Floyd Chern number of -T_X, where T_X is the tangent bundle) is not zero, then dim X^G is at least the sum of the integer parts of a_i/q. That paper does not treat nonabelian groups, so in particular not extraspecial ones, and its theorems are about varieties, not about smooth actions on manifolds.

**What was known.**

* For smooth, projective, connected varieties over a field containing a root of unity of order `p`, the analog of Theorem B for *every* finite `p`-group is Theorem 3 of Haution's paper, with the least dimension of a nonabelian representation taken over that field. The method there is essential dimension and equivariant Chow groups; Haution writes that it is not known whether an analog holds in differential topology. The proof here is different: localization and power sums.
* The bound is sharp: §10 of the same paper has smooth projective varieties of dimension `p^k` with a Chern number prime to `p` and no fixed point; over the complex numbers these are almost complex manifolds.
* For abelian `p`-groups: W. Browder, *Pulling back fixed points*, Invent. Math. 87 (1987); B. Hanke and V. Puppe, [arXiv:math/0301279](https://arxiv.org/abs/math/0301279). For all `p`-groups in small dimension: O. Haution, *Fixed point theorems involving numerical invariants*, Compositio Math. 155 (2019), for varieties of dimension below `p`; for smooth actions in real dimension at most `2(p-1)`, `p` odd, K. Gettig, [arXiv:2611.28449](https://arxiv.org/abs/2611.28449).
* We found no earlier statement of Theorem A or B for smooth actions. Browder, Hanke and Puppe we know only from excerpts. Not searched: MathSciNet, zbMATH.

**Proof.** See `extraspecial-top-class-fixed-points-proof`.
