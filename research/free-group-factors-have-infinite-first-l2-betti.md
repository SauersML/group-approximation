---
rg: 2
id: free-group-factors-have-infinite-first-l2-betti
kind: claim
title: "The first L2-Betti number of a free group factor, in the sense of Connes and Shlyakhtenko, is infinite (Huang and others)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Jinghao Huang, Karimbergen Kudaybergenov, Fedor Sukochev and Bing Yan, [*Algebraic derivations and the first L2-cohomology of free group factors*](https://arxiv.org/abs/2611.32121), arXiv 2611.32121v1, 24 November 2026, Theorems 1.1 and 5.1 and Corollary 1.2.

**Statement.** Let `2 ≤ n < ∞`, let `M = L(F_n)` be the von Neumann algebra of the free group of rank `n`, and let `E` be the algebra of operators affiliated with the tensor product of `M` and its opposite algebra.
1. The first L2-Betti number of `M`, defined by Connes and Shlyakhtenko with Hochschild homology, is infinite.
2. Let `s_1, …, s_n` be the standard free semicircular generators of `M`. For any `η_1, …, η_n` in `E` there is a derivation from `M` to `E` that sends `s_j` to `η_j` for each `j`.
3. For every II_1 factor with separable predual: if its first L2-Betti number is finite, then every algebraic derivation from it to its algebra `E` is inner.

**The question it answers.** Connes and Shlyakhtenko suggested that this number should be at least `n - 1`. It is infinite.

**What it gives us.** For the group algebra `C F_n` the same definition gives `n - 1`, and it sees the rank. After passing to the von Neumann algebra the number is infinite for all `n ≥ 2`. This fits with the theorem that these factors are all isomorphic (`free-group-factors-are-all-isomorphic`): this invariant could not have told them apart.
