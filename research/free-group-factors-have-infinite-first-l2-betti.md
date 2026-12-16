---
rg: 2
id: free-group-factors-have-infinite-first-l2-betti
kind: claim
title: "The first L2-Betti number of a free group factor, in the sense of Connes and Shlyakhtenko, is infinite (Huang and others)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Jinghao Huang, Karimbergen Kudaybergenov, Fedor Sukochev and Bing Yan, [*Derivations and the first L2-cohomology of free group factors*](https://arxiv.org/abs/2611.32121), arXiv 2611.32121v2, 15 December 2026, Theorems 1.1, 1.3 and 1.4.

**Statement.** Let `2 ≤ n < ∞`, let `M = L(F_n)` be the von Neumann algebra of the free group of rank `n`, and let `E` be the algebra of operators affiliated with the tensor product of `M` and its opposite algebra.
1. The first L2-Betti number of `M`, defined by Connes and Shlyakhtenko with Hochschild homology, is infinite.
2. Let `s_1, …, s_n` be the standard free semicircular generators of `M`. For any `η_1, …, η_n` in `E` there is a derivation from `M` to `E` that sends `s_j` to `η_j` for each `j`.
3. For every tracial von Neumann algebra with separable predual this number is 0 or infinite. It is 0 if and only if every derivation from the algebra to its algebra `E` is inner.

**The question it answers.** Connes and Shlyakhtenko suggested that this number should be at least `n - 1`. It is infinite. So the answer to a question of Lück is no: the L2-Betti numbers of a group and of its group von Neumann algebra need not agree. Alekseev and Kyed asked whether every derivation from such an algebra to `E` is automatically norm continuous; the answer is no as well.

**What it gives us.** For the group algebra `C F_n` the same definition gives `n - 1`, and it sees the rank. After passing to the von Neumann algebra the number is infinite for all `n ≥ 2`. This fits with the theorem that these factors are all isomorphic (`free-group-factors-are-all-isomorphic`): this invariant could not have told them apart.
