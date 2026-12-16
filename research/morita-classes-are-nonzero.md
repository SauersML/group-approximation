---
rg: 2
id: morita-classes-are-nonzero
kind: claim
title: "All Morita classes in the rational homology of Aut(F_n) and Out(F_n) are nonzero (Kupers, Miller and Patzt)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Alexander Kupers, Jeremy Miller and Peter Patzt, [*The Morita classes are nonzero*](https://arxiv.org/abs/2609.12951), arXiv 2609.12951v1, 11 September 2026, Theorem A and Corollary C.

**Statement.** For `k ≥ 1` Morita constructed classes in `H_{4k}(Out(F_{2k+2}); Q)`, which lift to classes `μ_k` in `H_{4k}(Aut(F_{2k+2}); Q)`.
1. For every `k ≥ 1` the class `μ_k` and its image in `H_{4k}(Out(F_{2k+2}); Q)` are nonzero.
2. For every `k ≥ 2` the image of `μ_k` in `H_{4k}(GL_{2k+2}(Z); Q)` under abelianization is nonzero. For `k = 1` it is zero, because `H_4(GL_4(Z); Q) = 0` (Lee and Szczarba).
3. So `H_{2n-4}(Out(F_n); Q)` is not zero for every even `n ≥ 2`.

**The question it answers.** A conjecture that the paper finds in Morita and in Church, Farb and Putman. Before, only the first three classes were known to be nonzero (Morita; Conant and Vogtmann; Gray). Part 3 refutes one case of a finiteness conjecture of Kontsevich.

**What it gives us.** The virtual cohomological dimension of `Out(F_n)` is `2n - 3` (Culler and Vogtmann), so part 3 is about the degree one below the top. It passes to subgroups: if `H` has finite index in `Out(F_n)`, `n` even, then `H_{2n-4}(H; Q)` is not zero either, because the map from the rational homology of a subgroup of finite index to that of the group is surjective (transfer).
