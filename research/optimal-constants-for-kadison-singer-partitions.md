---
rg: 2
id: optimal-constants-for-kadison-singer-partitions
kind: claim
title: "Vectors in C^d of squared length at most ε that form a Parseval frame can be split into two parts of norm at most 1/2 + √ε, and the constant 1 before √ε is optimal (Song and Yue)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Zhao Song and Song Yue, [*The Optimal Constant for the Kadison-Singer Problem*](https://arxiv.org/abs/2612.14795), arXiv 2612.14795v1, 9 December 2026, Theorems 1.1 to 1.3.

**Statement.** For `u` in `C^d` let `u u*` be the matrix of the rank one form of `u`; norms are operator norms.
1. Let `u_1, ..., u_n` in `C^d` with `Σ u_i u_i* = I` and `‖u_i‖^2 ≤ ε` for all `i`. The indices can be divided into two sets `S_1` and `S_2` such that `‖Σ_{i in S_j} u_i u_i*‖ ≤ 1/2 + √ε` for `j = 1, 2`. No constant smaller than 1 before `√ε` has this property for all `d` and all such families.
2. Let `A_i = u_i u_i*` for any `u_1, ..., u_n` in `C^d`. There are signs `ε_i` with `‖Σ ε_i A_i‖ ≤ 2 ‖Σ A_i^2‖^(1/2)`, and the constant 2 is optimal, also for real vectors. More generally, let `ξ_i` be independent real random variables with finitely many values. Then there are values `ε_i` of `ξ_i` with `‖Σ (ε_i - E ξ_i) A_i‖ ≤ 2 ‖Σ Var(ξ_i) A_i^2‖^(1/2)`.

**The question it answers.** Part 1 with some constant is the theorem of Marcus, Spielman and Srivastava that solved the problem of Kadison and Singer. The best constants before were `√2` in part 1, by Bownik, Casazza, Marcus and Speegle, and 3 in part 2, by Xie, Xu and Zhu; Kyng, Luh and Song had introduced part 2 with the constant 4.

**What it gives us.** No page here uses it yet.
