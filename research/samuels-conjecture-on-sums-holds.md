---
rg: 2
id: samuels-conjecture-on-sums-holds
kind: claim
title: "The conjectures of Samuels and Feige on the probability that a sum of independent nonnegative random variables with given means stays below a bound are true (Ling)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Zhi Ling, [*On Samuels' conjecture*](https://arxiv.org/abs/2608.18392), arXiv 2608.18392v2, 13 November 2026, Theorem 1.1 and Corollary 1.3.

**Statement.** 1. Let `0 ≤ μ_1 ≤ ... ≤ μ_n` and let `λ` be larger than `μ_1 + ... + μ_n`. Among all independent nonnegative random variables `X_1, ..., X_n` with means `μ_1, ..., μ_n` the least value of `P(X_1 + ... + X_n < λ)` is the minimum over `i = 1, ..., n` of the products `Π_{j ≥ i} (1 - μ_j / D_i)`, where `D_i = λ - (μ_1 + ... + μ_{i-1})`. It is attained.
2. Let `X_1, ..., X_n` be independent and nonnegative with means at most 1, let `S` be their sum and `δ > 0`. Then `P(S < E S + δ) ≥ min{δ/(1+δ), (1 - 1/(n+δ))^n}`, so it is at least `min{δ/(1+δ), 1/e}`.

**The question it answers.** Samuels stated part 1 in the 1960s and proved it for `n ≤ 4` and for large `λ`. Feige conjectured the bound with `1/e` in 2006, with 1/13 in place of `1/e` as a theorem. For `δ = 1` Nie and Wei, and for `δ ≥ 1` Fu, Han, Wang, Yan, Zhang and Zhou, had the sharp bound earlier in 2026, by the paper.

**What it gives us.** Its argument, not the theorem itself, is adapted in the proofs of `manickam-miklos-singhi-conjecture-holds` and of part 1 of `erdos-matching-conjecture-for-large-s`.
