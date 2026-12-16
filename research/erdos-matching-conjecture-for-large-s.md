---
rg: 2
id: erdos-matching-conjecture-for-large-s
kind: claim
title: "For every s above an absolute constant the largest families of k-subsets of an n-set without s+1 pairwise disjoint members are those that Erdős conjectured, for all k and all n ≥ k(s+1) (Wen and Lv)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Jie Wen and Benjian Lv, [*The Erdős matching theorem for large s*](https://arxiv.org/abs/2612.23585), arXiv 2612.23585v1, 15 December 2026, Theorem 1.1; Daniel-Antoniu Bence-Muk, [*The Erdős matching conjecture for families with no three pairwise disjoint sets: all n for sufficiently large r*](https://arxiv.org/abs/2612.18564), arXiv 2612.18564v1, 11 December 2026, Theorem 1.2 and Corollary 1.3; Cheng Chi, Shuang Sun and Yan Wang, [*A proof of the Erdős matching conjecture for large matchings via sharp tail probability for sums of i.i.d. nonnegative random variables*](https://arxiv.org/abs/2610.16203), arXiv 2610.16203v1, 12 October 2026, Theorem 1.4.

**Statement.** Let `n ≥ k(s+1)` and let `F` be a family of `k`-subsets of an `n`-set in which no `s + 1` members are pairwise disjoint. Write `C(a,b)` for binomial coefficients. The conjecture says `|F| ≤ max{C(k(s+1)-1, k), C(n,k) - C(n-s,k)}`.
1. There is an absolute constant `s_0` such that this holds for all `s ≥ s_0`, all `k ≥ 1` and all `n ≥ k(s+1)`. Equality holds only for the family of all `k`-subsets of a fixed set of `k(s+1) - 1` points or the family of all `k`-subsets that meet a fixed set of `s` points.
2. For `s = 2` it holds for all `n` if `k` is larger than some constant.

**The question it answers.** Erdős conjectured it in 1965. For `s = 1` it is the theorem of Erdős, Ko and Rado, for `k = 2` that of Erdős and Gallai, and for `k = 3` it is due to Frankl. For each fixed `k ≥ 3` and all `s` larger than a number depending on `k` it was proved by Chi, Sun and Wang two months before part 1. For `s = 2` Bence-Muk had verified the cases `k = 4, 5, 6` by computer before. By part 1 only finitely many values of `s` remain.

**What it gives us.** The proof of part 1 uses sharp bounds for sums of independent nonnegative variables, by an argument adapted from `samuels-conjecture-on-sums-holds`. No page here uses it yet.
