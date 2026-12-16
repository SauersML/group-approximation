---
rg: 2
id: davenport-constant-can-exceed-the-expected-value
kind: claim
title: "If n > 1 is not a prime power, then for all large r some sequence of r(n-1)+1 elements of C_n^r has no nonempty subsequence with sum zero (Gao, Geroldinger, Wang and Zeng)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Weidong Gao, Alfred Geroldinger, Guoqing Wang and Xiangneng Zeng, [*A disproof of the van Emde Boas-Kruyswijk conjecture on the Davenport constant*](https://arxiv.org/abs/2611.24775), arXiv 2611.24775v5, 3 December 2026, Theorems 1.1 and 1.2.

**Statement.** The Davenport constant `D(G)` of a finite abelian group `G` is the least `l` such that every sequence of `l` elements has a nonempty subsequence with sum zero. Let `C_n^r` be the direct sum of `r` cyclic groups of order `n`.
1. Let `n = PQ` with `P, Q > 1` coprime, and let `R = 9(2n + 1 - P - Q)`. Then `D(C_n^r) ≥ r(n-1) + 1 + floor((r-1)/(R-1))` for all `r ≥ 1`. So `D(C_n^r) > r(n-1) + 1` for `r ≥ R`.
2. For every `r ≥ 3` there is `N(r)` such that `D(C_n^r) = r(n-1) + 1` for all `n > N(r)`.

**The question it answers.** Van Emde Boas and Kruyswijk conjectured in 1969 that `D(C_n^r) = r(n-1) + 1` always holds. It does if `n` is a prime power or `r ≤ 2`, by Kruyswijk and Olson. For the smallest exponent, `n = 6`, part 1 gives counterexamples from rank 72 on; by a remark in the paper, without the construction, they exist from rank 9 on.

**What it gives us.** It is used for graphs in `alon-friedland-kalai-divisibility-conjecture-is-false`.
