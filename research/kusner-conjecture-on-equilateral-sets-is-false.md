---
rg: 2
id: kusner-conjecture-on-equilateral-sets-is-false
kind: claim
title: "For p = 1 the largest equilateral sets in l_p^d are not bounded by a linear function of d, and for p > 4 they can exceed d + 1 (Chalmers and Ziegler; Xiong)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Logan R. Chalmers and Aran S. Ziegler, [*Kusner's conjecture is false for p = 1: equilateral sets beyond every linear bound*](https://arxiv.org/abs/2612.20038), arXiv 2612.20038v1, 12 December 2026, Theorem 1.1; Nathan Xiong, [*Kusner's conjecture is false for p > 4*](https://arxiv.org/abs/2609.14794), arXiv 2609.14794v1, 13 September 2026, Theorem 1.2 and Corollary 1.3.

**Statement.** A set of points is equilateral if all its distances are equal.
1. (Chalmers and Ziegler) For every positive integer `r` there are a dimension `d` and `rd + 1` points in `R^d` with all distances one in the `l_1` norm.
2. (Xiong) For every `p > 4` there are a positive integer `m` and `8m` points in `R^(8m - 2)` with all distances equal in the `l_p` norm.

**The question it answers.** Kusner conjectured that the maximum is `2d` for `p = 1` and `d + 1` for `1 < p < infinity`. The papers say that Swanepoel disproved it for `1 < p < 2`, that Ge, Xu and Zhou proved it for `2 <= p <= 4`, and that Chalmers gave the first counterexample with `p > 2`, near `p = 5`. Together the conjecture holds in all dimensions exactly for `2 <= p <= 4`. Part 1 also shows that the bound `O(d log d)` of Alon and Pudlák for `p = 1` cannot be improved to a linear one.

**What it gives us.** No page here uses it yet.
