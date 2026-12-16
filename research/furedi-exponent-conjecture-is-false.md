---
rg: 2
id: furedi-exponent-conjecture-is-false
kind: claim
title: "For some k and L the largest family of k-subsets of an n-set with pairwise intersection sizes in L grows more slowly than the rank of (k,L)-closure systems predicts (Tokushige)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Norihide Tokushige, [*Counterexamples to Füredi's exponent conjecture*](https://arxiv.org/abs/2612.15013), arXiv 2612.15013v1, 9 December 2026, Theorem 1.

**Statement.** For `L ⊂ {0, ..., k-1}` let `m(n,k,L)` be the largest size of a family of `k`-subsets of an `n`-set in which any two different members meet in a number of points that lies in `L`. Let `rk(k,L)` be the largest rank of a family `C` of subsets of a `k`-set `U` that contains `U`, is closed under intersections and has all other sizes in `L`, where the rank is the least size of a subset of `U` contained in no member of `C` except `U`. For every `j ≥ 1` there are explicit `k` and `L` with `rk(k,L) = 2j` for which `m(n,k,L)` is, for large `n`, between two positive multiples of `n^(4j/3)`.

**The question it answers.** Füredi proved `m(n,k,L) = O(n^(rk(k,L)))` and conjectured that the exponent is larger than `rk(k,L) - 1`. This fails for `j ≥ 2`, and the gap between rank and exponent is unbounded. For rank two and for `k ≤ 12` the conjecture is true.

**What it gives us.** No page here uses it yet.
