---
rg: 2
id: positive-trace-gap-characterizes-quaternion-lattices
kind: claim
title: "A lattice in PSL_2(R) or PSL_2(C) has uniformly separated traces if and only if it is derived from an admissible quaternion algebra (Bogachev)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Nikolay Bogachev, [*Proof of the positive trace gap conjecture*](https://arxiv.org/abs/2609.29033), arXiv 2609.29033v1, 24 September 2026, Theorems 1.1 and 1.3.

**Statement.** For a set `T` of numbers let `Gap(T)` be the infimum of `|x - y|` over all pairs of distinct `x, y` in `T`.
1. Let `F` be `R` or `C`, let `Γ` be a lattice in `PSL_2(F)`, and let `T` be the set of traces of its preimage in `SL_2(F)`. Then `Gap(T) > 0` if and only if `Γ` is derived from an admissible quaternion algebra. This means that some conjugate of `Γ` lies with finite index in the image of the norm-one group of an order in a quaternion algebra over a number field `k`, where the algebra is split at one real place and ramified at all other places at infinity (`F = R`, `k` totally real), or where `k` has exactly one complex place and the algebra is ramified at every real place (`F = C`). In this case `Gap(T) ≥ 4^(1-n)` for `F = R` and `Gap(T) ≥ 2^(2-n)` for `F = C`, where `n` is the degree of `k`.
2. Let `d ≥ 3`. The set of traces of a lattice in `SL_d(R)` has positive gap if and only if all traces are integers.

**The question it answers.** Part 1 for cocompact Fuchsian groups is a conjecture that Geninska and Leuzinger (2008) attribute to Sarnak. For nonuniform lattices in `PSL_2(R)` and `PSL_2(C)` it was proved before by Hao. The related conjecture on bounded clustering of traces is not proved in the paper.

**What it gives us.** In part 2 the gap is then at least 1, since two distinct integers differ by at least 1. So for `d ≥ 3` a lattice in `SL_d(R)` with one trace that is not an integer has pairs of distinct traces that are arbitrarily close.
