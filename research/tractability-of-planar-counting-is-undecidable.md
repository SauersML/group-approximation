---
rg: 2
id: tractability-of-planar-counting-is-undecidable
kind: claim
title: "Unless FP = #P, no algorithm decides for a finite set of constraint tensors on two values whether the bipartite planar Holant problem is solvable in polynomial time (Whistler)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: William Whistler, [*Tractability of planar counting problems is undecidable on small domains*](https://arxiv.org/abs/2612.20631), arXiv 2612.20631v1, 13 December 2026, Theorems A and B.

**Statement.** A finite set of tensors with algebraic entries, indexed by a finite set of values, defines a counting problem: given a plane graph whose vertices carry tensors of the set, compute the full contraction. Tensors may be rotated but not reflected. Three kinds are considered: bipartite planar Holant problems on two values and planar Holant problems on three values, both with entries 0 and 1, and planar counting constraint satisfaction on five values with entries 0 and sixth roots of unity.
1. In each kind there are a finitely presented group `G` with undecidable word problem and a computable map from words `w` to finite sets `P_w` of tensors, differing in one tensor only, such that the problem of `P_w` is solvable in polynomial time if `w ≠ 1` in `G` and #P-hard if `w = 1`.
2. So, unless FP = #P, no algorithm decides whether the problem of a given set is solvable in polynomial time. Without this hypothesis, no algorithm decides whether the networks with `n` open ends have, for every `n`, only finitely many values up to scalars.

**The question it answers.** Classifications of counting problems into easy and hard ones were expected to come with a criterion that can be decided, and for constraint satisfaction without planarity this is so. By the paper the arity of the tensors in these families is unbounded.

**What it gives us.** It is another use of finitely presented groups with undecidable word problem and of pictures over their presentations. No page here uses it yet.
