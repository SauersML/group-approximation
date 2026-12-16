---
rg: 2
id: coset-union-bound-characterizes-solvable-groups
kind: claim
title: Cosets always cover at least as much as residue classes with the same indices exactly when the finite group is solvable
---
For a finite set `A` of positive integers let `dens(A)` be the density of the set of integers divisible by at least one element of `A` (so `dens(∅) = 0`). For a finite group `G` let `μ` be the uniform probability measure on `G`. Say that `G` has the **union bound** if

`μ(g_1H_1 ∪ ... ∪ g_nH_n) >= dens({[G:H_1], ..., [G:H_n]})`

for all `n`, all subgroups `H_i <= G` and all `g_i in G`.

**Statement.** Let `G` be a finite group.

1. If `N` is a normal subgroup of `G` and both `N` and `G/N` have the union bound, then `G` has it.
2. `G` has the union bound if and only if `G` is solvable.

In words: among all families of cosets with prescribed indices, the subgroups `d_iZ` of the integers have the smallest union, and this is true in a finite group precisely when the group is solvable.

**What was known.** That solvable groups have the union bound is due to Berger, Felzenbaum and Fraenkel (nilpotent and pyramidal groups) and Z.-W. Sun, *On the Herzog–Schönheim conjecture for uniform covers of groups*, J. Algebra 273 (2004), Theorem 3.1, https://arxiv.org/abs/math/0306099. Sun's theorem also gives the bound for families of subnormal subgroups of any group, so a failure needs a subgroup that is not subnormal. The proof given here is short and self-contained. For the converse, and for part 1, two searches on 2026-12-16 (web and arXiv, and the papers above) found no earlier statement.

**Use.** It is the engine of [[herzog-schoenheim-solvable-quotient-criterion]]. The converse shows where that method must stop: see the attempts in [[herzog-schoenheim-conjecture]].
