---
rg: 2
id: simple-torsion-groups-with-folner-tiles
kind: claim
title: Some infinite finitely generated simple groups with all elements of finite order have Følner tiles containing any finite set
---
**Definitions.** A group G is *monotileable* if every finite subset lies in a finite set T such that G is a disjoint union of left translates cT; such a T is a *tile*.

**Statement.** There are infinite, finitely generated, simple, amenable groups G in which every element has finite order, such that for every finite K ⊂ G and every ε > 0 there is a finite tile T that contains K and satisfies |Tk \ T| ≤ ε|T| for all k in K. In particular these groups are monotileable. Examples are the groups A(H, X) of Nekrashevych ([arXiv 1601.01033](https://arxiv.org/abs/1601.01033)), where H is a fragmentation of a minimal expansive action of the infinite dihedral group that satisfies the condition of Theorem 1.1 there.

**Why it is worth saying.** Such a group has no finite quotient except the trivial one, no element of infinite order and no free subgroup, and it is not elementary amenable. So the older ways to find tiles (finite quotients, extensions and unions that start from finite and abelian groups, elements of infinite order) do not reach it. The groups are due to Nekrashevych; what is added here is only the remark that they satisfy the hypotheses of `micro-supported-amenable-groups-folner-tiles`.

**What it does not say.** Nothing about torsion groups of bounded exponent, see `micro-supported-groups-have-unbounded-exponent`, and nothing about Tarski monsters.
