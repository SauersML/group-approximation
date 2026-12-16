---
rg: 2
id: torsion-free-groups-have-all-tarski-numbers
kind: claim
title: Every Tarski number of a finitely generated group is the Tarski number of a finitely generated torsion-free group
---
**Definition.** The Tarski number 𝒯(G) of a nonamenable group G is the smallest number of pieces in a paradoxical decomposition of G.

**Statement.**

1. Let Q be a finitely generated nonamenable group. There is a finitely generated torsion-free group G with an abelian normal subgroup A such that G/A = Q and 𝒯(G) = 𝒯(Q). One can take G = F/[N, N], where Q = F/N and F is a free group of finite rank.
2. So there are finitely generated torsion-free groups with Tarski number 5, with Tarski number 6, and with arbitrarily large Tarski number.
3. Let m ≥ 2 and let n ≥ 665 be odd. Adian's group A(m, n) is torsion-free, its center is infinite cyclic, and 6 ≤ 𝒯(A(m, n)) ≤ 14.

**Why this is of interest.** A torsion group has Tarski number at least 6. One could think that an element of infinite order makes the number small. M. Ershov, G. Golan and M. Sapir, *The Tarski numbers of groups*, [arXiv 1401.2202](https://arxiv.org/abs/1401.2202), ask in Problem 5.7(b): if G is finitely generated, not a torsion group, and has cost greater than 1, is 𝒯(G) ≤ 5? The assumption on the cost is needed: B(m, n) × ℤ is not a torsion group, and its Tarski number is that of B(m, n), at least 6. Statement 3 shows that it is needed even if "not a torsion group" is replaced by "torsion-free". This does not answer the problem: all these groups have an infinite amenable normal subgroup, so their cost is 1 (see Section 5.3.3 of the same paper).

**What it rests on.** Theorem 1(c) of the same paper: if H is an amenable normal subgroup of a nonamenable group G, then 𝒯(G/H) = 𝒯(G). The rest is the classical fact that F/[N, N] is torsion-free.

**Literature.** The bounds 6 and 14 for B(m, n) are Theorem 1.2(ii) there, due to Ceccherini-Silberstein, Grigorchuk and de la Harpe. The paper contains no statement about torsion-free groups with Tarski number above 5; one web search (2026-12-16) found none either. This was a short search.
