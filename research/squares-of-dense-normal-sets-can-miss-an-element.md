---
rg: 2
id: squares-of-dense-normal-sets-can-miss-an-element
kind: claim
title: "In PSL_n(5) with n ≥ 5 odd some inverse-closed normal set of density at least 1/960 has a square that is not the whole group (Sheinfeld)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Ohad Sheinfeld, [*On Shalev's quantitative version of Thompson's conjecture*](https://arxiv.org/abs/2609.22004), arXiv 2609.22004v1, 18 September 2026, Theorems 1.2, 1.3 and 1.6.

**Statement.** 1. For every odd `n ≥ 5` there is a set `S` in `SL_n(5) = PSL_n(5)`, closed under conjugation and inverses, with at least `|SL_n(5)| / 960` elements, such that `diag(1, -1, ..., -1)` is not in `S^2`.
2. For every `ε > 0` there are conjugacy classes `S` in `GL_n(2) = PSL_n(2)`, for infinitely many `n`, with `|S| > |GL_n(2)|^(1-ε)` such that `S^2` contains no element of support below `c n`, where `c > 0` depends only on `ε`. The support of `x` is the smallest rank of `x - λ` over scalars `λ` in the algebraic closure.
3. There are `ε > 0` and `N` such that for `n ≥ N` every conjugacy class `S` of `GL_n(2)` with `|S| ≥ |GL_n(2)|^(1-ε)` satisfies: `S S^(-1)` contains every element whose support is not one.

**The question it answers.** Part 1 disproves a conjecture of Pyber (Kourovka 20.74(a)) and answers a question of Shalev in the negative. By the paper Pyber's conjecture holds for alternating groups (Larsen and Tiep) and for groups of Lie type of bounded rank (Skresanov). That the covering part of Shalev's conjecture on single classes fails in general follows, as the paper explains, already from a lemma of Uhlig of 1979.

**What it gives us.** It goes with `large-classes-in-alternating-groups-have-full-square`, where the covering statement is true.
