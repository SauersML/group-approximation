---
rg: 2
id: komlos-conjecture-holds
kind: claim
title: "The Komlos conjecture: vectors of Euclidean length at most one can be given signs so that every coordinate of the sum is bounded by a constant that does not depend on the dimension or on their number (Guo, Fang and Lu; Karingula and Lovett)"
---

**ESTABLISHED by citation, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository; see `komlos-conjecture-holds-citation`.

**In plain words.** Many people pull a point, each with a force of at most one. You may turn each force around. Then you can always do it so that the total pull is small along every axis at once, however many people there are and in whatever dimension.

**Statement.** There is a number `C` such that for all vectors `v_1, ..., v_n` in `R^d` with `|v_i|_2 <= 1` there are signs `e_1, ..., e_n` in `{-1, 1}` such that every coordinate of `e_1 v_1 + ... + e_n v_n` has absolute value at most `C`. Guo, Fang and Lu have `C = 3 sqrt(2π)`, about 7.52. Karingula and Lovett have 36, by elementary means.

**The question it answers.** It was asked by J. Komlós. Before, the best general bound was W. Banaszczyk's (1998), of the order of the square root of `log n`; in 2026 it was improved to about the fourth root of `log n` (https://arxiv.org/abs/2608.28452 is an exposition).

**A consequence, by the abstract of Guo, Fang and Lu:** the square-root bound of the conjecture of Beck and Fiala. If every element lies in at most `t` of the given finite sets, then the elements can be coloured with two colours so that the imbalance in each set is less than `3 sqrt(2πt)`.

**What is not true or not known.** By search excerpts, the stronger form in which all partial sums have to stay bounded at once has a counterexample (Kintali, reported in https://arxiv.org/abs/2611.03427). The best constant is not known; an excerpt from https://arxiv.org/abs/2609.27172 names 6.9013.

**What it gives us.** No page here uses it yet.
