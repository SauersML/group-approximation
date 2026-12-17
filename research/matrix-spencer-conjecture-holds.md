---
rg: 2
id: matrix-spencer-conjecture-holds
kind: claim
title: "The matrix Spencer conjecture: n symmetric n by n matrices of norm at most one can be given signs so that the sum has norm at most a constant times the square root of n (Akbas and Sra; Bansal and Kook; Kathuria)"
---

**ESTABLISHED by citation, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository; see `matrix-spencer-conjecture-holds-citation`.

**In plain words.** J. Spencer proved in 1985 that `n` sets of `n` points can be coloured with two colours so that no set is out of balance by more than a constant times `sqrt(n)`. Random colours do slightly worse, by a logarithm. The conjecture says that the same is true for matrices, although matrices do not commute.

**Statement.** There is a number `C` such that for all symmetric real `n × n` matrices `A_1, ..., A_n` with `|A_i| <= 1` (operator norm) there are signs `x_1, ..., x_n` in `{-1, 1}` with `|x_1 A_1 + ... + x_n A_n| <= C sqrt(n)`. By the abstract of Akbas and Sra such signs can be found efficiently.

**The rectangular form.** T. Kathuria's abstract states the bound `C sqrt(n log(2m/n))` for `n` matrices of size `m × m`, which is the general form of the conjecture for `m >= n`, and `C sqrt(n)` for `m <= n`, with a randomized algorithm of polynomial running time.

**What is not true.** By a search excerpt, a stronger form, in which the bound depends on the variance of the matrices, has a counterexample in a paper of Akbas and Sra of 2026.

**A related theorem:** `komlos-conjecture-holds`, on signs for vectors.

**What it gives us.** No page here uses it yet.
