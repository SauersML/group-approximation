---
rg: 2
id: true-order-of-random-row-additions-mod-2
kind: claim
root: true
title: "Random row additions mod 2 need of order n^2 log n steps to mix an invertible n by n matrix, so the known upper bound is sharp"
---
**OPEN.** The title is one possible answer, the one Ben-Hamou asks about. It is neither proved nor refuted: only an order between `n^2/log n` and `n^2 log n` is known. We found no answer in a short search on 2026-12-16.

**The question.** Pick two different rows of an invertible `n x n` matrix over the field with two elements at random, add the first to
the second, and repeat. Find the order in `n` of the mixing time in total variation, constants aside.

**Who asked.** Levin, Peres and Wilmer, *Markov Chains and Mixing Times*, second edition (2017), Question 9, ask for the exponent, which
is 2 by `random-row-additions-mod-2-mix-in-n-squared-log-n`. Ben-Hamou, [arXiv 2503.08185](https://arxiv.org/abs/2503.08185), says it would be interesting to know whether
`n^2 log n` is also a lower bound, and whether the walk has a cutoff.

**What is known.**
- Upper bound `O(n^2 log n)`, also in mean square: Ben-Hamou (2025).
- Lower bound of order `n^2/log n`, by counting the matrices that can be reached.
- For the first `k` columns, `O(n k log n)` is announced by Pillai and Smith, [arXiv 2605.27212](https://arxiv.org/abs/2605.27212). At `k = n` this is the same `n^2 log n`.

**Attempts.** None completed here. No road to the true order was carried far enough to record.
